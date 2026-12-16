#!/usr/bin/env bash
set -euo pipefail

expected=07fea54d0a1d74009ad284990221ff3095157781a0a836fbd4c360f24d9bbadf
lean_commit=eb6cafb7290e8bd5f2937522d8d804f58f02bafc
here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P)
repo=$(git -C "$here" rev-parse --show-toplevel)

if (( $# > 1 )); then
    printf 'Usage: %s [path/to/relink.elf]\n' "$0" >&2
    exit 2
fi
if [[ $(uname -m) != aarch64 || $(uname -s) != Linux ]]; then
    printf 'The pinned toolchain requires AArch64 Linux.\n' >&2
    exit 2
fi
output=${1:-relink.elf}
if [[ $output != /* ]]; then
    output="$PWD/$output"
fi
if [[ -e $output || -L $output ]]; then
    printf 'Choose a new output path. Already exists: %s\n' "$output" >&2
    exit 2
fi

export LC_ALL=C SOURCE_DATE_EPOCH=0
(
    cd "$here"
    sha256sum --quiet --check LINK-SUPPORT-SHA256SUMS
    sha256sum --quiet --check LINK-EXTRAS-SHA256SUMS
    cd src
    sha256sum --quiet --check ../SOURCE-SHA256SUMS
    # Build only from the file set named in the source snapshot.
    diff -u <(cut -c 67- ../SOURCE-SHA256SUMS | sort) <(find . -type f -print | sort)
    if [[ -n $(find . -type l -print -quit) ]]; then
        printf 'The source snapshot contains a symbolic link.\n' >&2
        exit 1
    fi
)

work=$(mktemp -d "${TMPDIR:-/tmp}/armcert-07fea54d.XXXXXX")
work=$(cd -- "$work" && pwd -P)
publish=
cleanup() {
    if [[ -n $publish ]]; then rm -f -- "$publish"; fi
    rm -rf -- "$work"
}
trap cleanup EXIT
trap 'exit 1' HUP INT TERM

cp -a -- "$here/src" "$work/src"
(
    cd "$work/src"
    version=$(lake env lean --version)
    if [[ $version != *"version 4.35.0,"* || $version != *"commit $lean_commit,"* ]]; then
        printf 'Unexpected Lean toolchain: %s\n' "$version" >&2
        exit 1
    fi
    mkdir -p out/obj
    lake build Secp256k1
    bash build.sh
    # The original archive used locale-sensitive pathname order. Replay its
    # exact member order while keeping the historical build.sh bytes intact.
    archive=out/libsecp256k1_lean.a
    diff -u <(sort "$here/ARCHIVE-MEMBERS.txt") <(ar t "$archive" | sort)
    mapfile -t members < "$here/ARCHIVE-MEMBERS.txt"
    objects=()
    for member in "${members[@]}"; do
        if [[ ! $member =~ ^[A-Za-z0-9._-]+[.]o$ ]]; then
            printf 'Unexpected archive member: %s\n' "$member" >&2
            exit 1
        fi
        if [[ $member == context.o ]]; then
            objects+=("out/$member")
        else
            objects+=("out/obj/$member")
        fi
    done
    rm -- "$archive"
    ar rcsD "$archive" "${objects[@]}"
)
toolchain=$(cd -- "$work/src" && lake env lean --print-prefix)

python3 -B "$here/signer_static_pie.py" \
    --repo "$repo" --n0 "$work/src/out" --toolchain "$toolchain" \
    --lock "$here/gb10-lock.json" --output "$work/relink.elf" \
    --scalar --member-wrapper "$here/wrapper-p2.c" \
    --lean-allocator --no-cortex-a53-843419
printf '%s  %s\n' "$expected" "$work/relink.elf" | sha256sum --quiet --check

# Publish only the checked result. A concurrent run cannot replace it.
parent=$(dirname -- "$output")
mkdir -p -- "$parent"
publish=$(mktemp "$parent/.relink.XXXXXX")
install -m 0755 -- "$work/relink.elf" "$publish"
mv --no-clobber --no-target-directory -- "$publish" "$output"
if [[ -e $publish ]]; then
    printf "Output appeared while building: %s\n" "$output" >&2
    exit 1
fi
printf '%s  %s\n' "$expected" "$output"
