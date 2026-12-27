"""Resolve every v0.2 citation without adding deployment data to the source tree."""
from pathlib import Path
import argparse
import hashlib
import re

LEDGER = Path("OSWitness/Linux/Ledger")
REF = re.compile(r"\[v0\.2/(\w+)/([.\w]+)/([0-9]+)\]")
KEYS = "f07ab6d6dcb97e33d32d32c29c6e53e0bcb90260ae98719ac03e0b5985f66a19"
ARCHIVE = "19953e099e1300af2d048cb5a17f1c6c8261e7234f08b3de87d7ec65acf2f6b6"


HOST = Path("deploy/hosts/gb10/premises.tsv")
HOST_SHA = "25d2356e6d34fde495f086c9ba202f8bc65576f21f3c69985d9dde00f8fb67ca"

# Verdict changes Doug signed after the v0.2 archive. Only pending -> accepted, only these ids.
SIGNED = "D2633"
SIGNED_LEDGER = {"OSWitness.Linux." + c for c in (
    "ContentKept", "RseqCsOnlyZero", "RseqWritable", "SilentSegv", "SilentK", "RseqRedirect",
    "leBytes", "vdsoWord", "dmbIshld", "ldrUImmClass", "ldpSOffClass", "SeqlockLoop.ok",
    "vdsoSeqlockLoops", "ldStGroup", "ldrLocFields")}
SIGNED_HOST = {
    "D-EXTDEBUG", "D-VHE", "D-NORME", "D-NOFWFIRST", "D-NOPERF", "D-IDVIEW", "D-FIRMWARE-EL3",
    "D-NORMALLEAF", "D-READDESCDISJ", "D-NORESIDUAL", "D-TLBMAINT", "D-HWAFDBM", "D-LINUXMAP",
    "D-R1-COMPACT", "D-R1-NUMABAL", "D-R1-KSM", "D-R1-THP", "D-R1-HOTPLUG", "D-SEALRES-OS",
    "D-NOPTRACE", "D-VDSO"}

# Host rows added after the v0.2 archive, with the SHA-256 of the whole row. They cite no archived evidence.
# This fixes their text. It does not judge their evidence.
ADDED_HOST = {
    "D-SIMD-ENABLED": "e32cc7786bfc80ccca472cb79eb3dbd7283dd5f737d405af289131e5f8dc1dfa",
    "D-LINUXMAP-WALK-ALL": "3e810deba3a5ee27a53b96ff62b40a7dca3065fd72d2729bde280337e443b32a",
    "D-LINUXMAP-PAGES-ALL": "c485eff1c0a37d0e780e9fe3ff09f5ac4a1cff2df1030f3aa1febc7296e0b86c",
}

# Archived host rows whose text Doug signed again, with the ruling and the SHA-256 of the whole new row.
RESIGNED_HOST = {
    "D-R1-HOTPLUG": ("D4299", "69972d36ca3b45bea12feffd960f2e49b4404c82cdfeb3bdfacb4ced92ac0091"),
    "D-NOPTRACE": ("D4299", "4cd2f7f3f2375b25b3768cadf87603c72d281eceaa39d19f96cd6d77843458bc"),
    "D-R1-COMPACT": ("D4299", "403af6ebcb21272bb2dc77ef259ef6bc7698a64e58fe61231d2195455f8974f8"),
    "D-SEALRES-OS": ("D4299", "1cfeba76a58987be646a4c248f9d0ec9e4df898f542f76db7e16e7fa1d9ebd9c"),
}

# Signed rows whose text was corrected and which are pending again (Doug D3871, D3875, D3920), with the SHA-256 of the
# whole row. This fixes their text. A new signature moves the row out of this list
# (for ledger rows, add a list of rows signed again then).
REOPENED_HOST = {
    "D-VHE": "133524c03c8e6b1c4061036e81832b7521325b5a3b3b0c39f1313b42aa0294b7",
    "D-TLBMAINT": "1691659e7e58c884009e54265f68950c5e30eeb35185d203fa5e40926a45ac7a",
    "D-NOFWFIRST": "afe3e6a016f67c339f1fab11b7576cc53bf6e4f87d3b70b65fbbce7592f36fcf",
}
REOPENED_LEDGER = {
    "OSWitness.Linux.syncECs":
        "647c632ed454153be2f14091d369c3886975e1c3901162fbfaaf7762ba10eee6",
    "OSWitness.Linux.accessTrapEC":
        "a813a7ab02ddbf3cd3840ae9e4e5ba24d68405306bacb366896161afeab68968",
    "OSWitness.Linux.RseqRedirect":
        "46f1da7b2d8548ce79a2c85f422c46a5c5e812446725d16807ad085caef68228",
    "OSWitness.Linux.classifyWith":
        "bbffb8e22126f5719e5ea1e510d6519c889fe673d42212684d16938cbbb394d2",
    "OSWitness.Linux.mmapRow":
        "7cadbe3512a8e1125325623c3cd7f03d9ed67d6570a5ff49f3d1d984d91af9d8",
    "OSWitness.Linux.mremapRow":
        "cf9c52135237eb50dc71a151e0dbb9a610d0b734622b402380ae61b532a522e9",
    "OSWitness.Linux.writeErrnos":
        "9b434dc2b21d8c9887388c121521a45f4b812ee603e0feed19a8455863b93d78",
    "OSWitness.Linux.writeRow":
        "adfc8580180ba981f06a8b6c2e45ade76321b69fa63ab7e09bae9f0861881e76",
    "OSWitness.Linux.linuxSeccomp":
        "e6d64a5ce5c16302a03eaed6e5b86096cea817eafa965f5194d82a7393242ae9",
    "OSWitness.Linux.SilentK":
        "1418ac7548caadfae76b2a5862056fea1a1e07b78053de7fd410e4d9017ccc88",
    "OSWitness.Linux.prlimit64Row":
        "ad19a3a24396373cd7d49c938bd0274069875cf9f2178da2160100b0e270b2bf",
    "OSWitness.Linux.provided":
        "a691131bc6ea7d52c6f2f6b9d93970687b53fe4fec26b7fff3b4e6f1c3c7482a",
    "OSWitness.Linux.FrameWritten":
        "542e5312dd0249ff8a0b57cf23f003c40a4121b179604e04eb308d70c2e2fd5d",
    "OSWitness.Linux.HandlerEntry":
        "ab5bcff4a5b1f886a25a250a68df2065e9e98736031086e25024693b996d02f5",
    "OSWitness.Linux.frameFailWritesWith":
        "4202ba87b921b246ecc632f00e1e0974728b3341200d2be1e93a553dbfcf1720",
    "OSWitness.Linux.mprotectRow":
        "8e55d694dcf8a1e17971709818beb92dcb03945497f1ec9804e5a8893354d7ea",
    "OSWitness.Linux.brkRow":
        "c0bae4e67ebdc6e68b13578e4a348c98aa5848ed6c2d233259c08872bc0c44dc",
}


def host_signed(x, y):
    if x[0] in REOPENED_HOST:
        return y[6].startswith("pending (")
    if x[0] in RESIGNED_HOST:
        return y[6] == f"accepted (Doug {RESIGNED_HOST[x[0]][0]}; text before: Doug {SIGNED})"
    return (x[0] in SIGNED_HOST and x[6].startswith("pending")
            and y[6] == f"accepted (Doug {SIGNED} signed batch; was: {x[6]})")


def ledger_signed(clause, old, new):
    if clause in REOPENED_LEDGER:
        return old[3] == new[3] and new[4] == "pending"
    return (clause in SIGNED_LEDGER and old[3] == new[3]
            and old[4] == "pending" and new[4] == "accepted")


def premises(root, show):
    path = root / HOST
    if path.is_symlink() or hashlib.sha256(path.read_bytes()).hexdigest() != HOST_SHA:
        raise ValueError("wrong archived host premises")
    old = path.read_text().splitlines()
    current = (Path(__file__).resolve().parents[1] / HOST).read_text().splitlines()
    if old[0] != current[0]:
        raise ValueError("host premise schema changed")
    hits = []
    added = current[len(old):]
    if {r.split("\t")[0]: hashlib.sha256(r.encode()).hexdigest() for r in added} != ADDED_HOST or (
            len(added) != len(ADDED_HOST)):
        raise ValueError("missing, changed or unexpected added host premise")
    for a, b in zip(old[1:], current[1:len(old)], strict=True):
        x, y = a.split("\t"), b.split("\t")
        if len(y) != 8 or any(x[i] != y[i] for i in (0, 1, 2, 4, 7)) or (
                x[6] != y[6] and not host_signed(x, y)):
            raise ValueError("changed premise identity, owner, verdict or level")
        if x[0] in RESIGNED_HOST and hashlib.sha256(b.encode()).hexdigest() != RESIGNED_HOST[x[0]][1]:
            raise ValueError("changed text of a host premise signed again")
        if x[0] in REOPENED_HOST and hashlib.sha256(b.encode()).hexdigest() != REOPENED_HOST[x[0]]:
            raise ValueError("changed text of a reopened host premise")
        if b.count("[v0.2") != 2:
            raise ValueError("host citation count")
        for i in (3, 5):
            if f"[v0.2/premises/{x[0]}/{i}]" not in y[i] or not x[i]:
                raise ValueError("missing host reference")
            if x[0] == show:
                hits.append((i, x[i]))
    print("Verified identity, owner, verdict, level and citations of", len(old) - 1, "archived host premises")
    print("Verified the fixed text of", len(added), "host premises added later, not their evidence")
    return hits


def archive(root):
    """Hash paths and lengths as well as contents. Reject extra and missing records."""
    h = hashlib.sha256()
    files = {}
    for path in sorted((root / LEDGER).glob("*.tsv")):
        if path.is_symlink():
            raise ValueError(path)
        data = path.read_bytes()
        h.update(path.name.encode() + b"\0" + len(data).to_bytes(8, "big") + data)
        files[path.name] = data.decode().splitlines()[1:]
    return h.hexdigest(), files


def verify(root, show=None):
    digest, files = archive(root)
    if digest != ARCHIVE:
        raise ValueError("incorrect evidence bundle")
    keys = set()
    reopened = set()
    hits = premises(root, show)
    ledger = Path(__file__).resolve().parents[1] / LEDGER
    if any(p.is_symlink() for p in ledger.glob("*.tsv")):
        raise ValueError("linked ledger")
    if {p.name for p in ledger.glob("*.tsv")} != set(files):
        raise ValueError("wrong ledger table set")
    for name, original in files.items():
        old = {l.split("\t")[0]: l.split("\t") for l in original}
        if len(old) != len(original):
            raise ValueError("duplicate archived row")
        seen = set()
        for line in (ledger / name).read_text().splitlines()[1:]:
            cells = line.split("\t")
            if cells[0] in seen:
                raise ValueError("duplicate clause")
            seen.add(cells[0])
            if cells[0] in REOPENED_LEDGER:
                if hashlib.sha256(line.encode()).hexdigest() != REOPENED_LEDGER[cells[0]]:
                    raise ValueError("changed text of a reopened ledger row")
                reopened.add(cells[0])
            for i, field in enumerate(cells):
                if "[v0.2" not in field:
                    continue
                if field.count("[v0.2") != 1:
                    raise ValueError("ambiguous citation")
                ref, = REF.findall(field)
                if ref != (Path(name).stem, cells[0], str(i)):
                    raise ValueError("wrong evidence key")
                value = old[cells[0]][i]
                if not value or (old[cells[0]][3:5] != cells[3:5]
                                 and not ledger_signed(cells[0], old[cells[0]], cells)):
                    raise ValueError("missing evidence or changed verdict")
                if cells[0] == show:
                    hits.append((i, value))
                keys.add((name, cells[0], i))
    if reopened != set(REOPENED_LEDGER):
        raise ValueError("missing reopened ledger row")
    if hashlib.sha256(repr(sorted(keys)).encode()).hexdigest() != KEYS:
        raise ValueError("incomplete or unexpected citations")
    if show and not hits:
        raise ValueError("no matching references")
    for i, value in hits:
        print(i, value)
    print("Verified", len(keys), "archived fields")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("archive", type=Path)
    p.add_argument("--show", help="print archived fields for this exact clause")
    a = p.parse_args()
    verify(a.archive, a.show)
