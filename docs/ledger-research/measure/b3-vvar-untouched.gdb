set pagination off
set confirm off
set print thread-events off
set follow-fork-mode parent
catch syscall mmap munmap mremap
set $first = 1
commands 1
  silent
  if $first
    info proc mappings
    set $first = 0
  end
  printf "SYS x8=%d x0=0x%lx x1=0x%lx x2=0x%lx x3=0x%lx x4=0x%lx\n", $x8, $x0, $x1, $x2, $x3, $x4
  continue
end
run < /dev/null
info proc mappings
quit
