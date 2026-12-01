set pagination off
set confirm off
set auto-solib-add off
set sysroot /
file /home/vltanh/.elan/toolchains/leanprover--lean4---v4.37.0-rc1/bin/leanchecker
attach 292197
catch syscall exit_group
commands
  silent
  printf "CHECKER_EXIT_GROUP_CODE=%ld\n", $rdi
  detach
  quit
end
continue
