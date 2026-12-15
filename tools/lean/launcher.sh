#!/bin/zsh
# Run a program Lean built, under its memory cap. Built next to the program by lean_binary.
self=${0:A}
gb=@GB@
# The interactive server (one argument, the app) stays small, and stays up: reserve little.
[[ $# == 1 ]] && gb=1
exec $self.capped --gb $gb -- $self.bin "$@"
