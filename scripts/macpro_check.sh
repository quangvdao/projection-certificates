#!/bin/sh
# Build Lean targets of this worktree on macpro, one build at a time.
#
# Usage (from the root of a projection-certificates worktree on the laptop):
#   sh scripts/macpro_check.sh NAME [TARGET...]
#
# The script copies the worktree (without .git, .lake and timing/) to
# macpro:~/Documents/Lean/projection-certificates-worktrees/NAME. On the first
# run it links the Lake packages of the main macpro checkout and clones its
# build directory, so only changed modules are rebuilt. It then runs
# `lake build TARGET...` (the default targets when none is given) with
# LEAN_NUM_THREADS=4 under a machine-wide lock (/usr/bin/lockf), so builds
# from parallel workers never overlap. The output ends with the
# `/usr/bin/time -l` summary (wall time, maximum resident set size). The exit status is that of `lake build`.
set -eu
if [ $# -lt 1 ]; then
  echo "usage: $0 NAME [TARGET...]" >&2
  exit 2
fi
name=$1
shift
main=Documents/Lean/projection-certificates
remote=Documents/Lean/projection-certificates-worktrees/$name
ssh macpro "set -e
  mkdir -p ~/$remote/.lake
  [ -e ~/$remote/.lake/packages ] || ln -s ~/$main/.lake/packages ~/$remote/.lake/packages
  [ -d ~/$remote/.lake/build ] || cp -cR ~/$main/.lake/build ~/$remote/.lake/build"
rsync -a --delete --exclude .git --exclude .lake --exclude timing ./ "macpro:$remote/"
ssh macpro "cd ~/$remote && export PATH=/opt/homebrew/bin:\$PATH LEAN_NUM_THREADS=4 &&
  echo \"load before: \$(uptime)\" &&
  /usr/bin/lockf -t 14400 /tmp/projection-certificates-build.lock \
    /usr/bin/time -l nice -n 10 lake build $*"
