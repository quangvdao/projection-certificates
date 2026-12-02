#!/bin/sh
# Generate the FastBool timing certificates and time their kernel checks.
# Usage: scripts/fastbool_timing.sh [name ...]   (run from the repository root)
# Each run: /usr/bin/time -l lake env lean, at LEAN_NUM_THREADS=4, with the
# load average recorded before and after. Results go to timing/<name>.txt.
set -e
D=ProjectionCertificates/Tests/FastBoolTiming
SEG_SMALL='[[0.03,0.35,"mul",1.4],[0.35,0.9,"add",0.03],[0.9,7.5,"mul",1.15],[7.5,10,"add",0.12]]'
SEG_MID='[[0.03,0.35,"mul",1.4],[0.35,0.9,"add",0.0156],[0.9,6.5,"mul",1.15],[6.5,10,"add",0.06]]'
gen() {
  case "$1" in
    Ratio110) python3 scripts/fastbool_certificate.py --ratio 1.1 --emit $D/$1.lean --namespace $1 ;;
    Ratio101) python3 scripts/fastbool_certificate.py --ratio 1.01 --emit $D/$1.lean --namespace $1 ;;
    Seg58) python3 scripts/fastbool_certificate.py --segments "$SEG_SMALL" --emit $D/$1.lean --namespace $1 ;;
    Seg104) python3 scripts/fastbool_certificate.py --segments "$SEG_MID" --emit $D/$1.lean --namespace $1 ;;
    ImportOnly) : ;;
  esac
}
mkdir -p timing
export LEAN_NUM_THREADS=4
for name in "$@"; do
  gen "$name" > timing/$name.gen.json
  {
    echo "load before: $(uptime)"
    /usr/bin/time -l lake env lean $D/$name.lean 2>&1
    echo "load after: $(uptime)"
  } > timing/$name.txt 2>&1
done
