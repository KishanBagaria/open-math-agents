#!/bin/sh
set -eu
cd "$(dirname "$0")"
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
for name in LocalWindow Window64 PrimeSieve
do
  lean -DautoImplicit=false -R . -o "$name.olean" "$name.lean"
  leanchecker "$name"
done
lean BoundsAudit.lean
