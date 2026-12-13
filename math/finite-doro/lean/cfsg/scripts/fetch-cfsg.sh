#!/bin/sh
# Fetch only the AxiomMath sources and data used by the default target.
# In particular, skip unrelated certificate paths that collide on macOS.
set -eu
cd "$(dirname "$0")/.."
dest=.lake/packages/cfsg
rev=$(python3 -c 'import json
print(next(p["rev"] for p in json.load(open("lake-manifest.json"))["packages"] if p["name"] == "cfsg"))')
if [ -e "$dest" ]; then
  if [ -d "$dest/.git" ] && [ "$(git -C "$dest" rev-parse HEAD)" = "$rev" ]; then
    echo "Existing CFSG checkout at $rev left unchanged."
    exec python3 -B scripts/prepare-bridges.py
  fi
  echo "Expected a fresh checkout or $rev at $dest. Existing directory left unchanged." >&2
  exit 1
fi
mkdir -p .lake/packages
tmp=$(mktemp -d .lake/packages/.fetch-cfsg.XXXXXX)
trap 'rm -rf "$tmp"' EXIT
git init -q "$tmp"
git -C "$tmp" remote add origin https://github.com/AxiomMath/CFSG.git
git -C "$tmp" config remote.origin.promisor true
git -C "$tmp" config remote.origin.partialclonefilter blob:none
git -C "$tmp" config core.sparseCheckout true
git -C "$tmp" config core.sparseCheckoutCone false
cp scripts/sparse-patterns "$tmp/.git/info/sparse-checkout"
git -C "$tmp" fetch --no-tags --filter=blob:none --depth=1 origin "$rev"
git -C "$tmp" checkout --quiet --detach "$rev"
mv "$tmp" "$dest"
trap - EXIT
exec python3 -B scripts/prepare-bridges.py
