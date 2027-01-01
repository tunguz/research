#!/bin/sh
# Run verify.sh fetch sources build once to prepare the pinned CLMX dependencies.
# sh deficit_verify.sh build trace control
# sh deficit_verify.sh export rust
set -eu
src=$(cd "$(dirname "$0")" && pwd)
cd "$src/../../.."
if [ -x "$PWD/.tools/mag/bin/lean" ]; then
  export PATH="$PWD/.tools/mag/bin:$PATH"
fi
unset LEAN_PATH
export LEAN_ABORT_ON_PANIC=1
lean --version | grep -F 0b77e12952ad39077d80d8bd6b66d601f225c321
exec "${PYTHON:-python3}" -B -u "$src/deficit_audit.py" "$@"

