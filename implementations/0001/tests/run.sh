#!/usr/bin/env bash
# Run from any directory. Only the test generator needs Python.
set -euo pipefail
cd "$(dirname "$0")/.."
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
compiler=${CXX:-c++}
flags=(-std=c++17 -O2 -Wall -Wextra -Wpedantic)
data=../../verification/0001

"$compiler" "${flags[@]}" tests/smoke.cpp -o "$build/smoke"
"$build/smoke"
"$compiler" "${flags[@]}" main.cpp -o "$build/cli"
"$build/cli" < "$data/example.txt" > "$build/bounded"
"$build/cli" --adaptive < "$data/example_adaptive.txt" > "$build/full"
diff -u <(echo '1 2 4') "$build/bounded"
diff -u <(echo '0 1 2') "$build/full"
"$build/cli" --pieces < "$data/example.txt" > "$build/pieces"
grep -qx '# pieces' "$build/pieces"
if printf '3 2 1\n0 1\n1 0\n' | "$build/cli" 2>/dev/null; then
    echo 'duplicate edge accepted' >&2
    exit 1
fi
echo 'PASS CLI'

"$compiler" "${flags[@]}" -DNDEBUG tests/sweep.cpp -o "$build/sweep"
python3 -B tests/cases.py | "$build/sweep"
python3 -B tests/cases.py --random | "$build/sweep"
