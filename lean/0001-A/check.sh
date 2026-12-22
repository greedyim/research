#!/bin/sh
set -eu
cd "$(dirname "$0")"
# Give Comparator a clean workspace, even after an ordinary Lake build.
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp ./*.lean lean-toolchain lakefile.toml lake-manifest.json comparator.json "$work/"
cd "$work"
lake comparator --paranoid
