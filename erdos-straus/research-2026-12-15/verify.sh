#!/bin/sh
# Replay just the six checks nearest the stopping point.
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp)
trap 'rm -f "$tmp"' EXIT
for name in shared_boundary retain23 split289 cube_axes complement_two partial_split
do
    nice -n 10 python3 -B "$name.py" > "$tmp"
    cmp "$name.log" "$tmp"
    echo "$name matched"
done
