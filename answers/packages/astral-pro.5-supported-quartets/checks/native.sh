#!/usr/bin/env bash
set -euo pipefail

binary="$(realpath "$1")"
fixture="$(mktemp -d)"
trap 'rm -rf -- "$fixture"' EXIT

printf '%s\n' '((A,A)100,B,C,D);' > "$fixture/contracted.nwk"
printf '%s\n' '((A,B),(C,D));' > "$fixture/ab.nwk"
printf '%s\n' '((A,C),(B,D));' > "$fixture/ac.nwk"
printf '%s\n' '((A,D),(B,C));' > "$fixture/ad.nwk"

for pairing in ab ac ad; do
    "$binary" --seed 233 -t 1 -u 0 -C -c "$fixture/$pairing.nwk"         "$fixture/contracted.nwk" > "$fixture/species.nwk" 2> "$fixture/score.log"
    expected=0
    if [[ "$pairing" == ad ]]; then
        expected=1
    fi
    rg -x "Score: $expected" "$fixture/score.log"
done
