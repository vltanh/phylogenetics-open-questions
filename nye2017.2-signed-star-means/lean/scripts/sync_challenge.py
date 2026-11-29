#!/usr/bin/env python3
"""Generate/check the standalone Challenge and exact Solution statement copies."""
from pathlib import Path
import sys
import re

root = Path(__file__).resolve().parents[1]
items = [
 ('Main', 'objective_expansion', 'w v x'),
 ('Main', 'candidate_value', 'w v a hW'),
 ('Main', 'minimizer_iff', 'w v hW x'),
 ('Main', 'exists_minimizer', 'w v hW'),
 ('Main', 'unique_ray_minimizer_iff', 'w v hW a ha hstrict x'),
 ('Main', 'zero_mass_minimizer_iff', 'w v hW x'),
 ('Main', 'negative_mass_no_minimizer', 'w v hW x'),
 ('Selector', 'tripod_positive_minimizer', 't ht x'),
 ('Selector', 'tripod_negative_minimizer', 't ht x'),
 ('Selector', 'tripod_zero_minimizer', 'x'),
 ('Selector', 'no_continuous_selector', 'f hf'),
 ('Selector', 'any_negative_weight_nonunique', 'w hW j hj'),
]
intro = '''\nnamespace SignedStarChallenge
open SignedStar
variable {α : Type*} [DecidableEq α] {ι : Type*} [Fintype ι]
\n'''
challenge = (root/'SignedStar/Defs.lean').read_text() + intro
solution = '''module

public import SignedStar.Selector

@[expose] public section
''' + intro
for module, name, args in items:
    text = (root/f'SignedStar/{module}.lean').read_text()
    start = text.index(f'theorem {name} ')
    end = text.index(':= by', start)
    statement = re.sub(r"(?<![\w.])Star\b", "SignedStar.Star", text[start:end])
    challenge += statement + ':= by\n  sorry\n\n'
    solution += statement + f':= by\n  exact SignedStar.{name} {args}\n\n'
challenge += 'end SignedStarChallenge\n'
solution += 'end SignedStarChallenge\n'
for name, contents in [('Challenge',challenge),('Solution',solution)]:
    path = root/f'palomar/SignedStar/{name}.lean'
    if '--check' in sys.argv:
        if path.read_text() != contents:
            raise SystemExit(f'{name}: definitions or statements are out of sync')
    else:
        path.write_text(contents)
print('Challenge definitions and Solution statements match their library sources.')
