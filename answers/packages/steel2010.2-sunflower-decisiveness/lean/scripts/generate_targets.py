#!/usr/bin/env python3
"""Generate identical Challenge/Solution signatures; --check performs no writes.

The proof delimiter, not a bare := token, terminates each signature. This
allows named arguments and local lets inside theorem statements.
"""
import argparse
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ARGS = {
    'block_card': 'e m b',
    'a_above': 'm b h',
    'block_closed': 'e m b',
    'good_card': 'e ms',
    'falling_join': 'e b c',
    'count_formula': 'e ms',
    'used_le': 'ms bs',
    'excessive_occupancy_zero': 'e ms bs h',
    'full_card': 'e n',
    'total_positive': 'e n he',
    'probability_formula': 'e ms',
    'coefficient_convolution': 'm ms b',
    'count_by_coefficients': 'e ms',
    'zero_color': 'e ms',
    'remove_zero_colors': 'e ms',
    'one_color_step': 'e ms',
    'singleton_petals': 'e r',
    'positive_weight_uses_slots': 'ms bs hp hw',
    'too_many_colors': 'e ms hp h',
    'a_one_positive': 'm hm',
    'good_positive': 'e ms hp h',
    'capacity_iff': 'e ms hp',
    'merge_singles': "support obs t t' colors hempty hpair hmerge hsingle",
    'overlap_prevents_uniqueness': 'support obs t colors restrict ambiguous unique',
    'observation_monotonicity': 'small large t determines unique',
}
BEGIN = '-- BEGIN SHARED DEFINITIONS\n'
END = '-- END SHARED DEFINITIONS\n'


def generated():
    defs = (ROOT / 'Sunflower/Defs.lean').read_text()
    shared = defs[defs.index(BEGIN):defs.index(END) + len(END)]
    source = (ROOT / 'Sunflower/Main.lean').read_text()
    signatures = {}
    for match in re.finditer(r'^theorem (\w+)\b', source, re.M):
        end = source.index(':= by\n', match.start())
        signatures[match[1]] = source[match.start():end].rstrip()
    assert list(signatures) == list(ARGS), 'update explicit argument map after adding a theorem'
    common = '\nnamespace SunflowerChallenge\nopen Sunflower\nopen scoped BigOperators\n\n'
    challenge = 'import Mathlib\n\n' + shared + common
    solution = 'import Sunflower.Main\n' + common
    for name, signature in signatures.items():
        challenge += signature + ' := by\n  sorry\n\n'
        solution += signature + f' := by\n  exact Sunflower.{name} {ARGS[name]}\n\n'
    challenge += 'end SunflowerChallenge\n'
    solution += 'end SunflowerChallenge\n'
    config = {
        'challenge_module': 'Sunflower.Challenge',
        'solution_module': 'Sunflower.Solution',
        'theorem_names': ['SunflowerChallenge.' + name for name in ARGS],
        'definition_names': [],
        'permitted_axioms': ['propext', 'Quot.sound', 'Classical.choice'],
        'enable_nanoda': True,
    }
    audit = 'import Lean.Elab.Command\nimport Sunflower.Defs\nimport Sunflower.Main\nimport Sunflower.Solution\n\n-- Enforcing target and complete-library audit after the pinned build.\n'
    for namespace in ('Sunflower', 'SunflowerChallenge'):
        audit += '\n'.join(f'#print axioms {namespace}.{n}' for n in ARGS) + '\n'
    audit += '\nopen Lean Elab Command\nrun_cmd do\n  let env ← getEnv\n  let allowed : List Name := [``propext,``Classical.choice,``Quot.sound]\n  let modules : List Name := [`Sunflower.Defs,`Sunflower.Main,`Sunflower.Solution]\n  let mut checked : Nat := 0\n  for (m,d) in env.header.moduleNames.zip env.header.moduleData do\n    if modules.contains m then\n      for c in d.constNames do\n        let axioms ← Lean.collectAxioms c\n        unless axioms.all allowed.contains do throwError "{c} depends on {axioms}"\n        checked := checked+1\n  unless checked>0 do throwError "No library declarations audited"\n  logInfo m!"Audited {checked} public/private Sunflower declarations."\n'
    return {'palomar/Sunflower/Challenge.lean': challenge,
            'palomar/Sunflower/Solution.lean': solution,
            'palomar/Sunflower/comparator.json': json.dumps(config, indent=2) + '\n',
            'scripts/Audit.lean': audit}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--check', action='store_true')
    args = ap.parse_args()
    for relative, text in generated().items():
        path = ROOT / relative
        if args.check:
            assert path.read_text() == text, f'{relative}: generated source differs'
        else:
            path.write_text(text)
    print(f'PASS: {len(ARGS)} identical Challenge/Solution target signatures; source generation current.')


if __name__ == '__main__':
    main()
