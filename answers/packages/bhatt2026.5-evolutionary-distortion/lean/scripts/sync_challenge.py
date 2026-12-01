#!/usr/bin/env python3
"""Independent shared definitions and literal target signatures; does not run Lean."""
import argparse
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
TARGETS = [
    ('Range', 'exponential_identity', 'u v c hc'),
    ('Calibration', 'straddling_calibration', 'g L H a b ha hb hs u v hu hv hcross'),
    ('Calibration', 'common_diameter_calibration', 'g L H a b ha hb hs u v hu hv hdiam'),
    ('Calibration', 'calibration_iff_secants', 'g L H a b hL ha hb hg'),
    ('Calibration', 'secants_iff_derivatives', "g g' L H a b hLH hg"),
    ('Rigidity', 'shift_rigidity', 'g hzero hmono'),
    ('Rigidity', 'kernel_rigidity', 'f hzero hpos hanti'),
    ('Mixtures', 'profile_derivative', 'M t'),
    ('Mixtures', 'variance_formula', 'M t'),
    ('Mixtures', 'effective_derivative', 'M t'),
    ('Mixtures', 'effective_antitone', 'M'),
    ('Mixtures', 'effective_at_zero', 'M'),
    ('Mixtures', 'mixture_calibration_iff', 'M L H a b hL hLH ha hb'),
    ('Mixtures', 'mixture_distance_bounds', 'M L H hLH u v hu hv hdiam'),
    ('Mixtures', 'effective_limit', 'M k hk'),
    ('Mixtures', 'uniform_lower_iff', 'M k hk a ha'),
    ('Mixtures', 'effective_strictAnti', 'M hmix'),
    ('Mixtures', 'mixture_shift_iff_constant', 'M'),
    ('Obstructions', 'mixed_rate_shift_obstruction', 'M hmix s t c hs hst hc'),
    ('Obstructions', 'collapse_distance_exact', ''),
    ('Obstructions', 'uncalibrated_collapse', ''),
    ('Noise', 'relative_noise_bound', "p q p' q' δ hδ hp hq hep heq"),
    ('Noise', 'calibrated_noise_interval', "M L H δ hLH hδ hpositive u v p' q' hu hv hdiam hep heq"),
    ('Noise', 'noise_bound_sharp', 'δ hδ0 hδ1'),
    ('Gamma', 'gamma_calibration_iff', 'α L H a b hα hL hLH ha hb'),
    ('Gamma', 'gamma_positive_saturation', 'α ε hα hε'),
]


def generated():
    definitions = (ROOT/'EvolutionaryDistortion/Defs.lean').read_text().removeprefix('import Mathlib\n').strip()
    context = ('noncomputable section\nopen Set Filter\nopen scoped BigOperators Topology\n'
               'namespace EvolutionaryDistortionChallenge\n\nopen EvolutionaryDistortion\n\n'
               'variable {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]\n\n')
    challenge = 'import Mathlib\n\n-- BEGIN SHARED DEFINITIONS\n'+definitions+'\n-- END SHARED DEFINITIONS\n\n'+context
    solution = 'import EvolutionaryDistortion.Gamma\n\n'+context
    for module, name, arguments in TARGETS:
        source = (ROOT/f'EvolutionaryDistortion/{module}.lean').read_text()
        match = re.search(r'^theorem '+re.escape(name)+r'\b[\s\S]*? := by\n', source, re.M)
        if match is None:
            raise RuntimeError(f'Cannot find {name}')
        signature = match.group(0).removesuffix(' := by\n')
        challenge += signature+' := by\n  sorry\n\n'
        solution += signature+f' := by\n  exact EvolutionaryDistortion.{name} {arguments}\n\n'
    challenge += 'end EvolutionaryDistortionChallenge\n'
    solution += 'end EvolutionaryDistortionChallenge\n'
    comparator = {
        'challenge_module': 'EvolutionaryDistortion.Challenge',
        'solution_module': 'EvolutionaryDistortion.Solution',
        'theorem_names': ['EvolutionaryDistortionChallenge.'+name for _, name, _ in TARGETS],
        'definition_names': [],
        'permitted_axioms': ['propext', 'Quot.sound', 'Classical.choice'],
        'enable_nanoda': True,
    }
    audit = 'import EvolutionaryDistortion.Gamma\n\n-- Intended post-build audit; not executed for this draft.\n'
    audit += '\n'.join('#print axioms EvolutionaryDistortion.'+name for _, name, _ in TARGETS)+'\n'
    return {
        'palomar/EvolutionaryDistortion/Challenge.lean': challenge,
        'palomar/EvolutionaryDistortion/Solution.lean': solution,
        'palomar/EvolutionaryDistortion/comparator.json': json.dumps(comparator,indent=2)+'\n',
        'scripts/Audit.lean': audit,
    }


if __name__ == '__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--check',action='store_true')
    args=parser.parse_args()
    for path, content in generated().items():
        dest=ROOT/path
        if args.check:
            if not dest.exists() or dest.read_text()!=content:
                raise SystemExit('OUT OF SYNC: '+path)
        else:
            dest.parent.mkdir(parents=True,exist_ok=True)
            dest.write_text(content)
    print(f"{'CHECKED' if args.check else 'WROTE'} independent definitions and {len(TARGETS)} exact targets")
