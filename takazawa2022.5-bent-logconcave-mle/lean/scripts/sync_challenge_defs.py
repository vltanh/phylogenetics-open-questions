#!/usr/bin/env python3
"""Regenerate or verify independent Palomar copies; does not invoke Lean."""
from pathlib import Path
import argparse
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parents[1]
MODULES = ['Defs', 'Orientation', 'Normalizer', 'Profiles', 'Minima', 'StarModel', 'SourceDensity']
TARGETS = '''secant_bound_iff bent_iff_union_scaled pair_midpoint_counterexample
star_exact_union star_scaled_convex optimal_over_star_union glue_first_piece affine_star_iff affine_star_nonconvex
mass_continuous mass_pos mass_linear_lower mass_quadratic_upper explicit_improvement
mass_strictConvex mass_coercive_lower branch_min_exists_unique branch_zero_min_iff
branch_positive_min orientation_strict profile_center_lower profile_envelope_lower
profile_mass_lower profile_likelihood_bound profile_equality feasible_envelope feasible_bound
likelihood_optimal_iff weighted_loglikelihood equal_weight_minimizers heavier_endpoint_unique
ordinary_equal_weights_unique equal_weight_complete source_nonunique positive_arm_densities_differ
source_logs_bent source_density_common_origin source_density_zero_unused source_density_zero_tail
source_density_interval_mass'''.split()
PAL = ROOT / 'palomar' / 'BentLikelihood'


def body(s):
    return s.split('namespace BentLikelihood\n', 1)[1].rsplit('end BentLikelihood', 1)[0].strip()


def products():
    contents = {m: (ROOT / 'BentLikelihood' / (m + '.lean')).read_text() for m in MODULES}
    signatures = {}
    for m, s in contents.items():
        for hit in re.finditer(r'^theorem\s+(\w+)\b', s, flags=re.M):
            name = hit.group(1)
            end = s.find(':=', hit.end())
            if end < 0:
                continue
            signatures[name] = (s[hit.start():end].rstrip(), m)
    missing = set(TARGETS) - set(signatures)
    assert not missing, missing
    defs = body(contents['Defs'])
    header = 'import Mathlib\n\nnoncomputable section\nopen Set MeasureTheory\nnamespace BentLikelihoodChallenge\n\n'
    challenge = header + '/- Independent canonical definitions. No solution imports. -/\n' + defs + '\n\n'
    for name in TARGETS:
        challenge += signatures[name][0] + ' := by\n  sorry\n\n'
    challenge += 'end BentLikelihoodChallenge\n'
    solution = header + '/- Standalone replay of the source-reviewed, uncompiled canonical proof draft. -/\n\n'
    for m in MODULES:
        solution += '/- Canonical module: ' + m + '.lean -/\n' + body(contents[m]) + '\n\n'
    solution += 'end BentLikelihoodChallenge\n'
    config = {'challenge_module': 'BentLikelihood.Challenge', 'solution_module': 'BentLikelihood.Solution',
              'theorem_names': ['BentLikelihoodChallenge.' + x for x in TARGETS],
              'definition_names': [], 'permitted_axioms': ['propext', 'Quot.sound', 'Classical.choice'],
              'enable_nanoda': True}
    audit = 'import BentLikelihood.SourceDensity\n\n' + '\n'.join('#print axioms BentLikelihood.' + x for x in TARGETS) + '\n'
    manifest = {'status': 'static copy verification only; no Lean elaboration or kernel check',
                'canonical_namespace': 'BentLikelihood', 'challenge_namespace': 'BentLikelihoodChallenge',
                'canonical_modules': {m: hashlib.sha256(contents[m].encode()).hexdigest() for m in MODULES},
                'independent_challenge_targets': len(TARGETS),
                'targets': {name: {'module': signatures[name][1], 'signature_sha256': hashlib.sha256(signatures[name][0].encode()).hexdigest()} for name in TARGETS}}
    return {PAL/'Challenge.lean': challenge, PAL/'Solution.lean': solution,
            PAL/'comparator.json': json.dumps(config, indent=2)+'\n', ROOT/'scripts'/'Audit.lean': audit,
            PAL/'source-sync.json': json.dumps(manifest, indent=2)+'\n'}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    for path, content in products().items():
        if args.check:
            assert path.read_text() == content, 'Out of sync: ' + str(path)
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(content)
    print(json.dumps({'ok': True, 'targets': len(TARGETS), 'mode': 'check' if args.check else 'write', 'lean_executed': False}))

if __name__ == '__main__':
    main()
