"""Synchronize independent Palomar source; --check performs static verification only."""
from pathlib import Path
import argparse
import json
import re
import hashlib
import zipfile
import yaml
import jsonschema

ROOT = Path(__file__).resolve().parents[1]
MODULES = ['Defs', 'SamplingDefs', 'Algebra', 'Model', 'Sampling']
TARGETS = ['pair_coordinate_difference', 'pair_coordinate_square', 'sample_mean_centered_square', 'empirical_projection_mean_eq', 'empirical_projection_second_eq', 'empirical_projected_score_eq', 'empirical_centering_identity', 'empirical_centered_pair_score_eq', 'fixed_center_remainder', 'max_folded_identity', 'min_folded_identity', 'ray_zero_score_is_maximum', 'ray_zero_score_folded', 'origin_score_complement', 'origin_score_when_concordant_largest', 'residual_minimum_when_concordant_largest', 'moment_mass_one', 'moment_first_difference', 'moment_total_second', 'concordant_second_gap', 'concordant_second_strict', 'majority_threshold', 'population_pair_score_polynomial', 'critical_concordant_probability', 'critical_conditional_mean', 'critical_origin_score', 'critical_majority_score', 'critical_score_jump', 'critical_score_jump_positive', 'frechet_anchor_score', 'critical_frechet_score', 'centered_population_score', 'centered_population_preference', 'critical_centered_score', 'discordant_average_difference_covariance', 'discordant_average_variance', 'discordant_half_difference_variance', 'root_score_average_variance', 'root_score_average_difference_covariance', 'anchored_discordant_half_difference_variance', 'centered_symmetric_variance', 'conditional_mean_equation', 'star_covariance_entries', 'star_covariance_decomposition', 'minimum_common_shift', 'star_score_decomposition', 'nonnegative_affine_velocity_eq_zero', 'coalescent_exp_bounds', 'critical_exponential', 'coalescent_majority_threshold', 'coalescent_concordant_preference', 'actual_critical_jump_positive', 'iid_vector_clt', 'iid_folded_clt', 'iid_threeway_clt', 'sampling_limit_with_remainder', 'binary_score_integral', 'binary_score_weak_limit', 'score_two_atom_limit', 'binary_score_variation', 'binary_score_variation_pos', 'probability_integral_transform', 'bootstrap_probability_limit', 'shifted_fold_identity', 'symmetrized_fold_identity', 'shifted_fold_not_constant']


def module_body(name):
    s = (ROOT / 'lean/CoalescentPCA' / f'{name}.lean').read_text()
    s = re.sub(r'^import .*\n', '', s, flags=re.M)
    s = s.replace('noncomputable section\n', '', 1)
    s = s.replace('namespace CoalescentPCA\n', '', 1)
    s = s.rsplit('end CoalescentPCA', 1)[0].strip()
    return s


def outputs():
    prefix = 'import Mathlib\n\nnoncomputable section\nnamespace CoalescentPCAChallenge\n'
    solution = prefix + '\n\n'.join(f'section {m}\n{module_body(m)}\nend {m}' for m in MODULES)
    solution += '\n\nend CoalescentPCAChallenge\n'
    headers = {}
    for m in MODULES:
        text = module_body(m)
        for match in re.finditer(r'^theorem (\w+)\b([\s\S]*?) := by\n', text, re.M):
            if match.group(1) in TARGETS:
                headers[match.group(1)] = match.group(0).removesuffix('by\n')
    assert set(headers) == set(TARGETS), set(TARGETS) - set(headers)
    challenge = prefix + '\nsection Definitions\n' + module_body('Defs') + '\n\n' + module_body('SamplingDefs') + '\nend Definitions\n'
    challenge += '\nopen MeasureTheory ProbabilityTheory Filter\nopen scoped Topology RealInnerProductSpace\n\n'
    challenge += '\n\n'.join(headers[n] + 'by\n  sorry' for n in TARGETS)
    challenge += '\n\nend CoalescentPCAChallenge\n'
    config = {'challenge_module': 'CoalescentPCA.Challenge', 'solution_module': 'CoalescentPCA.Solution',
              'theorem_names': ['CoalescentPCAChallenge.'+n for n in TARGETS],
              'definition_names': [], 'permitted_axioms': ['propext', 'Quot.sound', 'Classical.choice'],
              'enable_nanoda': True}
    audit = 'import CoalescentPCA\nimport CoalescentPCA.Solution\n\n'
    audit += '\n'.join('#print axioms CoalescentPCA.'+n for n in TARGETS) + '\n'
    return {'lean/palomar/CoalescentPCA/Challenge.lean': challenge,
            'lean/palomar/CoalescentPCA/Solution.lean': solution,
            'lean/palomar/CoalescentPCA/comparator.json': json.dumps(config, indent=2)+'\n',
            'lean/scripts/Audit.lean': audit}


def verify():
    for name, expected in outputs().items():
        assert (ROOT/name).read_text() == expected, name
    for p in (ROOT/'lean').rglob('*.lean'):
        if p.name == 'Challenge.lean':
            continue
        # Comments may describe intended audits; inspect only source lines.
        assert not re.search(r'^\s*(axiom|unsafe)\b|\b(sorry|admit|sorryAx|native_decide)\b', p.read_text(), re.M), p
    schema = json.loads((ROOT/'checks/formalization.schema.json').read_text())
    metadata = yaml.safe_load((ROOT/'lean/palomar/CoalescentPCA/formalization.yaml').read_text())
    jsonschema.validate(metadata, schema)
    aligned = [entry['lean'] for entry in metadata['alignment']['statements']]
    assert len(aligned) == len(TARGETS)
    assert set(aligned) == {'CoalescentPCAChallenge.' + name for name in TARGETS}
    assert (ROOT/'lean/lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.37.0-rc1'
    manifest = json.loads((ROOT/'lean/lake-manifest.json').read_text())
    assert manifest['name'] == 'CoalescentPCA'
    assert manifest['packages'][0]['rev'] == '31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
    print(f'Static sources, definitions, {len(TARGETS)} signatures, metadata, and pins match. Lean was not run.')


def bundle():
    excluded = {'.aux', '.log', '.out', '.toc', '.pyc'}
    paths = sorted(p for p in ROOT.rglob('*') if p.is_file() and p.suffix not in excluded
                   and '__pycache__' not in p.parts and p.name not in {'submission.zip', 'SHA256SUMS', 'ARCHIVE_SHA256'})
    digest = ''.join(hashlib.sha256(p.read_bytes()).hexdigest()+'  '+p.relative_to(ROOT).as_posix()+'\n' for p in paths)
    (ROOT/'SHA256SUMS').write_text(digest)
    paths.append(ROOT/'SHA256SUMS')
    with zipfile.ZipFile(ROOT/'submission.zip', 'w', compression=zipfile.ZIP_DEFLATED, compresslevel=9) as z:
        for p in paths:
            zi = zipfile.ZipInfo(p.relative_to(ROOT).as_posix(), date_time=(1980,1,1,0,0,0))
            zi.compress_type = zipfile.ZIP_DEFLATED
            zi.external_attr = 0o100644 << 16
            z.writestr(zi, p.read_bytes())
    sha = hashlib.sha256((ROOT/'submission.zip').read_bytes()).hexdigest()
    (ROOT/'ARCHIVE_SHA256').write_text(sha+'  submission.zip\n')
    print('Archive SHA-256:', sha)

if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('--check', action='store_true')
    ap.add_argument('--bundle', action='store_true')
    args = ap.parse_args()
    if not args.check:
        for name, content in outputs().items():
            (ROOT/name).write_text(content)
    verify()
    if args.bundle:
        bundle()
