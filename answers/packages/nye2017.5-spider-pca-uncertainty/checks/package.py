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
MODULES = ['Defs', 'Geometry', 'Envelope', 'Scores', 'Witness', 'Locus', 'Confidence']
TARGETS = [
 'cross_projection', 'score_decomposition', 'within_lower_bound', 'capped_loss',
 'loss_equality_iff', 'canonical_cap_iff', 'top_pair_iff', 'top_pair_exists',
 'global_fit', 'crossing_optimal_iff', 'no_single_ray_optimum',
 'robust_pair_iff', 'gap_stability', 'resampling_envelope',
 'endpoint_band_misses', 'zero_endpoint_coverage', 'calibrated_maximum_bound',
 'witness_minimum', 'witness_equality',
 'locus_residual_comparison', 'locus_hausdorff_bound', 'locus_loss_stability',
 'weighted_objective_lipschitz', 'barycenter_net_certificate', 'approximate_locus_matching',
 'trimming_preserves_loss', 'projection_three_radius_bound', 'compact_reduction_attains',
 'net_uniform_deviation', 'argmin_risk_confidence', 'confidence_cells_cover',
 'confidence_cells_excess', 'confidence_cells_margin', 'subgaussian_absolute_tail',
 'bounded_average_tail', 'centered_average_common_mean', 'finite_grid_tail',
 'confidence_cells_coverage_probability', 'bounded_loss_confidence_coverage']


def module_body(name):
    s = (ROOT / 'lean/SpiderPCA' / f'{name}.lean').read_text()
    s = re.sub(r'^import .*\n', '', s, flags=re.M)
    s = s.replace('noncomputable section\n', '', 1)
    s = s.replace('namespace SpiderPCA\n', '', 1)
    s = s.rsplit('end SpiderPCA', 1)[0].strip()
    return s


def outputs():
    prefix = 'import Mathlib\n\nnoncomputable section\nnamespace SpiderPCAChallenge\n'
    solution = prefix + '\n\n'.join(f'section {m}\n{module_body(m)}\nend {m}' for m in MODULES)
    solution += '\n\nend SpiderPCAChallenge\n'
    headers = {}
    for m in MODULES:
        text = module_body(m)
        for match in re.finditer(r'^theorem (\w+)\b([\s\S]*?) := by\n', text, re.M):
            if match.group(1) in TARGETS:
                headers[match.group(1)] = match.group(0).removesuffix('by\n')
    assert set(headers) == set(TARGETS), set(TARGETS) - set(headers)
    challenge = prefix + '\nsection Definitions\n' + module_body('Defs') + '\nend Definitions\n'
    for target in TARGETS:
        owner, = [m for m in MODULES if re.search(r'^theorem ' + re.escape(target) + r'\b', module_body(m), re.M)]
        section = 'section\n'
        if owner in ('Geometry', 'Envelope', 'Scores'):
            section += 'variable {α : Type*} [eqAlpha : DecidableEq α]\n'
        section += 'open scoped NNReal\nopen MeasureTheory ProbabilityTheory\n\n'
        challenge += section + headers[target] + 'by\n  sorry\n\nend\n\n'
    challenge += '\n\nend SpiderPCAChallenge\n'
    config = {'challenge_module': 'SpiderPCA.Challenge', 'solution_module': 'SpiderPCA.Solution',
              'theorem_names': ['SpiderPCAChallenge.'+n for n in TARGETS],
              'definition_names': [], 'permitted_axioms': ['propext', 'Quot.sound', 'Classical.choice'],
              'enable_nanoda': True}
    audit = 'import SpiderPCA\nimport SpiderPCA.Solution\n\n'
    audit += '\n'.join('#print axioms SpiderPCA.'+n for n in TARGETS) + '\n'
    return {'lean/palomar/SpiderPCA/Challenge.lean': challenge,
            'lean/palomar/SpiderPCA/Solution.lean': solution,
            'lean/palomar/SpiderPCA/comparator.json': json.dumps(config, indent=2)+'\n',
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
    metadata = yaml.safe_load((ROOT/'lean/palomar/SpiderPCA/formalization.yaml').read_text())
    jsonschema.validate(metadata, schema)
    manifest = json.loads((ROOT/'lean/lake-manifest.json').read_text())
    assert manifest['name'] == 'SpiderPCA'
    assert manifest['packages'][0]['rev'] == '31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
    print(f'Static sources, definitions, {len(TARGETS)} signatures, metadata, and pins match.')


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
