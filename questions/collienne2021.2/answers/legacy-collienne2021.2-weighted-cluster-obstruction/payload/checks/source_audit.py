#!/usr/bin/env python3
"""Static package checks only. No Lean compilation or kernel certification."""
from pathlib import Path
import argparse, json, re, subprocess, sys

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / 'lean'
PAL = LEAN / 'palomar/WeightedCluster'


def header(text, name):
    m = re.search(r'^theorem ' + re.escape(name) + r'\b.*? :=', text, re.M | re.S)
    assert m, name
    return m.group()


def main():
    p = argparse.ArgumentParser()
    p.add_argument('--schema', type=Path)
    a = p.parse_args()
    subprocess.run([sys.executable, str(LEAN/'scripts/sync_challenge_defs.py'), '--check'], check=True)
    targets = json.loads((LEAN/'scripts/targets.json').read_text())
    challenge = (PAL/'Challenge.lean').read_text()
    solution = (PAL/'Solution.lean').read_text()
    assert re.findall(r'^import (.+)$', challenge, re.M) == ['Mathlib']
    assert re.findall(r'^import (.+)$', solution, re.M) == ['WeightedCluster.Main']
    assert 'WeightedCluster.Challenge' not in solution
    for t in targets:
        library = (LEAN/f"WeightedCluster/{t['module']}.lean").read_text()
        assert header(library, t['name']) == header(challenge, t['name']) == header(solution, t['name']), t['name']
        assert f"exact WeightedCluster.{t['name']} {t['args']}" in solution
    config = json.loads((PAL/'comparator.json').read_text())
    assert config['theorem_names'] == ['WeightedClusterChallenge.'+t['name'] for t in targets]
    proof_files = []
    for path in LEAN.rglob('*.lean'):
        if path.name == 'Challenge.lean':
            continue
        text = path.read_text()
        # Strip comments before scanning admissions and trust-bypassing constructs.
        text = re.sub(r'/\*.*?\*/', '', text, flags=re.S)
        text = re.sub(r'/-.*?-/', '', text, flags=re.S)
        text = re.sub(r'--[^\n]*', '', text)
        text = re.sub(r'"(?:\\.|[^"\\])*"', '""', text)
        assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b', text), path
        assert 'set_option debug' not in text
        proof_files.append(str(path.relative_to(ROOT)))
    assert len(re.findall(r'^  sorry$', challenge, re.M)) == len(targets)
    manifest = json.loads((LEAN/'lake-manifest.json').read_text())
    mathlib = next(x for x in manifest['packages'] if x['name'] == 'mathlib')
    assert mathlib['rev'] == '31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
    assert (LEAN/'lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.37.0-rc1'
    import yaml
    metadata = yaml.safe_load((PAL/'formalization.yaml').read_text())
    assert metadata['status']['result_classification'] == 'Partial'
    assert 'uncompiled' in metadata['status']['proof_status']
    if a.schema:
        import jsonschema
        jsonschema.validate(metadata, json.loads(a.schema.read_text()))
    print(json.dumps({'status':'PASS','targets':len(targets),'definition_copy':'byte-identical',
      'proof_files_scanned':len(proof_files),'schema_validated':bool(a.schema),
      'proof_status':'source-reviewed uncompiled draft; no kernel or runtime axiom audit'},indent=2))


if __name__ == '__main__':
    main()
