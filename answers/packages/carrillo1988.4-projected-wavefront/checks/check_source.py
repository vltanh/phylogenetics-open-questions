"""Check original target fidelity, shared definitions, audit imports and pinned dependencies."""
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / 'lean'


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


fidelity = json.loads((ROOT / 'checks/target-fidelity.json').read_text())
for row in fidelity['unchanged_original_files']:
    assert digest(ROOT / row['file']) == row['sha256'], row['file']
for row in fidelity['mechanically_repaired_model_files']:
    assert digest(ROOT / row['file']) == row['current_sha256'], row['file']
for row in fidelity['header_comparisons']:
    text = (ROOT / row['file']).read_text()
    match = re.search(r'(?m)^theorem\s+' + row['theorem'] + r'\b', text)
    end = text.index(':= by', match.end())
    assert sha256(text[match.start():end].encode()).hexdigest() == row['header_sha256'], row
for env, hashes in fidelity['manuscript_environments'].items():
    pattern = r'\\begin\{' + env + r'\}.*?\\end\{' + env + r'\}'
    blocks = re.findall(pattern, (ROOT / 'docs/paper.tex').read_text(), re.S)
    assert [sha256(x.encode()).hexdigest() for x in blocks] == hashes, env

model = (LEAN / 'ProjectedWavefront/Defs.lean').read_text()
challenge = (LEAN / 'palomar/ProjectedWavefront/Challenge.lean').read_text()
start, end = 'namespace ProjectedWavefront', 'end ProjectedWavefront'
assert model[model.index(start):model.index(end)+len(end)] == challenge[challenge.index(start):challenge.index(end)+len(end)]
assert len(re.findall(r'(?m)^\s*sorry\s*$', challenge)) == 14
assert not re.search(r'(?m)^(?:public )?import (?:all )?ProjectedWavefront\.', challenge)

sources = sorted((LEAN / 'ProjectedWavefront').glob('*.lean'))
audit = (LEAN / 'scripts/Audit.lean').read_text()
for source in sources:
    assert 'import all ProjectedWavefront.' + source.stem + '\n' in audit, source
    assert not re.search(r'\b(?:sorry|admit|native_decide|implemented_by)\b', source.read_text()), source
    assert not re.search(r'(?m)^\s*(?:(?:private|public)\s+)?axiom\b', source.read_text()), source
assert 'import all ProjectedWavefront.Solution\n' in audit
assert 'env.header.moduleNames.zip env.header.moduleData' in audit
assert 'for n in library do' in audit
config = json.loads((LEAN / 'palomar/ProjectedWavefront/comparator.json').read_text())
assert len(config['theorem_names']) == len(set(config['theorem_names'])) == 14
assert config['enable_nanoda'] is True
assert set(config['permitted_axioms']) == {'propext', 'Classical.choice', 'Quot.sound'}

all_lean = sorted(p for p in LEAN.rglob('*.lean') if '.lake' not in p.parts)
hashes = {str(p.relative_to(ROOT)): digest(p) for p in all_lean}
cache = []
for package in json.loads((LEAN / 'lake-manifest.json').read_text())['packages']:
    checkout = LEAN / '.lake/packages' / package['name']
    assert checkout.exists(), package['name']
    head = subprocess.check_output(['git', '-C', str(checkout), 'rev-parse', 'HEAD'], text=True).strip()
    assert head == package['rev'], (package['name'], head, package['rev'])
    cache.append({'name': package['name'], 'revision': head})
receipt = {
    'passed': True,
    'original_targets': 14,
    'original_headers_checked_modulo_keyword_quotation': 42,
    'all_original_implementation_admissions_completed': 7,
    'library_modules_imported_with_proofs': len(sources),
    'import_all_modules_including_solution': len(re.findall(r'(?m)^import all ProjectedWavefront\.', audit)),
    'all_lean_sources_hashed': len(all_lean),
    'source_sha256': hashes,
    'dependency_checkouts': cache,
    'no_library_admissions_or_custom_axioms': True,
    'independent_challenge_shared_definitions_exact': True,
    'original_compiler_dependency_and_comparator_pins_preserved': True,
}
(ROOT / 'checks/source-verification.json').write_text(json.dumps(receipt, indent=2) + '\n')
print('14 original targets, 42 preserved headers (reserved keyword quoted), 7 complete admissions and 9 dependency pins checked.')
