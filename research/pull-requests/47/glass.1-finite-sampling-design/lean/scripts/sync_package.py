"""Synchronize the independent Challenge and matching Solution.  No Lean process.

Run without arguments after editing sources; --check only validates source sync.
This is a text/metadata audit, not compilation or kernel verification.
"""
from pathlib import Path
import hashlib
import json
import re
import sys

LEAN = Path(__file__).resolve().parents[1]
DEST = LEAN / 'palomar' / 'GlassSampling'
TARGETS = json.loads(Path(__file__).with_name('targets.json').read_text())


def header(t):
    text = (LEAN/'GlassSampling'/f"{t['module']}.lean").read_text()
    match = re.search(r'^theorem '+re.escape(t['name'])+r'\b',text,re.M)
    if not match:
        raise ValueError(f"missing target {t['name']}")
    end = text.index(' := by',match.start())
    return text[match.start():end]


def generate():
    defs = (LEAN/'GlassSampling'/'Defs.lean').read_text()
    headers = [header(t) for t in TARGETS]
    challenge = defs + '\n/-! Independent targets; only these intentional challenge holes remain. -/\n'
    challenge += 'namespace GlassSamplingChallenge\nopen GlassSampling Polynomial MeasureTheory\n\n'
    solution = 'import GlassSampling.Main\n\nnamespace GlassSamplingChallenge\n'
    solution += 'open GlassSampling Polynomial MeasureTheory\n\n'
    for t,h in zip(TARGETS,headers):
        challenge += h+' := by\n  sorry\n\n'
        solution += h+' := by\n  exact GlassSampling.'+t['name']
        if t['args']:
            solution += ' '+t['args']
        solution += '\n\n'
    challenge += 'end GlassSamplingChallenge\n'
    solution += 'end GlassSamplingChallenge\n'
    comparator = {
        'challenge_module':'GlassSampling.Challenge',
        'solution_module':'GlassSampling.Solution',
        'theorem_names':['GlassSamplingChallenge.'+t['name'] for t in TARGETS],
        'definition_names':[],
        'permitted_axioms':['propext','Classical.choice','Quot.sound'],
        'enable_nanoda':True}
    audit_lean = 'import GlassSampling.Main\n\n-- Prepared audit commands; NOT executed.\n'
    audit_lean += '\n'.join('#print axioms GlassSampling.'+t['name'] for t in TARGETS)+'\n'
    audit = {
        'review_status':'source-reviewed-uncompiled',
        'lean_compilation':'not run', 'comparator_execution':'not run',
        'axiom_dependencies':'not measured; Audit.lean is supplied for later execution',
        'canonical_definitions_sha256':hashlib.sha256(defs.encode()).hexdigest(),
        'target_count':len(TARGETS),
        'intentional_challenge_holes':len(TARGETS),
        'library_proof_placeholders':0,
        'target_headers':{t['name']:hashlib.sha256(h.encode()).hexdigest()
                          for t,h in zip(TARGETS,headers)}}
    return {DEST/'Challenge.lean':challenge, DEST/'Solution.lean':solution,
            DEST/'comparator.json':json.dumps(comparator,indent=2)+'\n',
            LEAN/'scripts'/'Audit.lean':audit_lean,
            LEAN/'scripts'/'source-audit.json':json.dumps(audit,indent=2)+'\n'}


def main():
    check = '--check' in sys.argv
    generated = generate()
    for path,text in generated.items():
        if check:
            assert path.exists() and path.read_text()==text, f'stale generated source: {path}'
        else:
            path.parent.mkdir(parents=True,exist_ok=True)
            path.write_text(text)
    forbidden = re.compile(r'^\s*(sorry|admit|axiom)\b|\bby\s+(sorry|admit)\b',re.M)
    for path in list((LEAN/'GlassSampling').glob('*.lean'))+[DEST/'Solution.lean']:
        assert not forbidden.search(path.read_text()), f'proof placeholder/axiom: {path}'
    challenge = (DEST/'Challenge.lean').read_text()
    assert re.findall(r'^import (.+)$',challenge,re.M)==['Mathlib']
    assert len(re.findall(r'^\s+sorry$',challenge,re.M))==len(TARGETS)
    print(f'Source synchronization OK: {len(TARGETS)} exact targets; no library placeholders; Lean not compiled.')


if __name__=='__main__':
    main()
