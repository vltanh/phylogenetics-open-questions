"""Static checks only: no Lean kernel claims."""
from pathlib import Path
import re,json,hashlib,zipfile,sys
import yaml
ROOT=Path(__file__).resolve().parents[1]
L=ROOT/'lean'
SRC=(L/'GambetteSaturation/Defs.lean').read_text()
PROOF=(L/'GambetteSaturation/Finite.lean').read_text()
CHALL=(L/'palomar/GambetteSaturation/Challenge.lean').read_text()
SOL=(L/'palomar/GambetteSaturation/Solution.lean').read_text()
META=yaml.safe_load((L/'palomar/GambetteSaturation/formalization.yaml').read_text())
CONF=json.loads((L/'palomar/GambetteSaturation/comparator.json').read_text())
NAMES=['four_leaf_unique','attachment_unique','defining_subset_target',
       'every_competitor_misses','omissions_disjoint']
assert META['version']=='v0.4' and META['project']['license']=='Apache-2.0'
assert len(CONF['theorem_names'])==5
assert CONF['challenge_module']=='GambetteSaturation.Challenge'
assert CONF['solution_module']=='GambetteSaturation.Solution'
assert (L/'lean-toolchain').read_text().strip()=='leanprover/lean4:v4.37.0-rc1'
assert len(json.loads((L/'lake-manifest.json').read_text())['packages'])==9
for name in NAMES:
    i=PROOF.index('theorem '+name)
    sig=PROOF[i:PROOF.index(' := by',i)]
    assert sig in CHALL and sig in SOL,name
    assert 'GambetteSaturationSubmission.'+name in CONF['theorem_names']
    assert 'exact GambetteCertificates.'+name in SOL
assert SRC.partition('import Mathlib')[2] in CHALL
for file in [SRC,PROOF,SOL]:
    stripped=re.sub(r'/\-.*?\-/','',file,flags=re.S)
    stripped=re.sub(r'--.*','',stripped)
    assert not re.search(r'\b(sorry|admit|axiom|unsafe)\b',stripped)
assert CHALL.count('sorry')==5
assert (ROOT/'docs/paper.pdf').exists()
assert (ROOT/'research/five_competitors.json').exists()
with zipfile.ZipFile(ROOT/'palomar-submission.zip') as z:
    assert z.testzip() is None
    names=set(z.namelist())
    assert {'MANIFEST.sha256','docs/paper.tex','docs/paper.pdf',
           'lean/palomar/GambetteSaturation/Challenge.lean',
           'lean/palomar/GambetteSaturation/Solution.lean'} <= names
print('PASS: source matching, no proof admissions, metadata and archive integrity.')
print('Important: Lean not compiled; no axiom execution, Comparator, NanoDa or Palomar submission.')
