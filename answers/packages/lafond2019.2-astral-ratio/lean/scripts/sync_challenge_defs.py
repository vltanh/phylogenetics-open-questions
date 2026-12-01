#!/usr/bin/env python3
"""Copy the exact independent definition closure into the Palomar Challenge.

The Challenge imports only Mathlib. Its copied declarations are definitions,
Decidable instances, and ten elementary cardinality and indexing lemmas required
by dependent definitions. It contains no chart, geometry, score, optimization,
or approximation proof. The Solution imports the proof library, never Challenge.
Run from any directory, with --check to verify without writing.
"""
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parent.parent
BEGIN = '-- BEGIN SHARED DEFINITIONS\n'
END = '-- END SHARED DEFINITIONS\n'
# (source, namespace, local context, declarations in dependency order)
GROUPS = [
 ('Hierarchy','AstralHierarchy','', ['Tree']),
 ('Hierarchy','AstralHierarchy','variable {α : Type*} [DecidableEq α]',
  ['leaves','clusters','Valid','Separates','Displays']),
 ('Comb','AstralHierarchy','variable {α : Type*} [DecidableEq α]', ['prepend']),
 ('Restrict','AstralHierarchy','variable {α : Type*} [DecidableEq α]',
  ['optClusters','join','OptDisplays','prependOpt']),
 ('SmallCharts','AstralRatio','open AstralHierarchy',
  ['separatesDecidable','optDisplaysDecidable','fourLabels','aLabels','cLabels','dLabels',
   'listTree','smallCentral','smallMoved','rawState','delta']),
 ('Counts','AstralRatio','',
  ['Pick','CountVector','countTotal','Distribution','SupportFiber','Support']),
 ('Profile','AstralRatio','variable {k H M : ℕ}',
  ['pSet','bSet','cSet','dSet','pSet_card','bSet_card','cSet_card','dSet_card',
   'aCount','outgroupPresent','sortFinset','selectedList','selected_length','position',
   'truth','ballot','siteProfileCost','profileCost']),
 ('Charts','AstralRatio','open AstralHierarchy\nvariable {α : Type*} [DecidableEq α]',
  ['optComb','fourSet','four_neZero','stateOn']),
 ('SupportCharts','AstralRatio','open AstralHierarchy\nvariable {k H m : ℕ}',
  ['Taxon','pTag','bTag','cTag','dTag','fullA','fullC','fullD','tailD','rootTaxon',
   'selectedA','selectedC','selectedD','quartetList','selectedA_length',
   'selectedC_length','selectedD_length','quartetList_length','quartetEmbedding']),
 ('Construction','AstralRatio','open AstralHierarchy\nvariable {α : Type*} [DecidableEq α]',
  ['relocated','central']),
 ('InstanceTrees','AstralRatio','open AstralHierarchy\nvariable {k H m : ℕ}',
  ['treeOrLeaf','Ainstance','Cinstance','AminusInstance','centralInstance','inputInstance']),
 ('Score','AstralRatio','variable {Q : Type*} [Fintype Q] [DecidableEq Q]', ['hamming']),
 ('Arithmetic','AstralRatio','', ['instanceOpt','instanceGap','ratio','sharpFactor']),
 ('Main','AstralRatio','open AstralHierarchy\nvariable {k H m : ℕ}',
  ['actualTable','IsPhylogenetic','UnionEligible','actualCost','treeDistance']),
]

DECL = re.compile(r'^(?:@\[[^\n]*\]\s*)?(?:noncomputable\s+)?'
                  r'(?:def|abbrev|inductive|structure|theorem|lemma|instance)\s+(\S+)')
COMMAND = re.compile(r'^(?:namespace|end|variable|open|section|public import|module)\b')

def declaration(module: str, name: str) -> str:
    lines = (ROOT/'AstralRatio'/f'{module}.lean').read_text().splitlines()
    found = [i for i,l in enumerate(lines) if (m:=DECL.match(l)) and m.group(1)==name]
    if len(found)!=1:
        raise ValueError(f'{module}.{name}: expected one declaration, got {len(found)}')
    start=found[0]; end=start+1
    while end<len(lines) and lines[end].strip() and not DECL.match(lines[end]) and not COMMAND.match(lines[end]):
        end+=1
    return '\n'.join(lines[start:end])+'\n'

def shared() -> str:
    parts=[BEGIN]
    for module, ns, context, names in GROUPS:
        parts.append(f'-- Exact declarations from AstralRatio/{module}.lean\nnamespace {ns}\n')
        if context: parts.append(context+'\n')
        for name in names: parts.append('\n'+declaration(module,name))
        parts.append(f'\nend {ns}\n\n')
    parts.append(END)
    return ''.join(parts)

def main():
    check='--check' in sys.argv[1:]
    if any(a!='--check' for a in sys.argv[1:]):
        raise SystemExit('usage: sync_challenge_defs.py [--check]')
    path=ROOT/'palomar/AstralRatio/Challenge.lean'
    text=path.read_text()
    if text.count(BEGIN)!=1 or text.count(END)!=1:
        raise SystemExit('Challenge must contain exactly one shared-definition block')
    i=text.index(BEGIN);j=text.index(END)+len(END)
    block=shared()
    if check:
        if text[i:j]!=block:
            raise SystemExit('FAIL: independent Challenge definitions differ from their library sources')
        print(f'PASS: independent Challenge definition closure matches {sum(len(g[3]) for g in GROUPS)} declarations')
    else:
        path.write_text(text[:i]+block+text[j:])
        print('Updated independent Challenge definition closure')

if __name__=='__main__': main()
