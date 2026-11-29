#!/usr/bin/env python3
"""Copy exact definition declarations into the independent Challenge, or --check.

The Challenge imports only Mathlib/core. The Solution imports the proof library.
Copied declarations keep their original namespace, parameters and bodies.
The finite list below fixes each declaration's source and namespace explicitly;
no proof theorem is copied. A declaration ends at its first blank line.
"""
from pathlib import Path
import re,sys
ROOT=Path(__file__).resolve().parent.parent
BEGIN='-- BEGIN SHARED DEFINITIONS\n'
END='-- END SHARED DEFINITIONS\n'
CHALLENGE=ROOT/'palomar/ExpectedSubtrees/Challenge.lean'
GROUPS=[
 ('Trees','ExpectedSubtrees','',['BTree']),
 ('Trees','ExpectedSubtrees.BTree','variable {α : Type}\n',['Mem','Unique','leafCount','Clade','Trip','Displays']),
 ('Trees','ExpectedSubtrees','',['Label','lab','trueTree','falseTree','block','pairTree','truth','Separated','assemble','canonical']),
 ('Restriction','ExpectedSubtrees.BTree','variable {α : Type}\n',['pruneJoin','prune','OptionMem','OptionClade','OptionTrip','Same','keeps','Restricts']),
 ('Probability','ExpectedSubtrees','variable {K Ω : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]\n',['Atoms','mass','Nonnegative','Probability','AlmostSure','mapAtoms']),
 ('Coloring','ExpectedSubtrees','variable {K Ω V : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]\n',['ThreeColorable','beta','GateMarginals','gateState','fourAtoms','witnessState']),
 ('Reduction','ExpectedSubtrees','variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]\n',['TargetTree','gateIndex','variableIndex','sepTree','anchorTree','Query','ValidTree','IsLift','ExpectedFeasible','witnessBits','witnessTree','witnessLaw']),
 ('Input','ExpectedSubtrees','variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]\n',['Record','sepRecords','singleRecords','gateRecords','vertexRecords','edgeRecords','inputList','ListFeasible']),
 ('Promises','ExpectedSubtrees','variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]\n',['allTrueTree']),
]
def declaration(module,name):
    src=(ROOT/f'ExpectedSubtrees/{module}.lean').read_text()
    matches=list(re.finditer(r'^(?:def|abbrev|inductive|structure) '+re.escape(name)+r'(?:\s|\{|\()',src,re.M))
    assert len(matches)==1,(module,name,len(matches))
    start=matches[0].start(); end=src.find('\n\n',start)
    assert end>=0,(module,name)
    return src[start:end]+'\n'
def definitions():
    out=BEGIN
    for module,ns,params,names in GROUPS:
        out+=f'\n-- Exact definitions from ExpectedSubtrees/{module}.lean\nnamespace {ns}\nsection\n'
        out+=params+'noncomputable section\nattribute [local instance] Classical.propDecidable\n\n'
        for name in names: out+=declaration(module,name)+'\n'
        out+='end\nend\nend '+ns+'\n'
    return out+'\n'+END
text=CHALLENGE.read_text(); i=text.index(BEGIN); j=text.index(END)+len(END)
shared=definitions()
if '--check' in sys.argv:
    assert text[i:j]==shared,'Challenge definitions differ; run scripts/sync_challenge_defs.py'
    print(f'PASS: {sum(len(g[3]) for g in GROUPS)} exact independent definitions')
else:
    CHALLENGE.write_text(text[:i]+shared+text[j:])
    print('Copied definitions into independent Challenge')
