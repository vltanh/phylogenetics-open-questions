#!/usr/bin/env python3
"""Mirror exact definition declarations by source module, or --check.

The Challenge imports only Mathlib/core. The Solution imports the proof library.
Copied declarations keep their original namespace, parameters and bodies.
The finite list below fixes each declaration's source and namespace explicitly;
no proof theorem is copied. A declaration ends at its first blank line.
"""
from pathlib import Path
import re,sys
ROOT=Path(__file__).resolve().parent.parent
TARGET=ROOT/'palomar/ExpectedSubtrees/ChallengeDefs'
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
    modules = {}
    for module, ns, params, names in GROUPS:
        if module not in modules:
            source = (ROOT / f'ExpectedSubtrees/{module}.lean').read_text()
            imports = re.findall(r'^import (.+)$', source, re.M)
            imports = [name.replace('ExpectedSubtrees.', 'ExpectedSubtrees.ChallengeDefs.', 1)
                       if name.startswith('ExpectedSubtrees.') else name for name in imports]
            modules[module] = '\n'.join(f'import {name}' for name in imports)
            modules[module] += '\n\nset_option autoImplicit false\n'
        modules[module] += f'\nnamespace {ns}\nsection\n'
        modules[module] += params + 'noncomputable section\nattribute [local instance] Classical.propDecidable\n\n'
        for name in names:
            modules[module] += declaration(module, name) + '\n'
        modules[module] += f'end\nend\nend {ns}\n'
    return modules


def main():
    check = '--check' in sys.argv
    if not check:
        TARGET.mkdir(exist_ok=True)
    for module, content in definitions().items():
        path = TARGET / f'{module}.lean'
        if check:
            if not path.is_file() or path.read_text() != content:
                raise SystemExit(f'Challenge definition module differs: {module}')
        else:
            path.write_text(content)
    print(f'PASS: {sum(len(group[3]) for group in GROUPS)} exact independent definitions')


if __name__ == '__main__':
    main()
