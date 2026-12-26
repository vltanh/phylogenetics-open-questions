#!/usr/bin/env python3
"""Generate/check independent Palomar files from the exact library source."""
from pathlib import Path
import argparse,json,re
ROOT=Path(__file__).resolve().parents[1]
NS='PendantInfluence'
CNS=NS+'Challenge'

def artifacts():
    defs=(ROOT/NS/'Defs.lean').read_text()
    main=(ROOT/NS/'Main.lean').read_text()
    defs_body=defs.split('namespace '+NS+'\n',1)[1].rsplit('end '+NS,1)[0]
    proof_body=main.split('namespace '+NS+'\n',1)[1].rsplit('end '+NS,1)[0]
    target_blocks=re.findall(r'^-- TARGET (\w+)\n(.*?)^-- END TARGET\s*$',main,re.M|re.S)
    # The non-greedy block matcher treats each end marker independently.
    statements=[]
    for name,block in target_blocks:
        start=re.search(r'\btheorem\s+'+re.escape(name)+r'\b',block)
        assert start, name
        signature=block[start.start():].split(':= by',1)[0].rstrip()
        assert ':=' not in signature, name
        statements.append((name,signature))
    names=[n for n,_ in statements]
    assert len(names)==len(set(names)) and names
    base='import Mathlib\n\nnamespace '+CNS+'\n'+defs_body
    challenge=base+'\n'.join(sig+' := by\n  sorry\n' for _,sig in statements)+'\nend '+CNS+'\n'
    solution=base+proof_body+'\nend '+CNS+'\n'
    config={'challenge_module':NS+'.Challenge','solution_module':NS+'.Solution',
            'theorem_names':[CNS+'.'+n for n in names], 'definition_names':[],
            'permitted_axioms':['propext','Quot.sound','Classical.choice'],'enable_nanoda':True}
    audit='import '+NS+'.Main\n\n'+'\n'.join('#print axioms '+NS+'.'+n for n in names)+'\n'
    return {
        ROOT/'palomar'/NS/'Challenge.lean':challenge,
        ROOT/'palomar'/NS/'Solution.lean':solution,
        ROOT/'palomar'/NS/'comparator.json':json.dumps(config,indent=2)+'\n',
        ROOT/'scripts'/'Audit.lean':audit,
    },names

def main():
    parser=argparse.ArgumentParser();parser.add_argument('--check',action='store_true');args=parser.parse_args()
    outputs,names=artifacts()
    for path,content in outputs.items():
        if args.check:
            assert path.read_text()==content, f'Out of sync: {path}'
        else:
            path.parent.mkdir(parents=True,exist_ok=True);path.write_text(content)
    defs=(ROOT/NS/'Defs.lean').read_text()
    proofs=(ROOT/NS/'Main.lean').read_text()
    # Strip comments before checking prohibited proof placeholders.
    def strip_comments(text):
        text=re.sub(r'/\-.*?\-/', '', text, flags=re.S)
        return re.sub(r'--[^\n]*','',text)
    for label,text in [('Defs',defs),('Main',proofs),('Solution',outputs[ROOT/'palomar'/NS/'Solution.lean'])]:
        code=strip_comments(text)
        assert not re.search(r'\b(sorry|admit|axiom|native_decide)\b',code),label
    assert len(re.findall(r'\bsorry\b',strip_comments(outputs[ROOT/'palomar'/NS/'Challenge.lean'])))==len(names)
    print(f'PASS: {len(names)} exact targets, independent definitions, proof-source placeholder scan; Lean uncompiled.')
if __name__=='__main__':main()
