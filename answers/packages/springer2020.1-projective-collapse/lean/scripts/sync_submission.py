#!/usr/bin/env python3
"""Generate standalone Challenge definitions and exactly matching Solution targets."""
import argparse,json,pathlib,re
ROOT=pathlib.Path(__file__).resolve().parents[1]
TARGET=ROOT/'palomar'/'ProjectiveCollapse'

def arguments(sig):
    result=[];i=sig.index(' ')+1
    while i<len(sig):
        c=sig[i]
        if c==':':break
        if c not in '({[':i+=1;continue
        closing={'(':')','{':'}','[':']'}[c];depth=1;j=i+1
        while depth:
            if sig[j]==c:depth+=1
            elif sig[j]==closing:depth-=1
            j+=1
        content=sig[i+1:j-1]
        if c=='(' and ':' in content:result.extend(content.split(':',1)[0].strip().split())
        i=j
        if i<len(sig) and sig[i:].lstrip().startswith(':'):break
    return result

def generate():
    decl=[]
    for fn in ['Main.lean','Bounds.lean','Carriers.lean']:
        txt=(ROOT/'ProjectiveCollapse'/fn).read_text()
        for match in re.finditer(r'^theorem (\w+)\b',txt,re.M):
            end=txt.index(':=',match.start())
            sig=txt[match.start():end].rstrip()
            decl.append((match.group(1),sig,fn))
    defs=(ROOT/'ProjectiveCollapse'/'Defs.lean').read_text()
    head='\nopen ProjectiveCollapse MeasureTheory Set\nopen scoped ENNReal\nnamespace ProjectiveCollapseChallenge\n\n'
    challenge=defs+'\n/- Independent targets: intentional proof holes only below. -/\n'+head
    solution='import ProjectiveCollapse.Carriers\nnoncomputable section\n'+head
    for name,sig,fn in decl:
        if name=="root_score_equal":
            challenge+='set_option maxHeartbeats 900000 in\n'
            solution+='set_option maxHeartbeats 900000 in\n'
        challenge+=sig+' := by\n  sorry\n\n'
        solution+=sig+' := by\n  exact ProjectiveCollapse.'+name+''.join(' '+a for a in arguments(sig))+'\n\n'
    challenge+='end ProjectiveCollapseChallenge\n';solution+='end ProjectiveCollapseChallenge\n'
    comp={'challenge_module':'ProjectiveCollapse.Challenge','solution_module':'ProjectiveCollapse.Solution','theorem_names':['ProjectiveCollapseChallenge.'+n for n,_,_ in decl],'definition_names':[],'permitted_axioms':['propext','Quot.sound','Classical.choice'],'enable_nanoda':True}
    inventory=[{'name':n,'source_module':f,'statement':s} for n,s,f in decl]
    return {'Challenge.lean':challenge,'Solution.lean':solution,'comparator.json':json.dumps(comp,indent=2)+'\n','targets.json':json.dumps(inventory,indent=2)+'\n'}

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--check',action='store_true');ns=ap.parse_args()
    outputs=generate()
    for name,text in outputs.items():
        path=TARGET/name
        if ns.check:
            if not path.exists() or path.read_text()!=text:raise SystemExit('stale '+str(path))
        else:path.write_text(text)
    print(f'{len(json.loads(outputs["targets.json"]))} synchronized targets; standalone definitions identical')
