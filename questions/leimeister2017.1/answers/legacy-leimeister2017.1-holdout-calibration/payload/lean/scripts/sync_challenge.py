#!/usr/bin/env python3
"""Generate/check independent challenge definitions and exact theorem interfaces.

This is a source check, not Lean elaboration, kernel verification or Comparator.
"""
from pathlib import Path
import argparse
import json
import re

ROOT=Path(__file__).resolve().parents[1]
NAMESPACE='HoldoutCalibration'
TARGET=ROOT/'palomar'/NAMESPACE


def definitions():
    text=(ROOT/NAMESPACE/'Defs.lean').read_text()
    return text.split('namespace '+NAMESPACE+'\n',1)[1].rsplit('end '+NAMESPACE,1)[0].strip()


def declarations():
    text=(ROOT/NAMESPACE/'Main.lean').read_text()
    ans=[]
    for match in re.finditer(r'^theorem\s+(\w+)\b',text,re.M):
        end=text.index(':= by',match.end())
        header=text[match.start():end].rstrip()
        rest=header[len('theorem '+match.group(1)):]
        names=[]
        pos=0
        while pos<len(rest):
            if rest[pos].isspace():
                pos+=1;continue
            opening=rest[pos]
            if opening==':':
                break
            if opening not in '({[':
                raise ValueError('unrecognized binder '+rest[pos:])
            closing={'(':')','{':'}','[':']'}[opening]
            depth=1;endpos=pos+1
            while depth:
                if rest[endpos]==opening:depth+=1
                if rest[endpos]==closing:depth-=1
                endpos+=1
            block=rest[pos+1:endpos-1]
            if opening!='[':
                left=block.split(':',1)[0].strip()
                names.extend(left.split())
            pos=endpos
        ans.append((match.group(1),header,names))
    return ans


def expected():
    defs=definitions()
    ds=declarations()
    challenge='import Mathlib\n\nnamespace HoldoutCalibrationChallenge\n\n'+defs+'\n\n'
    solution='import HoldoutCalibration.Main\n\nnamespace HoldoutCalibrationChallenge\n\n'+defs+'\n\n'
    for name,header,names in ds:
        challenge+=header+' := by\n  sorry\n\n'
        args=' '.join('('+n+' := '+n+')' for n in names)
        solution+=header+' := by\n  exact HoldoutCalibration.'+name+(' '+args if args else '')+'\n\n'
    challenge+='end HoldoutCalibrationChallenge\n'
    solution+='end HoldoutCalibrationChallenge\n'
    comparator={"challenge_module":"HoldoutCalibration.Challenge",
                "solution_module":"HoldoutCalibration.Solution",
                "theorem_names":["HoldoutCalibrationChallenge."+name for name,_,_ in ds],
                "definition_names":[],"permitted_axioms":["propext","Quot.sound","Classical.choice"],
                "enable_nanoda":True}
    audit='import HoldoutCalibration.Solution\n\n'+''.join('#print axioms HoldoutCalibrationChallenge.'+n+'\n' for n,_,_ in ds)
    return {TARGET/'Challenge.lean':challenge,TARGET/'Solution.lean':solution,
            TARGET/'comparator.json':json.dumps(comparator,indent=2)+'\n',ROOT/'scripts'/'Audit.lean':audit}


def main():
    parser=argparse.ArgumentParser();parser.add_argument('--check',action='store_true');args=parser.parse_args()
    for path,content in expected().items():
        if args.check:
            assert path.exists() and path.read_text()==content, 'out of sync: '+str(path)
        else:
            path.parent.mkdir(parents=True,exist_ok=True);path.write_text(content)
    print(json.dumps({'copied_definitions':'exact','synchronized_targets':len(declarations()),'mode':'check' if args.check else 'write'}))


if __name__=='__main__':main()
