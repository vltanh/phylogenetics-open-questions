#!/usr/bin/env python3
"""Copy exact JSON certificate data into Lean literals."""
from pathlib import Path
from fractions import Fraction
import argparse
import json

ROOT=Path(__file__).resolve().parents[2]

def rat(s):
    x=Fraction(s)
    return str(x.numerator) if x.denominator==1 else f'({x.numerator}/{x.denominator})'
def vec(xs):return '!['+', '.join(map(rat,xs))+']'

def generated():
    data=json.loads((ROOT/'checks/tube_certificate.json').read_text())
    assert len(data['records'])==117
    out='''import ThreeStateFitch.TubeDefs

/-! Exact rational data for the parameter interval [19/25,61/80].
Generated from checks/tube_certificate.json. No approximate number enters the theorem.
Frame 116 is invariant. The preceding frames certify entry from the exact leaf law. -/
namespace ThreeStateFitch.Tube

'''
    out+='def basis : Fin 4 → Fin 4 → ℚ := ![\n  '+',\n  '.join(vec(row) for row in data['basis'])+']\n\n'
    out+='def inverseBasis : Fin 4 → Fin 4 → ℚ := ![\n  '+',\n  '.join(vec(row) for row in data['inverse_basis'])+']\n\n'
    out+='set_option maxRecDepth 8192 in\nnoncomputable def frames : Fin 117 → Frame := ![\n'
    for i,f in enumerate(data['records']):
        out+='  ⟨'+vec(f['center'])+', '+vec(f['slope'])+', '+vec(f['radius'])+'⟩'+(',' if i<116 else '')+f' -- {i}\n'
    return out+']\n\nend ThreeStateFitch.Tube\n'

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--check',action='store_true');a=ap.parse_args()
    p=ROOT/'lean/ThreeStateFitch/TubeData.lean';body=generated()
    if a.check:
        assert p.read_text()==body,'Stale TubeData.lean'
    else:p.write_text(body)
    print('JSON and Lean frame data agree.')

if __name__=='__main__':main()
