#!/usr/bin/env python3
"""Regenerate/check the independent Palomar challenge definitions."""
from pathlib import Path
import argparse
ROOT=Path(__file__).resolve().parents[1]
START='-- BEGIN EXACT DEFINITIONS\n'
END='-- END EXACT DEFINITIONS\n'

def block(name,start,end):
    s=(ROOT/'CladeIdeal'/name).read_text()
    return s[s.index(start):s.index(end)].rstrip()+'\n\n'

def definitions():
    ans=block('Model.lean','set_option maxRecDepth','theorem cladeParam_factor')
    ans+=block('Normal.lean','/-- Five quadratics','theorem graph_generator_vanishes')
    ans+=block('Main.lean','/-- The affine equations','theorem clade_coordinate_param')
    ans+=block('Admissible.lean','/-- Polynomial invariants','theorem admissible_invariant_iff')
    ans+=block('Obstruction.lean','def badPoint','private theorem rectangle_one')
    ans+=block('Obstruction.lean','def quadraticInvariants','theorem quadratic_invariants_vanish_at_bad_point')
    ans+=block('Obstruction.lean','def cladeQuadraticInvariants','theorem clade_quadratics_vanish')
    return ans

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--check',action='store_true');args=ap.parse_args()
    p=ROOT/'palomar/CladeIdeal/Challenge.lean';s=p.read_text();a=s.index(START)+len(START);b=s.index(END)
    generated=s[:a]+definitions()+s[b:]
    if args.check:
        if generated!=s:raise SystemExit('Challenge definitions differ from source')
        print('Challenge definitions exactly match source')
    else:p.write_text(generated)
if __name__=='__main__':main()
