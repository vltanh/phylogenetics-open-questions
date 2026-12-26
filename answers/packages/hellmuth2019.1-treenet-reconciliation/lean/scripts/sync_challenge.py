"""Reproduce the independently audited declaration surface from its source module."""
import argparse
from pathlib import Path
import re

root = Path(__file__).resolve().parents[1]
package = root / 'palomar/TreeNet'
def render():
    definitions=(root/'TreeNet/Defs.lean').read_text()
    body=definitions.split('@[expose] public section\n',1)[1]
    header="""module
public import Mathlib

/-! # Counting TreeNet-reconciliation maps on a fixed species network

The host is a finite directed acyclic multigraph with a topological ranking.
The gene tree has fixed speciation and duplication events of arity at least
two and a prescribed host vertex at each leaf. Maps assign network locations
to the distinguishable gene-tree occurrences. The source's separation rule
uses two different child vertices, allows paths to reconverge, and tests an
arc target by its head. Literal requires event/leaf/separation conditions
and strict or weak precedence on every ancestor pair. The recurrence table
subtracts disjoint failure classes and counts each valid map once. -/

@[expose] public section
"""
    wrappers=(package/'Solution.lean').read_text().split('namespace TreeNetChallenge\n',1)[1]
    wrappers=re.sub(r' := by\n(?:  [^\n]*\n)+',' := by\n  sorry\n',wrappers)
    return header+body+'namespace TreeNetChallenge\n'+wrappers

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    a=parser.parse_args()
    f=package/'Challenge.lean'
    if a.write:
        f.write_text(render())
    elif f.read_text()!=render():
        raise SystemExit('Challenge definitions or theorem signatures differ from the library')
    else:
        print('Challenge definitions and theorem signatures match the proof library.')
