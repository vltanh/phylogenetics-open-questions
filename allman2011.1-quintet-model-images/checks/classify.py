#!/usr/bin/env python3
"""Certify a canonical/all-labelled quintet model image using rational arithmetic."""
import argparse,json
from pathlib import Path
from fractions import Fraction
from model import classify,candidate_models,PAIR_NAMES

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('input',type=Path,help='JSON array of fifteen probabilities or object with probabilities field')
    p.add_argument('--shape',choices=('balanced','caterpillar','pseudo','all'),default='all')
    p.add_argument('--domain',choices=('closed','finite','positive'),default='closed')
    p.add_argument('--bits',type=int,default=96)
    a=p.parse_args()
    raw=json.loads(a.input.read_text(),parse_float=str)
    u=tuple(Fraction(x) for x in (raw['probabilities'] if isinstance(raw,dict) else raw))
    if a.bits<1:p.error('--bits must be positive')
    result=classify(a.shape,u,a.domain,a.bits) if a.shape!='all' else dict(
      domain=a.domain,candidates=candidate_models(u,a.domain,a.bits),topology_order=PAIR_NAMES)
    print(json.dumps(result,indent=2))
if __name__=='__main__':main()
