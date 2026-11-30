#!/usr/bin/env python3
"""Copy/check the exact canonical pure definitions in the standalone Challenge."""
from pathlib import Path
import argparse
R=Path(__file__).resolve().parents[1]
PAIRS=[('VisibleObstruction/Defs.lean','SHARED DEFINITIONS'),
       ('VisibleObstruction/OrchardDefs.lean','SHARED ORCHARD DEFINITIONS')]
C=R/'palomar/VisibleObstruction/Challenge.lean'

def block(s,tag):
    begin='-- BEGIN '+tag;end='-- END '+tag
    assert s.count(begin)==s.count(end)==1,(tag,'markers')
    a=s.index(begin);b=s.index(end)+len(end)
    return a,b,s[a:b]

def main():
    p=argparse.ArgumentParser();p.add_argument('--check',action='store_true');a=p.parse_args()
    c=C.read_text()
    for path,tag in PAIRS:
        _,_,src=block((R/path).read_text(),tag);i,j,current=block(c,tag)
        if a.check:assert current==src,(path,'definition copy mismatch')
        else:c=c[:i]+src+c[j:]
    if not a.check:C.write_text(c)
    print('PASS: both canonical definition blocks match')
if __name__=='__main__':main()
