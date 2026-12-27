#!/usr/bin/env python3
"""Check actual endpoint covariances by exhaustive chronological-mask marginalization."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import importlib.util

source=Path(__file__).with_name("verify.py")
spec=importlib.util.spec_from_file_location("literal_checks",source)
literal=importlib.util.module_from_spec(spec);spec.loader.exec_module(literal)

alpha={"A":F(1),"B":F(2),"C":F(3)}
total=sum(alpha.values())
clade={"A","C"}
mass=sum(alpha[t] for t in clade)
mean=mass/total
checked=0
for r,s in product((F(0),F(1,3),F(1)),repeat=2):
    law={z:literal.brute(z,[r,s],alpha,total,clade,mass)[0]
         for z in product(alpha,repeat=3)}
    assert sum(law.values())==1
    for index in range(3):
        assert sum(p for z,p in law.items() if z[index] in clade)==mean
    joint=sum(p for z,p in law.items() if z[0] in clade and z[2] in clade)
    covariance=joint-mean**2
    assert covariance==mean*(1-mean)*(1+total*r*s)/(total+1)
    checked+=1
print(f"PASS: {checked} exact spatial covariance and stationarity scenarios")
