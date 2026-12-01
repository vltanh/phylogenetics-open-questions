"""Recover multiplicities directly from path counts of expanded DAGs."""
from collections import Counter
from itertools import product
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'algorithm'))
from mu import path_vectors,lift

reduced=[([], [0]), ([(0,1),(0,2)], [1,2]),
         ([(0,1),(0,2),(1,3),(1,5),(2,4),(2,5)], [3,4,5])]
cases=0
for edges,labels in reduced:
    supp=list(path_vectors(edges,labels).values())
    assert len(supp)==len(set(supp))
    for sizes in product((1,2,3),repeat=len(supp)):
        target=dict(zip(supp,sizes))
        new_edges,new_labels=lift(edges,labels,target)
        assert Counter(path_vectors(new_edges,new_labels).values())==target
        cases+=1
print(f'{cases} expanded multisets verified by independent path counting, including a reticulate sink.')
