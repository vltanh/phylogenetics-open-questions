"""Emit the integer coefficient tables used by polya.cpp, in named generator order."""
from replay import data

for g in data():
    repeat=[(i,j,v) for i,row in enumerate(g['two']) for j,v in enumerate(row) if v]
    triples=[q for q in g['three'] if q[-1]]
    degree={'L1':14,'L2b':25,'L2c':25,'L2d':20}.get(g['name'])
    if degree is None:continue
    print(g['name'],g['edge_sides'],g['sink_sides'],degree,len(triples),len(repeat))
    for row in triples+repeat:
        print(*row)
