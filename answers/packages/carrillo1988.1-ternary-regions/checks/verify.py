from itertools import combinations, product

from regions import admissible, encode, ternary_regions


def check_formula(n,formula):
    width,tables=ternary_regions(n,formula)
    zero,one=(0,)*width,(1,)*width
    assert all(len(rows)<=3 for rows in tables)
    valid={m for m in product((0,1),repeat=width) if admissible(m,tables)}
    assignments={a for a in product((0,1),repeat=n) if all(
        any(a[v]==sign for v,sign in C) for C in formula)}
    assert valid=={zero,one}|{encode(a) for a in assignments}
    for m in valid-{zero,one}:
        assert 2*sum(m)*(width-sum(m))==2*(n+1)**2
    for a,b in combinations(valid-{zero,one},2):
        assert any(x>y for x,y in zip(a,b)) and any(x<y for x,y in zip(a,b))


def main():
    literals=list(product(range(2),(False,True)))
    checked=0
    for C in product(literals,repeat=3):
        for D in [(),(((0,True),(1,False),(1,True)),),(((0,False),)*3,)]:
            check_formula(2,(C,)+D)
            checked+=1
    check_formula(0,())
    subsets=0
    for n in range(2,9):
        edges=list(combinations(range(n),2))
        values={p:(17*p[0]+3*p[1])%7-4 for p in edges}
        for d in range(2,n+1):
            groups=list(combinations(range(n),d))
            costs=[sum(values[e] for e in combinations(t,2)) for t in groups]
            from math import comb
            assert sum(costs)==comb(n-2,d-2)*sum(values.values())
            subsets+=1
    print(f'{checked+1} formulas and {subsets} projection dimensions checked.')


if __name__=='__main__':
    main()
