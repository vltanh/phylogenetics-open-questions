"""Check marker rank, full embedded images, planted deletion hulls and linear-extension order."""
from itertools import combinations,product
from signature import specimen,decode
from markers import maps,prune,mark,invisible,deletion_forest,hull,codes,switchings,linear_extensions


def box(prefix):
    root=prefix+'R'
    rows={'R':('t',),'t':('p','q'),'p':('a','x'),'q':('b','x'),
          'a':('a1','aa'),'aa':('a2','c'),'b':('b1','bb'),'bb':('b2','d'),
          'x':('c','d')}
    arcs=frozenset((prefix+u,prefix+v) for u,vs in rows.items() for v in vs)
    return root,arcs,{prefix+v for v in ('a1','a2','b1','b2','c','d')}


def rank(root,arcs):
    return len(arcs)+1-len(maps(root,arcs)[0])


def check(root,arcs,taxa,images):
    grown,markers,new,positions=mark(root,arcs,taxa,images)
    assert rank(root,grown)==rank(root,arcs)
    assert len(markers)<=2*rank(root,arcs)
    assert frozenset().union(*new)==grown and not invisible(root,grown,new)
    blocks,local,description,expected=specimen(root,grown,taxa|markers,new)
    assert decode(blocks,local,description)==expected
    old_f=deletion_forest(root,arcs,taxa)
    new_f=deletion_forest(root,grown,taxa|markers)
    assert old_f=={b-markers for b in new_f if b-markers}
    fully=all(v in maps(root,color)[0] for v in positions for color in images)
    extensions=[]
    for old,img in zip(images,new):
        assert codes(root,old,taxa)==codes(root,prune(root,img,taxa),taxa)
        hulls=set().union(*(hull(old,b) for b in old_f))
        assert not hulls.intersection(positions)
        if fully:
            parents,_=maps(root,img)
            attach={v:next(iter(parents[z])) for v,(_,_,z) in positions.items()}
            pred={v:{w for w in attach if v!=w and attach[w] in hull(img,{root,attach[v]})} for v in attach}
            extensions.append(set(linear_extensions(set(attach),pred,max(1,len(attach)))))
    if fully:
        assert set.intersection(*extensions)
    return len(markers),fully


if __name__=='__main__':
    root,arcs,taxa=box('')
    available=sorted(set(switchings(root,arcs,taxa)),key=lambda code:sorted(code))
    tested=0
    cases=set()
    for images in combinations(available,4):
        if frozenset().union(*images)!=arcs:
            continue
        cases.add(check(root,arcs,taxa,images))
        tested+=1
    assert (1,False) in cases and (1,True) in cases and (0,True) in cases
    print(tested,'four-image colourings of one box; absent colours and fully visited invisible split checked')
    # Substitute another box at the first box's c, retaining the c indegree at its new top.
    other,arcs2,taxa2=box('y')
    merged=frozenset((u,'yt' if v=='c' else v) for u,v in arcs)|{e for e in arcs2 if e[0]!=other}
    leaves=(taxa-{'c'})|taxa2
    rsets=list(switchings(root,merged,leaves))
    picked=[]
    for a,b in product((False,True),repeat=2):
        candidate=next(im for im in rsets if
            (('p','x') in im)==a and (('x','yt') in im)==b and (('x','d') in im)!=b and
            (('yp','yx') in im)==a and (('yx','yc') in im)==b and (('yx','yd') in im)!=b)
        picked.append(candidate)
    assert check(root,merged,leaves,picked)==(2,True)
    assert len({codes(root,im,leaves) for im in picked})==4
    print('Four distinct binary trees in a two-box witness with two fully visited invisible splits; rank, hulls, common marker order and decoded four-colour signature checked')
