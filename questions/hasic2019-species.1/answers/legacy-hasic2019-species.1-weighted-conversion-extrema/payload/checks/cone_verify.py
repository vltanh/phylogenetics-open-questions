#!/usr/bin/env python3
"""Independent concrete audit of the general weighted normalization.

Rewrites literal typed history tuples, with simultaneous replacements at
occurrence paths. Pairing counters are the exact same-cell matching quotient.
Every individual edit is checked for valid event capacities, unchanged
unordered observed topology, strict mass descent and Pareto domination.
This script does not assume the normal-form or optimum theorem.
"""
from collections import Counter
from fractions import Fraction
from itertools import product
from pathlib import Path
import json
import random


def labels(s):
    return {s} if isinstance(s, int) else labels(s[0]) | labels(s[1])


def size(s):
    return len(labels(s))


def canonical(p, q):
    if p is None:
        return q
    if q is None:
        return p
    return tuple(sorted((p,q), key=repr))


def inspect(s, h):
    records = {}
    def visit(s, h, path):
        kind = h[0]
        if kind == 'L':
            assert len(h) == 1
            p, taxa, ds, ls, normal = None, set(), Counter(), Counter({s:1}), True
        elif kind == 'G':
            assert isinstance(s,int) and h == ('G',s)
            p, taxa, ds, ls, normal = s, {s}, Counter(), Counter(), True
        else:
            assert kind in ('D','S') and len(h) == 3
            assert kind == 'D' or not isinstance(s,int)
            a = visit(s if kind == 'D' else s[0], h[1], path+(0,))
            b = visit(s if kind == 'D' else s[1], h[2], path+(1,))
            p, taxa = canonical(a['project'],b['project']), a['taxa'] | b['taxa']
            ds, ls = a['dups']+b['dups'], a['losses']+b['losses']
            normal = a['normal'] and b['normal']
            if kind == 'D':
                ds[s] += 1
                normal &= a['project'] is not None and b['project'] is not None
                normal &= a['spans'] or b['spans']
        spans = bool(taxa) if isinstance(s,int) else bool(taxa & labels(s[0])) and bool(taxa & labels(s[1]))
        out = dict(species=s, history=h, project=p, taxa=taxa, dups=ds, losses=ls,
                   normal=normal, spans=spans, path=path)
        records[path] = out
        return out
    root = visit(s,h,())
    root['mass'] = sum(size(t)*n for t,n in root['dups'].items())
    return root, records


def replace_all(h, edits, path=()):
    if path in edits:
        return edits[path]
    if h[0] in ('L','G'):
        return h
    return (h[0],replace_all(h[1],edits,path+(0,)),replace_all(h[2],edits,path+(1,)))


def check_pairing(info, c):
    assert all(0 <= k <= min(info['dups'][s],info['losses'][s]) for s,k in c.items())


def coordinates(info, c):
    return (sum(info['dups'].values()), sum(info['losses'].values())-sum(c.values()), sum(c.values()))


def prune(c, losses):
    return Counter({s:max(0,n-losses[s]) for s,n in c.items() if n>losses[s]})


def normalize(s, history, pairing, counts):
    h,c = history,Counter(pairing)
    initial, _ = inspect(s,h)
    check_pairing(initial,c)
    step_budget = initial['mass']
    for _ in range(step_budget+1):
        old, rs = inspect(s,h)
        if old['normal']:
            return h,c
        candidates = [r for p,r in rs.items() if r['history'][0] == 'D' and not r['normal']
                      and rs[p+(0,)]['normal'] and rs[p+(1,)]['normal']]
        assert candidates
        r = candidates[0]
        p,t = r['path'],r['species']
        a,b = rs[p+(0,)],rs[p+(1,)]
        converted = c[t]>0
        edits = {}
        if a['project'] is None or b['project'] is None:
            e,k = (a,b) if a['project'] is None else (b,a)
            assert not e['dups']
            if converted:
                if e['history'][0] == 'L':
                    edits[p] = k['history']; case='hidden_paired_self'
                elif k['history'][0] == 'L':
                    edits[p] = e['history']; case='hidden_paired_other_self'
                else:
                    losses=[q for q,v in rs.items() if v['history'][0]=='L' and v['species']==t]
                    assert losses
                    loss=losses[0]
                    assert loss[:len(p)] != p
                    edits[p]=k['history'];edits[loss]=e['history'];case='hidden_paired_external'
                c[t]-=1
            else:
                edits[p]=k['history'];c=prune(c,e['losses']);case='hidden_unpaired'
        else:
            assert a['history'][0] == b['history'][0] == 'S'
            side_a = 0 if rs[p+(0,0)]['project'] is not None else 1
            side_b = 0 if rs[p+(1,0)]['project'] is not None else 1
            x=rs[p+(0,side_a)];e=rs[p+(0,1-side_a)]
            y=rs[p+(1,side_b)];f=rs[p+(1,1-side_b)]
            assert e['project'] is None and f['project'] is None
            assert not e['dups'] and not f['dups']
            if side_a == side_b:
                q=('D',x['history'],y['history'])
                edits[p]=('S',q,e['history']) if side_a==0 else ('S',e['history'],q)
                if converted:
                    replacement=('S',('L',),f['history']) if side_a==0 else ('S',f['history'],('L',))
                    c[t]-=1;c[t[side_a]]+=1
                else:
                    c=prune(c,f['losses'])
                case='lower_'+str(side_a)+'_'+('paired' if converted else 'unpaired')
            else:
                edits[p]=('S',x['history'],y['history']) if side_a==0 else ('S',y['history'],x['history'])
                if converted:
                    replacement=('S',f['history'],e['history']) if side_a==0 else ('S',e['history'],f['history'])
                    c[t]-=1
                else:
                    c=prune(c,e['losses']+f['losses'])
                case='surplus_'+str(side_a)+'_'+('paired' if converted else 'unpaired')
            if converted:
                losses=[q for q,v in rs.items() if v['history'][0]=='L' and v['species']==t]
                assert losses
                loss=losses[0]
                assert loss[:len(p)] != p
                edits[loss]=replacement
        new_h = replace_all(h,edits)
        new,_ = inspect(s,new_h)
        check_pairing(new,c)
        assert old['project']==new['project'],(case,old['project'],new['project'])
        assert new['mass']<old['mass'],case
        # Compare with the pairing before this edit, retained separately below.
        old_coords = counts['_old_coords'] if '_old_coords' in counts else coordinates(initial,pairing)
        new_coords = coordinates(new,c)
        assert all(a<=b for a,b in zip(new_coords,old_coords)),(case,old_coords,new_coords)
        counts[case]+=1
        counts['steps']+=1
        counts['_old_coords']=new_coords
        h=new_h
    raise AssertionError('strict positive integer mass did not terminate')


def random_history(s, budget, rng):
    if budget and rng.random()<0.54:
        i=rng.randrange(budget)
        return ('D',random_history(s,i,rng),random_history(s,budget-1-i,rng))
    if rng.random()<0.35:
        return ('L',)
    if isinstance(s,int):
        return ('G',s)
    i=rng.randrange(budget+1)
    return ('S',random_history(s[0],i,rng),random_history(s[1],budget-i,rng))


def main():
    rng=random.Random(201901331)
    totals=Counter(); instances=0
    # Hand-built histories force each orientation, donor relocation and the
    # otherwise rare paired-loss cases. Their outer loss supplies a donor match.
    samples=[]
    s=(0,1)
    for side in (0,1):
        live=('S',('G',0),('L',)) if side==0 else ('S',('L',),('G',1))
        other=('S',('L',),('G',1)) if side==0 else ('S',('G',0),('L',))
        for b in (live,other):
            q=('D',live,b)
            samples.extend([(s,q,Counter()),(s,('D',q,('L',)),Counter({s:1}))])
    e=('S',('L',),('L',))
    samples.extend([(s,('D',e,('L',)),Counter({s:1})),
                    (s,('D',('D',e,('S',('G',0),('G',1))),('L',)),Counter({s:1}))])
    for _ in range(4000):
        s=rng.choice((0,(0,1),((0,1),2),(0,(1,2)),((0,1),(2,3))))
        h=random_history(s,rng.randrange(7),rng)
        info,_=inspect(s,h)
        c=Counter({t:rng.randrange(min(n,info['losses'][t])+1) for t,n in info['dups'].items()})
        samples.append((s,h,c))
    weights=list(product((Fraction(0),Fraction(1),Fraction(3)),(Fraction(0),Fraction(1),Fraction(7)),
                         (Fraction(0),Fraction(1,2),Fraction(5))))
    comparisons=0
    for s,h,c in samples:
        old,_=inspect(s,h)
        before=coordinates(old,c)
        local=Counter();out,oc=normalize(s,h,c,local)
        local.pop('_old_coords',None);totals.update(local)
        after,_=inspect(s,out);assert after['normal']
        final=coordinates(after,oc)
        for d,l,extra in weights:
            assert d*final[0]+l*final[1]+extra*final[2] <= d*before[0]+l*before[1]+extra*before[2]
            comparisons+=1
        instances+=1
    required={f'lower_{x}_{p}' for x in (0,1) for p in ('paired','unpaired')}
    required|={f'surplus_{x}_{p}' for x in (0,1) for p in ('paired','unpaired')}
    required|={'hidden_paired_self','hidden_paired_other_self','hidden_paired_external','hidden_unpaired'}
    assert required<=set(totals),required-set(totals)
    result={'status':'passed','history_pairings':instances,'weighted_comparisons':comparisons,
            'rewrites':dict(sorted(totals.items())),
            'scope':'Literal rewrites checked independently; no Lean compilation.'}
    text=json.dumps(result,indent=2)+'\n'
    print(text,end='')
    (Path(__file__).resolve().parent/'cone-results.json').write_text(text)

if __name__=='__main__':main()
