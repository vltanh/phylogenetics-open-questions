"""Paired simulation estimates and finite-chain diagnostics from audited counts."""
import argparse
import csv
from math import sqrt, fsum, isclose
from statistics import fmean, stdev
from pathlib import Path

from replay import ALL, REFITS, NAMES, HERE
from simulate import REPLICATES, REGIMES


def report(path):
    with path.open() as f:
        tab = list(csv.DictReader(f, delimiter='\t'))
    assert [(int(row['rep']),row['regime']) for row in tab] == [
        (i,m) for i in range(REPLICATES) for m in ALL]
    values = {regime:[] for regime in ALL}
    for row in tab:
        n,r,k = [int(row[x]) for x in ('truth_len','truth_pairs','identical')]
        assert n > 0 and 0 <= k <= r and r > 0
        data = {'identity':k/r, 'draw':float(row['draw_error'])}
        assert 0 <= data['draw'] <= 1
        for method in NAMES:
            length,p,h,score = [int(row[method+'_'+f]) for f in ('len','pairs','hits','score')]
            assert 0 <= h <= min(r,p) and score >= 0 and length > 0
            recall,prec = h/r,h/p if p else 0.
            data.update({method:1-(recall+prec)/2, method+'_R':recall, method+'_P':prec,
                         method+'_L':length/n})
        values[row['regime']].append(data)
    for i in range(REPLICATES):
        block = tab[i*len(ALL):(i+1)*len(ALL)]
        assert len(set((x['truth_len'],x['truth_pairs']) for x in block))==1
        for m,orig in REFITS.items():
            assert values[m][i]['identity']==values[orig][i]['identity']

    def vector(m,key):
        return [r[key] for r in values[m]]

    def contrast(m,base,key='pool'):
        d = [a-b for a,b in zip(vector(m,key),vector(base,key), strict=True)]
        mu = fmean(d)
        n = len(d)
        se = stdev(d)/sqrt(n)
        assert isclose(se**2,(n*fsum(x*x for x in d)-fsum(d)**2)/(n*n*(n-1)),abs_tol=1e-14)
        return mu,se

    def fmt(*numbers):
        return ' '.join(f'{v:.6f}' for v in numbers)

    print('Fit or generating regime, identity, recall, precision, expansion, error, pair-weighted error, draw error')
    for m in ALL:
        print(m,fmt(*(fmean(vector(m,k)) for k in (
            'identity','pool_R','pool_P','pool_L','pool','pair','draw'))))

    print('Contrast, mean error difference, SE, normal limits, changes in R, P, expansion, pair error, draw error, chain0, chain1, early, late')
    for m,base in ([(k,'neutral') for k in REGIMES[1:]] +
                   [('block','plus'),('switch','strong'),('slow','strong')] +
                   [(v,k) for k,v in REFITS.items()]):
        delta,se = contrast(m,base)
        print(m,base,fmt(delta,se,delta-1.96*se,delta+1.96*se, *(
            contrast(m,base,key)[0] for key in ('pool_R','pool_P','pool_L','pair','draw','chain0','chain1','early','late'))))

    print('Mean absolute differences between chains and halves')
    for m in ALL:
        print(m,fmt(*(fmean(abs(v[k]-v[l]) for v in values[m])
                     for k,l in [('chain0','chain1'),('early','late')])))


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('table',type=Path,nargs='?',default=HERE/'scores.tsv')
    report(parser.parse_args().table)
