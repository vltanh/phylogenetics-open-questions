"""Run the deterministic comb family and the two-tree members of local PACE archives."""
import csv
import hashlib
from pathlib import Path
import sys
import tarfile
from time import perf_counter

sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from solver import Tree, read_instance, solve_edge
from certificate import verify


def comb(m):
    w,x,u = 1,2,3
    first,second = ((w,x),u),(w,u)
    for j in range(m):
        a,b,c = (4+3*j,5+3*j,6+3*j)
        for leaf in (a,b,c):
            first = (first,leaf)
        for leaf in (b,c,a):
            second = (second,leaf)
    return Tree(first),Tree((second,x))


def measure(writer,name,trees,local,expected=None):
    start = perf_counter()
    result = solve_edge(*trees,local=local)
    elapsed = perf_counter()-start
    verify(trees,result,local)
    witness = result['witness']
    if expected is not None:
        assert result['unrestricted_optimal'] and witness['cuts'] == expected
    writer.writerow([name,len(trees[0].leaf),local,result['tested'],result['capacity_exclusions'],result['lower_bound'],
                     witness['cuts'] if witness else '',int(result['unrestricted_optimal']),f'{elapsed:.4f}'])
    sys.stdout.flush()


if __name__ == '__main__':
    writer = csv.writer(sys.stdout,lineterminator='\n')
    writer.writerow(['instance','taxa','local_budget','trials','capacity_exclusions','lower','upper','certified','seconds'])
    for m in (4,16,64,256,1024,2048):
        measure(writer,'comb-'+str(m),comb(m),1,m+1)
    for arg in sys.argv[1:]:
        arch = Path(arg)
        print(arch.name,hashlib.sha256(arch.read_bytes()).hexdigest(),file=sys.stderr)
        with tarfile.open(arch) as tar:
            for item in sorted(tar.getmembers(),key=lambda member:member.name):
                if not item.isfile() or not item.name.endswith('.nw'):
                    continue
                lines = tar.extractfile(item).read().decode().splitlines()
                if not any(line.startswith('#p 2 ') for line in lines):
                    continue
                measure(writer,item.name,read_instance(lines),2)
