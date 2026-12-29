"""Rectangular sums of an integer-valued table of rooted triplet weights."""
from functools import lru_cache
from itertools import combinations


class Weights:
    def __init__(self, taxa, observations):
        self.names = tuple(sorted(set(taxa)))
        n = len(self.names)
        if not n:
            raise ValueError("expected a nonempty taxon set")
        index = {x:i for i,x in enumerate(self.names)}
        self.cells = {}
        for a,b,c,value in observations:
            if not isinstance(value,int) or len({a,b,c}) != 3 or not {a,b,c} <= index.keys():
                raise ValueError("expected three distinct input taxa and an integer weight")
            x,y = sorted((index[a],index[b]))
            key = (x,y,index[c])
            self.cells[key] = self.cells.get(key,0) + value
        width = (n+2)//3
        blocks = {}
        for (x,y,z),value in self.cells.items():
            if not value:
                continue
            locations = tuple(divmod(i,width) for i in (x,y,z))
            key = tuple(group for group,offset in locations)
            if key not in blocks:
                sizes = tuple(min(width,n-g*width) for g in key)
                strides = (0,sizes[0],sizes[0]+sizes[1])
                blocks[key] = (sizes,strides,[0]*(1 << sum(sizes)))
            sizes,strides,table = blocks[key]
            atom = sum(1 << (offset+stride) for (_,offset),stride in zip(locations,strides))
            table[atom] += value
        tables = []
        for groups,(sizes,strides,table) in blocks.items():
            for j in range(sum(sizes)):
                bit = 1 << j
                for start in range(0,len(table),2*bit):
                    for m in range(start,start+bit):
                        table[m+bit] += table[m]
            projection = tuple((width*g,(1<<size)-1,stride)
                               for g,size,stride in zip(groups,sizes,strides))
            tables.append((projection,table))

        @lru_cache(maxsize=1 << n)
        def rectangle(a,b,c):
            if not a or not b or not c:
                return 0
            total = 0
            for ((sa,ma,ia),(sb,mb,ib),(sc,mc,ic)),table in tables:
                key = (((a>>sa)&ma)<<ia) | (((b>>sb)&mb)<<ib) | (((c>>sc)&mc)<<ic)
                total += table[key]
            return total
        self.rectangle = rectangle

        # For each triple of leaves some nonempty set of the three resolutions is displayed.
        # Sum the independent best scores by subset zeta to obtain an admissible upper bound.
        self.upper = [0]*(1 << n)
        for triple in combinations(range(n),3):
            v = [self.cells.get((*sorted(set(triple)-{c}),c),0) for c in triple]
            self.upper[sum(1<<i for i in triple)] = sum(x for x in v if x>0) or max(v)
        for j in range(n):
            b = 1 << j
            for m in range(1 << n):
                if m & b:
                    self.upper[m] += self.upper[m^b]

    def pair(self,a,b,out):
        """Unordered cherry with one end in each of two disjoint sets."""
        return self.rectangle(a,b,out) + self.rectangle(b,a,out)
