"""Rank and level certificates for complete, singly resolved rooted triplet tables."""
from itertools import combinations
from random import Random

class Triplets:
    def __init__(self,n,observations):
        if n<1:
            raise ValueError("at least one taxon is required")
        self.n=n
        self.cells={}
        self.support={(a,b):0 for a,b in combinations(range(n),2)}
        self.outgroup_graph=[[0]*n for _ in range(n)]
        for a,b,c in observations:
            cell=tuple(sorted((a,b,c)))
            if len(set(cell))!=3 or cell[0]<0 or cell[-1]>=n:
                raise ValueError("illegal triplet")
            if cell in self.cells:
                if self.cells[cell]!=c:
                    raise ValueError("conflicting resolutions in one cell")
                continue
            self.cells[cell]=c
            self.support[min(a,b),max(a,b)] |= 1<<c
            self.outgroup_graph[c][a] |= 1<<b
            self.outgroup_graph[c][b] |= 1<<a
        if len(self.cells)!=n*(n-1)*(n-2)//6:
            raise ValueError("incomplete triplet table")

    def prime(self):
        # A set closed under these implications is an SN-set. Every nonsingleton
        # contains a pair, so checking its least closure suffices.
        X=(1<<self.n)-1
        connected=True
        for z,G in enumerate(self.outgroup_graph):
            available=X^(1<<z)
            reached=available & -available
            todo=reached
            while todo:
                bit=todo & -todo
                added=G[bit.bit_length()-1] & ~reached
                reached |= added
                todo=(todo ^ bit)|added
            if reached!=available:
                connected=False
                break
        if connected:
            return True
        for a,b in self.support:
            hull=(1<<a)|(1<<b)
            pending=[a,b]
            done=0
            while pending and hull!=X:
                c=pending.pop()
                todo=done
                while todo:
                    bit=todo & -todo
                    todo ^= bit
                    i=bit.bit_length()-1
                    new=(self.outgroup_graph[c][i]|self.outgroup_graph[i][c]) & ~hull
                    hull |= new
                    while new:
                        z=new & -new
                        pending.append(z.bit_length()-1)
                        new ^= z
                done |= 1<<c
            if hull!=X:
                return False
        return True

    def intersection_bound(self,t=2):
        if t<1 or t>len(self.support):
            raise ValueError("invalid intersection order")
        W=list(self.support.values())
        def descend(i,left,mask):
            if left==1:
                return max((mask&w).bit_count() for w in W[i:])
            return max(descend(j+1,left-1,mask&W[j]) for j in range(i,len(W)-left+1))
        M=descend(0,t,(1<<self.n)-1)
        return max(0,self.n-1-2*t-M), M

    def deletion_bound(self):
        n=self.n
        full=(1<<n)-1
        # On a subset S a taxon may be discarded for free if it belongs to a
        # cherry supported by every other member of S. Otherwise charge one.
        dp=[0]*(full+1)
        for mask in range(1,full+1):
            if mask.bit_count()<3:
                continue
            free=0
            for (a,b),w in self.support.items():
                both=(1<<a)|(1<<b)
                if mask & both==both and mask & ~(both|w)==0:
                    free |= both
            todo=mask
            best=n
            while todo:
                bit=todo & -todo
                todo ^= bit
                best=min(best,dp[mask ^ bit]+int(not (free & bit)))
            dp[mask]=best
        return dp[-1]

    def reflecting_tree(self):
        if self.n<=2:
            return 0 if self.n==1 else (0,1)
        tree=(0,1)
        def descend(u,x):
            if isinstance(u,int):
                return u,x
            left,right=u
            def representative(v):
                while isinstance(v,tuple):
                    v=v[0]
                return v
            a,b=representative(left),representative(right)
            z=self.cells[tuple(sorted((a,b,x)))]
            if z==x:
                return u,x
            if z==b:
                return descend(left,x),right
            return left,descend(right,x)
        for x in range(2,self.n):
            tree=descend(tree,x)
        depth={}
        def scan(u,level):
            if isinstance(u,int):
                return [u]
            a,b=scan(u[0],level+1),scan(u[1],level+1)
            for i in a:
                for j in b:
                    depth[min(i,j),max(i,j)]=level
            return a+b
        scan(tree,0)
        for (a,b,c),z in self.cells.items():
            pairs=[(depth[b,c],a),(depth[a,c],b),(depth[a,b],c)]
            if max(pairs)[1]!=z:
                return None
        return tree

def random_table(n,seed):
    rng=Random(seed)
    def observations():
        for t in combinations(range(n),3):
            c=rng.choice(t)
            a,b=[i for i in t if i!=c]
            yield a,b,c
    return Triplets(n,observations())
