"""Exact uniform-error ultrametric fitting on a specified circle of labeled objects."""
from fractions import Fraction


class RangeMax:
    """Static 1D range maxima; block shape tables and a sparse table on block maxima."""
    def __init__(self, values):
        self.x = values
        self.b = b = max(1,(len(values).bit_length()-1)//4)
        shapes = [None]*(1 << (2*b+1))
        self.tabs = []
        peaks = []
        for start in range(0,len(values),b):
            block = values[start:start+b]
            code = 1
            stack = []
            for i,x in enumerate(block):
                while stack and block[stack[-1]] < x:
                    stack.pop()
                    code <<= 1
                stack.append(i)
                code = 2*code+1
            code <<= len(stack)
            if shapes[code] is None:
                rows = []
                for i in range(len(block)):
                    best = i
                    row = []
                    for j in range(i,len(block)):
                        if block[j] > block[best]:
                            best = j
                        row.append(best)
                    rows.append(row)
                shapes[code] = rows
            self.tabs.append(shapes[code])
            peaks.append(max(block))
        self.st = [peaks]
        step = 1
        while 2*step <= len(peaks):
            prev = self.st[-1]
            self.st.append([max(prev[i],prev[i+step]) for i in range(len(prev)-step)])
            step *= 2

    def local(self,k,i,j):
        return self.x[k*self.b+self.tabs[k][i][j-i]]

    def get(self,i,j):
        l,a = divmod(i,self.b)
        r,b = divmod(j,self.b)
        if l==r:
            return self.local(l,a,b)
        ans = max(self.local(l,a,self.b-1),self.local(r,0,b))
        if l+1 < r:
            lg = (r-l-1).bit_length()-1
            ans = max(ans,self.st[lg][l+1],self.st[lg][r-(1 << lg)])
        return ans


class AdjacentMax:
    """Maximum between adjacent [a,g],[g+1,b] in O(1) after O(n²) work."""
    def __init__(self,D):
        n = len(D)
        pad = 1 << (2*n-1).bit_length()
        A = [[D[i%n][j%n] for j in range(pad)] for i in range(pad)]
        self.nodes = [[]]  # one array per dyadic level, indexed by block number
        length = 2
        while length <= pad:
            half = length//2
            level = []
            for l in range(0,pad,length):
                t,r = l+half-1,l+length-1
                # Fixed-right and fixed-left outer endpoints.
                end = [[0]*(i+1) for i in range(length-1)]
                begin = [[0]*(length-i-1) for i in range(length-1)]
                run = [0]*length
                for g in range(r-1,l-1,-1):
                    acc = 0
                    for x in range(g,l-1,-1):
                        run[x-l] = max(run[x-l],A[x][g+1])
                        acc = max(acc,run[x-l])
                        end[g-l][x-l] = acc
                run = [0]*length
                for g in range(l,r):
                    acc = 0
                    for y in range(g+1,r+1):
                        run[y-l] = max(run[y-l],A[g][y])
                        acc = max(acc,run[y-l])
                        begin[g-l][y-g-1] = acc
                # For each right endpoint, allow an arbitrary subinterval on the left.
                # Reverse the roles for each left endpoint.
                cross_right = []
                run = [0]*half
                for y in range(t+1,r+1):
                    run = [max(m,A[l+i][y]) for i,m in enumerate(run)]
                    cross_right.append(RangeMax(run))
                cross_left = [None]*half
                run = [0]*half
                for x in range(t,l-1,-1):
                    run = [max(m,A[x][t+1+i]) for i,m in enumerate(run)]
                    cross_left[x-l] = RangeMax(run)
                level.append((end,begin,cross_right,cross_left))
            self.nodes.append(level)
            length *= 2

    def get(self,a,g,b):
        length = 1 << (a^b).bit_length()
        l = a//length*length
        half = length//2
        t = l+half-1
        h = length.bit_length()-1
        _,_,right,left = self.nodes[h][l//length]
        if g <= t:
            val = right[b-t-1].get(a-l,g-l)
            return val if g==t else max(val,self.nodes[h-1][l//half][0][g-l][a-l])
        val = left[a-l].get(g-t,b-t-1)
        return max(val,self.nodes[h-1][(t+1)//half][1][g-t-1][b-g-1])


def cut_minima(D):
    """H[s,k] for gaps just after s and k, with s < k."""
    n = len(D)
    H = [[0]*n for _ in range(n)]
    prefix = [0]*n
    for s in range(n-1):
        acc = None
        for k in range(s+1,n):
            # Update one column boundary in the row-prefix table below.
            if s==0:
                H[s][k] = D[k][0]
            else:
                H[s][k] = min(prefix[k],D[k][s])
        for k in range(s+1,n):
            prefix[k] = H[s][k]
            acc = prefix[k] if acc is None else min(acc,prefix[k])
            H[s][k] = acc
    suffix = [None]*n
    for k in range(n-1,0,-1):
        acc = None
        for s in range(k-1,-1,-1):
            x = s+1
            if k<n-1:
                suffix[x] = D[x][k+1] if suffix[x] is None else min(suffix[x],D[x][k+1])
                acc = suffix[x] if acc is None else min(acc,suffix[x])
                H[s][k] = min(H[s][k],acc)
            H[k][s] = H[s][k]
    return H


def cartesian(gaps):
    """Max Cartesian tree, leftmost maximum on ties."""
    n = len(gaps)
    left,right = [-1]*n,[-1]*n
    stack = []
    for i,x in enumerate(gaps):
        last = -1
        while stack and gaps[stack[-1]] < x:
            last = stack.pop()
        if stack:
            right[stack[-1]] = i
        left[i] = last
        stack.append(i)
    return stack[0],left,right


def validate(D):
    n = len(D)
    if n<2 or any(len(row)!=n for row in D):
        raise ValueError("a square array on at least two objects is required")
    if any(D[i][i] != 0 for i in range(n)) or any(
            D[i][j] < 0 or D[i][j] != D[j][i] for i in range(n) for j in range(i)):
        raise ValueError("a symmetric nonnegative dissimilarity with diagonal zero is required")


def yushmanov(D,first,last):
    """Makarenkov--Leclerc Algorithm 1, lexicographic resolution of score ties."""
    validate(D)
    n = len(D)
    if first==last or first not in range(n) or last not in range(n):
        raise ValueError("choose distinct endpoints")
    remaining = set(range(n))-{first,last}
    reverse = [last]
    while remaining:
        v = min(remaining,key=lambda x:(D[reverse[-1]][x]-D[first][x],x))
        reverse.append(v)
        remaining.remove(v)
    return [first]+reverse[::-1]


def prepare_circle(D,circle):
    validate(D)
    n = len(D)
    order = list(range(n)) if circle is None else list(circle)
    if sorted(order) != list(range(n)):
        raise ValueError("circle must permute 0,...,n-1")
    return order, [[D[i][j] for j in order] for i in order]


def seam_deficits(lower,upper):
    n=len(lower)
    H,rect = cut_minima(upper),AdjacentMax(lower)
    deficits = []
    for s in range(n):
        start = s+1
        w = [H[s][(start+i)%n] for i in range(n-1)]
        root,left,right = cartesian(w)
        stack = [(root,0,n-1)]
        deficit = 0
        while stack:
            g,a,b = stack.pop()
            deficit = max(deficit,rect.get(start+a,start+g,start+b)-w[g])
            if left[g]>=0:
                stack.append((left[g],a,g))
            if right[g]>=0:
                stack.append((right[g],g+1,b))
        deficits.append(deficit)
    return H,deficits


def materialize(H,order,s,err):
    n=len(H)
    U = [[0]*n for _ in range(n)]
    for i in range(n-1):
        high = 0
        u = order[(s+1+i)%n]
        for j in range(i+1,n):
            high = max(high,H[s][(s+j)%n])
            v = order[(s+1+j)%n]
            U[u][v]=U[v][u]=high+err
    return U


def fit(D,circle=None):
    """Return (optimum error, seam after original label, fitted matrix, all seam errors)."""
    order,M=prepare_circle(D,circle)
    H,d=seam_deficits(M,M)
    errors=[x*Fraction(1,2) for x in d]
    s=min(range(len(M)),key=errors.__getitem__)
    return errors[s],order[s],materialize(H,order,s,errors[s]),errors


def fit_bands(lower,upper,circle=None):
    """Return all feasible seam labels and one fitted matrix, or ([],None)."""
    order,L=prepare_circle(lower,circle)
    _,U=prepare_circle(upper,order)
    H,d=seam_deficits(L,U)
    seams=[s for s,x in enumerate(d) if x==0]
    if not seams:
        return [],None
    return [order[s] for s in seams],materialize(H,order,seams[0],0)
