"""Rational-function certificates for the equal-edge TBR comparison."""
from functools import cache
from itertools import product, zip_longest
from math import gcd


@cache
def multiply(a,b):
    c = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j] += x*y
    return tuple(c)


def add(a,b):
    c = [x+y for x,y in zip_longest(a,b,fillvalue=0)]
    while c and c[-1]==0:
        c.pop()
    return tuple(c)


def rat(x):
    return x if isinstance(x,Ratio) else Ratio((x,))


class Ratio:
    """Numerator in z with a positive constant times products of fixed denominators."""
    def __init__(self,num,scale=1,exps=(0,0,0)):
        assert scale>0
        g = gcd(*num,scale)
        self.n = tuple(x//g for x in num)
        self.q = scale//g
        self.e = exps

    def __add__(self,y):
        y = rat(y)
        lcm = self.q*y.q//gcd(self.q,y.q)
        exp = tuple(map(max,self.e,y.e))

        def lift(x):
            a = tuple(t*(lcm//x.q) for t in x.n)
            for e,f,b in zip(exp,x.e,denominators):
                for _ in range(e-f):
                    a = multiply(a,b)
            return a

        return Ratio(add(lift(self),lift(y)),lcm,exp)

    __radd__ = __add__

    def __mul__(self,y):
        y = rat(y)
        return Ratio(multiply(self.n,y.n),self.q*y.q,tuple(a+b for a,b in zip(self.e,y.e)))

    __rmul__ = __mul__

    def __neg__(self):
        return Ratio(tuple(-a for a in self.n),self.q,self.e)

    def __sub__(self,b):
        return self+(-b)

    def __rsub__(self,b):
        return (-self)+b

    def __truediv__(self,b):
        if isinstance(b,int):
            return Ratio(self.n,self.q*b,self.e)
        i = denominators.index(b.n)
        assert not any(b.e)
        return Ratio(tuple(v*b.q for v in self.n),self.q,tuple(e+int(j==i) for j,e in enumerate(self.e)))

    def __pow__(self,k):
        assert k>=1
        out = self
        for _ in range(k-1):
            out = out*self
        return out


def positive(x,tag=''):
    a = rat(x).n
    assert a and a[0]>0 and min(a)>=0,(tag,a)


def nonnegative(x,tag=''):
    a = rat(x).n
    assert not a or min(a)>=0,(tag,a)


# y = 5/9 + z/9, z >= 0. Use integer multiples of the denominator polynomials.
denominators = ()
Y = Ratio((5,1))
W = 9+Y
U = Y**2+36*Y+162
V = 2*Y**2+54*Y+243
denominators = W.n,U.n,V.n
for den in denominators:
    assert min(den)>0
x = Y/W
h = V/U/2
inv = 2*U/V
S = 2*W**2/V
D = 2*W*Y/V
M = inv**2
A = 17*(inv-1)/8
J = S+(1-h)*D**2/4
G = ((S,D),(S,S*h),(rat(1),h))


def join(a,b):
    s,d = a
    t,e = b
    return s+t-(3*s*t-d*e)/2,d+e-(s*e+d*t)/2


def send(a,correlation=h):
    s,d = a
    return s,correlation*d


def scalar(a,b):
    s,d = a
    return s-b*d


def signed(a,b,cross=True,inverse=inv):
    E,F = a
    t,e = b
    if cross:
        E = E*inverse
    return (1-t/2)*E+e*(1-F/2),t+(1-3*t/2)*F+e*E/2


def check_envelopes():
    positive(h-x)
    positive(1-h)
    positive(2*S-1)
    positive(1-S)
    positive(A)
    positive(M-A)
    positive(3-2*(M-A))
    positive(J)
    positive(1-x*x*inv)
    assert not (1-h*inv).n and not (S*x-D).n
    # A pentagon for the prefix Fitch set measured at the current path vertex.
    corners = [(rat(1)/2,h*x/2),(rat(1)/2,h/2),(S,h*D),(rat(1),h*h),(rat(1),h)]

    def local(s,d):
        for q in [2*s-1,1-s,h*s-d,d-h*x*s,
                  (1-S)*(d-h*D)-h*(h-D)*(s-S)]:
            nonnegative(q,'prefix')

    for g in G:
        local(*send(g))
    for a,g in product(corners,G):
        b = join(a,g)
        local(*send(b))
        for c in G:
            nonnegative(join(b,c)[0]-J,'mass')
    # A second pentagon for signed quantities divided by the path correlation.
    def global_bounds(E,F):
        for q in [E,F,M-E,3-2*F,F+A-E]:
            nonnegative(q,'signed')

    for s,d in G:
        global_bounds(d,s)
    half = rat(3)/2
    signed_corners = [(0,0),(A,0),(M,M-A),(M,half),(0,half)]
    for a,g in product(signed_corners,G):
        a = tuple(map(rat,a))
        global_bounds(*signed(a,g))
        E,_ = signed(a,g,False)
        nonnegative(E)
        nonnegative((3-2*h)-E,'terminal')
    for old in map(lambda ab:join(*ab),product(G,repeat=2)):
        for b in (x,h):
            positive(J-b*(3-2*h)*h**6-scalar(old,b),'long')
        for c,d in product(G,repeat=2):
            s,t = join(c,d)
            positive(J**2*(1-x*x*inv)-old[0]*s+h*old[1]*t,'two')
    print('Prefix, signed, long-path and two-end bounds passed.',flush=True)


def path(words,correlation=h,inverse=inv):
    old = words[-1]
    for a in words[-2:0:-1]:
        old = send(join(a,old),correlation)
    old = join(words[0],old)
    local = words[0]
    tag = local[::-1]
    for a in words[1:-1]:
        local = join(send(local,correlation),a)
        tag = signed(tag,a,inverse=inverse)
    new = join(local,words[-1])[0],correlation**(len(words)-2)*signed(tag,words[-1],False)[0]
    return old,new


def check_short():
    for k in range(2,6):
        for words in product(G,repeat=k+2):
            old,new = path(words)
            for b in (x,h):
                positive(scalar(new,b)-scalar(old,b),k)
        print('Path length',k,'passed.',flush=True)
        multiply.cache_clear()


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run Python with assertions enabled')
    check_envelopes()
    check_short()
