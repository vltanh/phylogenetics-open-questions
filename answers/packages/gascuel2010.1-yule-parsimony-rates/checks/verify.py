"""Exact algebra in the original variables and numerical checks of the asymptotics."""
from fractions import Fraction as F
from math import exp, log, sqrt


def original(r, s, d):
    def f(s, d):
        return (1-r)*s + r*d - 2*s*d - s*s
    return f(s, d), f(d, s)


def transformed(r, x, e):
    return (e-2*r)*x, (1-4*e+3*e*e-x*x)/2


def verify_identities():
    states = 0
    for r in map(F, ["0","1/20","1/6","1/4","5/12","3/4","2"]):
        for i in range(13):
            for j in range(i):
                s, d = F(i, 12), F(j, 12)
                if s+d > 1:
                    continue
                x, e = s-d, 1-s-d
                dx, de = transformed(r,x,e)
                ds, dd = original(r,s,d)
                assert dx == ds-dd and de == -ds-dd
                v, delta = F(1,3)-e, 2*r-F(1,3)
                assert dx == -(delta+v)*x
                assert -de == -v-F(3,2)*v*v+x*x/2
                if r == F(1,6):
                    R, w = 1/(x*x), v/(x*x)
                    dR = -2*dx/(x**3)
                    dw = -de*R + v*dR
                    assert dR == 2*w and dw == F(1,2)-(1-v/2)*w
                    assert dR+2*dw == 1+dR*dR/(4*R)
                states += 1
    ratios = 0
    for k in [F(i,11) for i in range(1,11)]:
        r = (1-k*k)/(6-2*k*k)
        b, a = k*(1-2*r), 2-6*r
        assert b*b == (1-2*r)*(1-6*r)
        assert a*a-4*b*b == 4*r*(2-3*r)
        for y in [F(i,10) for i in range(1,11)]:
            for q in [F(j,8) for j in range(9)]:
                z = y*q
                dx, de = transformed(r,b+y,2*r-z)
                assert dx == -z*(b+y)
                assert -de == b*y-a*z+y*y/2-3*z*z/2
                assert (-de-q*dx)/y == b-a*q+b*q*q+y*(1-q*q)/2
                ratios += 1
    print(states, "exact original/transformed states and", ratios, "exact subcritical ratios")


def integrate(field, state, end, steps):
    step = end/steps
    def move(s, h, k):
        return tuple(x+h*dx for x,dx in zip(s,k))
    t = 0.
    for _ in range(steps):
        a = field(t,*state)
        b = field(t+step/2,*move(state,step/2,a))
        c = field(t+step/2,*move(state,step/2,b))
        d = field(t+step,*move(state,step,c))
        state = tuple(x+step*(i+2*j+2*k+l)/6 for x,i,j,k,l in zip(state,a,b,c,d))
        t += step
    return state


def verify_dynamics():
    for r in (0.01,0.13,1/6,0.25,5/12,0.9):
        s,d = integrate(lambda t,s,d: original(r,s,d),(1.,0.),8.,1600)
        x,e = integrate(lambda t,x,e: transformed(r,x,e),(1.,0.),8.,1600)
        assert abs(x-(s-d))<1e-12 and abs(e-(1-s-d))<1e-12
        dx,de = transformed(r,x,e)
        assert dx<0 and de>0 and 0<e<min(2*r,1/3)
    for r in (0.04,0.12):
        a,b = 2-6*r,sqrt((1-2*r)*(1-6*r))
        slow = (a-sqrt(a*a-4*b*b))/2
        def field(t,y,q,log_prefactor):
            return (-q*y*(b+y), b-a*q+b*q*q+y*(1-q*q)/2,
                    slow-q*(b+y))
        initial = (1-b,2*r/(1-b),log(1-b))
        y,q,c = integrate(field,initial,100.,10000)
        assert abs(q-slow/b) < 1e-8
        later = integrate(field,(y,q,c),40.,4000)
        assert abs(c-later[2])<1e-8
    critical = lambda t,R,w: (2*w,0.5-(1-w/(2*R))*w)
    R,w = integrate(critical,(1.,1/3),1000.,20000)
    R2,w2 = integrate(critical,(R,w),1000.,20000)
    assert abs(R2-2000-log(2000)/4-(R-1000-log(1000)/4))<0.003
    assert abs(2000*w2/R2-0.5)<0.002
    for delta in (0.25,0.5,0.75):
        # Scale both variables before integration to retain the small tail.
        h = min(1.,2*delta)
        def scaled(t,X,V):
            v = exp(-h*t)*V
            return (-v*X, (h-1)*V-1.5*v*V+0.5*exp((h-2*delta)*t)*X*X)
        X,V = integrate(scaled,(1.,1/3),120.,12000)
        later = integrate(lambda t,X,V:scaled(120.+t,X,V),(X,V),20.,2000)
        if delta < 0.5:
            assert abs(V-X*X/(2*(1-2*delta)))<1e-8
        elif delta == 0.5:
            assert abs((later[1]-V)/20-X*X/2)<1e-8
        else:
            assert V>0 and abs(later[1]-V)<1e-8
        assert abs(X-later[0])<1e-8
    print("independent ODE comparison, subcritical prefactors, critical correction and all three tie tails passed")


if __name__=="__main__":
    verify_identities()
    verify_dynamics()
