from fractions import Fraction as F
from math import isclose
from hybrid import DESIGN, OFFSET, profile, repaired_time_step, source_step, three_tip_q


def ratio(s):
    return (661*s*s-512*s+306)/(112*s*s+186*s+7)


def cubic(s):
    return 112*s**3-596*s**2+640*s+57


if __name__ == '__main__':
    tested = 0
    for t in map(F,[1,3,7]):
        for j in range(1,36):
            s = 1+F(j,7)
            a,b = source_step(t,t*s)
            assert a > 0 and b > a and b/a == ratio(s)
            assert abs(b/a-3) <= F(4,5)*abs(s-3)
            tested += 1
    t,T = F(52,5),F(156,5)
    assert source_step(t,T) == [t,T]
    q = three_tip_q(t,T)
    assert q == [8,8,16,36]
    assert 4-sum(x/y for x,y in zip(q,[t,t,T-t,T])) == F(7,13)
    new = repaired_time_step(DESIGN,[t,T],q,OFFSET)
    assert profile(*new) < profile(t,T)
    lo,hi = 3.,4.
    for _ in range(55):
        mid = (lo+hi)/2
        if cubic(mid)<0: lo = mid
        else: hi = mid
    r = (lo+hi)/2
    optimum_age = (14+242/(4*r-1))/4
    left = source_step(optimum_age,r*optimum_age)
    assert profile(*left) > profile(optimum_age,r*optimum_age)
    for _ in range(60): left = source_step(*left)
    assert isclose(left[0],float(t),rel_tol=1e-12)
    assert isclose(left[1],float(T),rel_tol=1e-12)
    print(f"{tested} exact spatial and LS updates; fixed score 7/13; "
          f"interior peak ratio {r:.8f}; weighted step decreases loss.")
