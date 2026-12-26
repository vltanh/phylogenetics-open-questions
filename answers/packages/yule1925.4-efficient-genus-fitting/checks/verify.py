"""Checks on the historical histograms, finite-age frequency law and fitted covariances."""
from math import expm1, fsum, isclose, log
from fit import FITS, fit, invert, model, read_histograms, summarize


def close(left, right, tol=2e-9):
    assert isclose(left, right, rel_tol=tol, abs_tol=tol), (left, right)


def check_law(t, rho):
    rows = list(model(t, rho))
    a, theta = 2**-t, 1/rho
    close(fsum(row[1] for row in rows), 1)
    close(fsum(row[2] for row in rows), 0)
    close(fsum(row[3] for row in rows), 0)
    close(rows[0][1], (theta+a**(theta+1))/(1+theta))
    target_mean = 1-log(a) if theta==1 else 1-expm1((theta-1)*log(a))/(theta-1)
    close(fsum(k*p for k,p,_,_ in rows), target_mean)
    derivative_rows = list(model(t,rho,100))
    step = 0.00001
    for coord in (0,1):
        tstep, rstep = (step,0) if coord==0 else (0,step)
        plus = list(model(t+tstep, rho+rstep, 101, 64))
        minus = list(model(t-tstep, rho-rstep, 101, 64))
        for k in (1,2,10,50,100):
            finite_difference=(plus[k-1][1]-minus[k-1][1])/(2*step)
            close(derivative_rows[k-1][coord+2], finite_difference)
    # Direct sensitivity calculation from the raw moments, independent of
    # the summary-covariance propagation in summarize().
    f = rows[0][1]
    m = fsum(k*p for k,p,_,_ in rows)
    J = (*rows[0][2:], fsum(k*dx for k,_,dx,_ in rows), fsum(k*dy for k,_,_,dy in rows))
    jt,jr,mt,mr = J
    determinant=jt*mr-jr*mt
    assert determinant>0
    fisher = invert(fsum(dx*dx/p for _,p,dx,_ in rows),fsum(dx*dy/p for _,p,dx,dy in rows),
                    fsum(dy*dy/p for _,p,_,dy in rows))
    transformed=[]
    for k,p,_,_ in rows:
        z=(k==1)-f
        transformed.append((p,(mr*z-jr*(k-m))/determinant,(jt*(k-m)-mt*z)/determinant))
    diff = (fsum(p*x*x for p,x,_ in transformed)-fisher[0],
            fsum(p*x*y for p,x,y in transformed)-fisher[1],
            fsum(p*y*y for p,_,y in transformed)-fisher[2])
    assert diff[0]>0 and diff[0]*diff[2]-diff[1]**2>0
    return len(rows)


def main():
    hists=read_histograms()
    totals={'Chrysomelidae':(627,9997),'Cerambycinae':(1024,5719),
            'Snakes':(293,1475),'Lizards':(259,1580)}
    fits={'Chrysomelidae':(6.412323,1.908700),'Cerambycinae':(4.752131,1.235068),
          'Snakes':(4.101211,1.315319),'Lizards':(4.713536,1.345125)}
    for name, hist in hists.items():
        n, spp=totals[name]
        assert (sum(hist.values()),sum(k*c for k,c in hist.items()))==(n,spp)
        x,y=fit(hist)
        close(x,fits[name][0],6e-7)
        close(y,fits[name][1],6e-7)
        t,r=FITS[name]
        base=summarize(t,r,n)
        check=summarize(t,r,n,order=80)
        for result,other in zip(base,check):
            for v,w in zip(result,other): close(v,w)
        print(name, 'historical counts, model derivatives, quadrature, covariance gain and refit checked;',
              check_law(t,r),'sizes for information sum')
    # Includes both sides of the shape-one removable singularity.
    for p in [(1,.4),(2,1),(3,2)]: check_law(*p)
    for h in ({1:3},{2:4}):
        estimates=fit(h)
        assert min(estimates)>0
    print('Three additional interior settings and two fallback samples checked.')


if __name__ == '__main__':
    main()
