"""Unlabelled rooted nonunary shapes with restricted binary splits."""
def allowed(family,i,j):
    n=i+j
    if n<4:
        return True
    if family=="empty":
        return False
    if family=="zero":
        return j-i<=1
    if family=="one":
        return i==1
    if family=="odd-one":
        return i==1 and n%2==1
    raise ValueError(family)


def counts(family,N):
    a=[0]*(N+1)
    forest=[1]+[0]*N
    divisor=[0]*(N+1)
    for n in range(1,N+1):
        # divisor[n] currently contains strictly proper divisor terms.
        num=divisor[n]+sum(divisor[k]*forest[n-k] for k in range(1,n))
        whole,rem=divmod(num,n)
        assert rem==0
        rejected=0
        for i in range(1,n//2+1):
            j=n-i
            if not allowed(family,i,j):
                rejected+=a[i]*a[j] if i<j else a[i]*(a[i]+1)//2
        a[n]=(n==1)+whole-rejected
        forest[n]=whole+a[n]
        for multiple in range(n,N+1,n):
            divisor[multiple]+=n*a[n]
    return a


def extremizers(N):
    """Return total minima, mean minima, ordinary mean maxima, corrected mean maxima."""
    e,z,o,c=[counts(f,N) for f in ("empty","zero","one","odd-one")]
    rows=[]
    for n in range(1,N+1):
        if n<4:
            rows.append((z[n],z[n],z[n],z[n]))
        else:
            rows.append((z[n],z[n]-e[n],o[n]-e[n],2 if n in (4,6) else c[n]-e[n]))
    return rows
