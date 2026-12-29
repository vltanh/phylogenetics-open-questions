"""All optimal unordered root splits from the zero bits of n−1."""
def splits(n):
    if n<2:return
    h=(n-1).bit_length()-1
    t=n-1-(1<<h)
    free=((1<<h)-1)^t
    subset=free
    while True:
        a=t|subset
        b=t|(free^subset)
        if a<=b:
            yield a+1,b+1
        if not subset:break
        subset=(subset-1)&free


def counts(N):
    m=[0,1]+[0]*max(0,N-1)
    for n in range(2,N+1):
        for i,j in splits(n):
            m[n]+=m[i]*m[j] if i<j else m[i]*(m[i]+1)//2
    return m


def tail(n,k):
    return (n-1)//(1<<(k-1))
