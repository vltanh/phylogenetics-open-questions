"""Exact internal-size CDFs by integer-packed squaring and moment extraction."""
from fractions import Fraction as Q
from math import comb, factorial


def catalan(k):
    return comb(2*k,k)//(k+1)


def square_low(coeffs, count, width):
    """Pack nonnegative coefficients in base 256**width and return a square prefix."""
    packed = int.from_bytes(b"".join(v.to_bytes(width,"little") for v in coeffs),"little")
    squared = packed*packed
    raw = (squared%(1<<(8*width*count))).to_bytes(width*count,"little")
    return [int.from_bytes(raw[k:k+width],"little") for k in range(0,len(raw),width)]


def height_rows(model, N):
    """Yield CDF numerators for h=0,...,N−1 and fixed denominators, for 1≤n≤N."""
    if N<1 or model not in ("Yule","PDA"):
        raise ValueError((model,N))
    scale=factorial(N-1) if model=="Yule" else 1
    den=([scale]*N if model=="Yule" else [catalan(j) for j in range(N)])
    bound=max(den)
    width=(int(N*bound*bound).bit_length()+7)//8
    row=[scale]+[0]*(N-1)
    yield row,den
    for _ in range(1,N):
        square=square_low(row,N-1,width)
        if model=="Yule":
            values=[]
            for k,coeff in enumerate(square,1):
                quotient,rem=divmod(coeff,k*scale)
                assert rem==0
                values.append(quotient)
            row=[scale]+values
        else:
            row=[1]+square
        yield row,den


def moments(model,N):
    first,second=[0]*N,[0]*N
    for h,(nums,den) in enumerate(height_rows(model,N)):
        for j,num in enumerate(nums):
            first[j]+=den[j]-num
            second[j]+=(2*h+1)*(den[j]-num)
    means=[Q(x,y) for x,y in zip(first,den)]
    variances=[Q(x,y)-m*m for x,y,m in zip(second,den,means)]
    return means,variances
