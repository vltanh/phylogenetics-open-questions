# Mathematical review notes

Question `gu1995.1` remains **Partial**. The proposed result quantifies the information loss caused by estimating the gamma shape together with the invariant fraction, in the original continuous-gamma model on a known positive Jukes–Cantor tripod. It is not a full solution for unknown trees, discrete gamma, or finite-sample minimax risk.

Write `w=1−theta`, `alpha=exp(−t)` and let the three pendant lengths be positive. The three pair distances are `s1,s2,s3`; their pendant sum is `T`. The nonconstant equality classes have probabilities `w q_i(alpha)`, and the constant class has probability `1−w k(alpha)`, where `k=sum q_i`.

For any finite positive nonconstant probabilities `q_i` and shape derivatives `d_i`, put `A=sum d_i^2/q_i`, `h=sum d_i`, `k=sum q_i`, and `H=k A−h^2`. Exact Fisher identities are

```
I_ww = k/[w(1−wk)],
I_wa = h/(1−wk),
I_aa = w A + w^2 h^2/(1−wk),
I_eff = H/[w(A−wH)],
H = (1/2) sum_{i,j} (q_i d_j−q_j d_i)^2/(q_i q_j).
```

For JC4, write `F_s(alpha)=1−exp(−alpha log(1+s/alpha))`. Then

```
q_i = (3/16)(−3 F_si+F_sj+F_sk+2 F_T), i=1,2,3,
q_D = (3/8)(F_s1+F_s2+F_s3−2 F_T).
```

The coefficients of `alpha t` are `a_i=3/16` and `a_D=3/8`, summing to `K=15/16`. The intercepts divided by these coefficients are

```
b_i = S−4 log(si)+2 log(T),
b_D = S−2 log(T),
S = log(s1)+log(s2)+log(s3).
```

The cancellation-safe scalar lemma proves

```
t*(F_s(exp(−t))/exp(−t)−t−log(s)) -> 0,
t*(F_s'(exp(−t))−t−log(s)+1) -> 0.
```

Its proof uses `log(1+s/alpha)=t+log(s+alpha)`, the estimate `0≤log(1+alpha/s)≤alpha/s`, and the quadratic remainder for `exp(−u)`. Both errors are `O(alpha t^2)` before multiplying by `t`; exponential decay dominates the resulting cubic polynomial.

Finite linear combinations then give `q_i=alpha a_i(t+b_i)+O(alpha^2 t^2)` and `d_i=a_i(t+b_i−1)+O(alpha t^2)`. Therefore

```
(q_i d_j−q_j d_i)/alpha -> a_i a_j(b_j−b_i),
t^2 H -> K V,
(alpha/t) A -> K,
V = sum_i a_i b_i^2−(sum_i a_i b_i)^2/K.
```

In the JC4 case, with `lbar=S/3`, expansion gives

```
V = C = 3 sum_i(log(si)−lbar)^2 + (18/5)(log(T)−lbar)^2.
```

Since every `si<T`, `C>0` for every positive tripod. Consequently

```
(t^3/alpha) I_eff -> C/w,
I_ww/(alpha t) -> 15/(16w),
t^4 I_eff/I_ww -> 16 C/15.
```

This is an exact leading information coefficient and a fourth-power logarithmic loss in efficiency. In particular, it is still present on the equal-edge tripod, where `C=(18/5)log(3/2)^2`. No Cramér–Rao expression is being promoted to a finite-sample minimax theorem.

General finite-coefficient lemma: replace the JC coefficient matrix by any finite real matrix `M_ij`, let `q_i=sum_j M_ij F_sj`, assume every `a_i=sum_j M_ij>0`, and define `b_i=sum_j M_ij log(sj)` without dividing by `a_i`. Then the same proof gives `C=sum_i b_i^2/a_i−(sum_i b_i)^2/sum_i a_i`. This provides the common proof; the source application remains JC4.
