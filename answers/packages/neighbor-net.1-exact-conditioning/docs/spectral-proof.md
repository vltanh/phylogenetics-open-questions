# Complete spectral calculation

This is a proof worksheet for the paper, not a claim of executed Lean checking.
Use the pair index set `P_n = {(i,j): 0 <= i < j < n}`, with `n >= 2`.
The Lean Fourier and compound identities hold already for `n > 0`;
the extremal formulas require the nonempty pair space supplied by `n >= 2`.

## 1. The signed difference matrix

Let `S` shift a vector forward one coordinate, with a minus sign at the wrap:
`(Sx)_i = x_(i+1)` for `i < n-1`, and `(Sx)_(n-1) = -x_0`.
Then `C = I-S`. For

\[
z_k=e^{(2k+1)\pi i/n},\qquad
F_{ik}=z_k^i,\qquad 0\leq i,k<n,
\]

we have `z_k^n = -1` and `C F = F diag(1-z_k)`. Distinct `k` give
distinct roots, all of modulus one. The geometric sum proves

\[
(F^*F)_{kl}=\sum_{i=0}^{n-1}(\overline z_kz_l)^i=n\,\delta_{kl}.
\]

The wrap sign is essential: ordinary periodic Fourier frequencies would
incorrectly introduce a zero eigenvalue.

## 2. The second compound

For any matrix `M`, set

\[
\mathcal C_2(M)_{ij,kl}=M_{ik}M_{jl}-M_{il}M_{jk}.
\]

The two-by-two Cauchy–Binet identity gives
`C2(MN)=C2(M)C2(N)`. It follows by expanding the two determinants and pairing
ordered indices `(k,l)` and `(l,k)`; diagonal terms vanish. Also
`C2(M*)=C2(M)*`, `C2(cM)=c^2 C2(M)`, and
`C2(diag d)=diag(d_k d_l)`.

Define

\[
W=\frac1n\mathcal C_2(F),\qquad
\lambda_{kl}=\frac12(1-z_k)(1-z_l),\quad k<l.
\]

Then `W*W=I`, since `C2(F*F)=C2(nI)=n^2I`; as a square matrix this
also implies `WW*=I`. For the actual inverse circular-split matrix
`B=1/2 C2(C)`,

\[
BW=W\operatorname{diag}(\lambda_{kl}),\qquad
B=W\operatorname{diag}(\lambda_{kl})W^*.
\]

This exhibits a complete unitary eigenbasis, including all multiplicities.
None of the eigenvalues vanishes. In particular

\[
W^*B^*BW=\operatorname{diag}(|\lambda_{kl}|^2).
\]

Thus the singular values of `B` are precisely

\[
b_{kl}=2\sin\frac{(2k+1)\pi}{2n}
             \sin\frac{(2l+1)\pi}{2n},\qquad k<l,
\]

and the singular values of `A=B^{-1}` are their reciprocals. A literal SVD
is obtained by replacing `W` on the left by
`W diag(lambda_kl/|lambda_kl|)` and using the positive diagonal `b_kl`.

## 3. Extreme singular values

Put `theta=pi/(2n)` and `c=cos(pi/n)`.

Every angle `(2k+1)theta` lies in `[theta,pi-theta]`, so every sine is
at least `sin(theta)`. The two distinct indices `0,n-1` attain this
value. Therefore

\[
\min_{k<l}b_{kl}=2\sin^2\theta=1-c.
\]

If `n=2m` is even (`m >= 1`), all angles lie at least `theta` away from `pi/2`.
Their sines are at most `cos(theta)`, attained at the two distinct
indices `m-1,m`. Consequently

\[
\max_{k<l}b_{kl}=2\cos^2\theta=1+c.
\]

If `n=2m+1` is odd (`m >= 1`), only index `m` has sine one. Every other index
has sine at most `cos(pi/n)`. In a distinct pair at least one index
is not `m`, giving the upper bound `2cos(pi/n)`, attained by
indices `m-1,m`. Thus

\[
\max_{k<l}b_{kl}=2c.
\]

It follows that

\[
\|A\|_2=\frac1{1-c},\quad
\|B\|_2=\begin{cases}1+c&n\text{ even},\\2c&n\text{ odd},\end{cases}
\]

and

\[
\kappa_2(A)=\|A\|_2\|A^{-1}\|_2
=\begin{cases}2/(1-c)-1&n\text{ even},\\2/(1-c)-2&n\text{ odd}.\end{cases}
\]

The matrix norm in these formulas is the Euclidean operator norm, not an
entrywise maximum norm. The argument is over the complexification of a real
matrix; its singular values and Euclidean operator norm agree with the real
ones because `A^T A` is the same real positive definite matrix in both fields.

The formal spectral witness is `complete_singular_diagonalization`, together
with `A_diagonalization` and the proved positivity of every `singularB` entry.
No sorted singular-value sequence or separately named literal SVD object is
required by the formal target. The phase-adjusted SVD above is the immediate
mathematical interpretation of this witness. The correspondence document
distinguishes that interpretation and scalar consequences from the exact
Lean declarations.

## Possible further corollary: sharpness of constrained stability

This observation is not formalized and is not asserted as a new theorem in
the submitted manuscript. It records a possible strengthening of the
coefficient-stability bound for a later pass.

Take a real unit vector `h` attaining `||B h||_2 = beta_n`, choose strictly
positive weights `w_0`, and put `d_0 = A w_0`. For sufficiently small
positive `t`, both `w_0` and `w_0 + t B h` are strictly positive. They fit
`d_0` and `d_0 + t h` exactly and hence are their unique NNLS minimizers.
The ratio of coefficient change to data change is therefore `beta_n`.
Together with Proposition 5, this would identify `beta_n` as the optimal
global Lipschitz constant. A formal extension would need the real
norm-attaining vector and the finite-coordinate positivity step.
