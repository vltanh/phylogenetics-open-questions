# Global exact inversion of compressed quartet scores on positive level-1 cycles of arbitrary length

**Research draft, November 30, 2026.** Catalogue status: **Partial** (noisy unknown-order inference and unobservable lengths remain). Scoped result: **Claimed complete** for all strictly stochastic cycles with **d ≥ 7** components, a supplied cyclic orientation and hybrid component. Earlier papers in this same question directory handle d=5,6. General proof and finite verification below; Lean source is a draft, not kernel checked.

## Abstract and prior work

BROOQS (Arasti–Mirarab 2026, DOI 10.64898/2026.08.31.748319) asks for the inheritance probability and branch lengths from its **compressed F matrix**. Allman–Baños–Garrote-Lopez–Rhodes (2024, DOI 10.1007/s11538-024-01339-4), Props. 22 and 24, already establish identifiability from *uncompressed quartet CFs*; that is not the new claim. A companion paper in this directory handles the positive five/six-component cases. Here we give an explicit global inverse for *every d≥7*, **rational for d≥8** and quadratic-algebraic for d=7, and a strongly consistent plug-in estimator for independent complete gene trees. It does not settle the BROOQS-Spectral ordering conjecture.

## NMSC model

Fix cyclic component order (0,1,...,d−1), with hybrid component 0. Delete the hybrid to obtain the path 1–2–⋯–(d−1). Its d−2 nonhybrid edge survivals are x₁,...,x_(d−2) ∈ (0,1); the inheritance probability toward parent 1 is g∈(0,1). Sample one lineage from each of four distinct components. The two displayed parental quartet contributions have weights g,1−g. A tree-quartet major pair has probability 1−2t/3, and each minor pair t/3, where t is the product of the intervening path-edge survivals.

For distinct i,j, BROOQS defines Fᵢⱼ as the sum of CF(ij|kl) over all pairs k<l outside {i,j}; Fᵢᵢ=0. Every row sums to binomial(d−1,3). Define

```text
Δ(i,j)=F[i,j+1]+F[i+1,j]-F[i,j]-F[i+1,j+1].
```

The indices used below are nonwrapping, with 1≤i<i+1<j<j+1≤d−1.

## Lemma 1: universal quartet cancellation

For a *single* linearly ordered tree with edge survivals z₀,...,z_(d−2) ∈[0,1], and i+1<j, its quartet aggregate has

```text
Δ(i,j) = [i(d−j−2)/3] · (prod_{k=i+1}^{j−1} z_k) · (1−z_i)(1−z_j).
```

**Proof.** Let the four focal leaves be (i,i+1,j,j+1), and group the signed contributions by outside leaves in their quartet. A quartet containing all four focal leaves contributes zero. For each fixed fifth leaf, the contributions with exactly three focal leaves cancel. For quartets containing two focal leaves, they must contain one from each adjacent focal pair. Fix their two other leaves u,v and classify their positions as **L** (before i), **M** (between i+1 and j), and **R** (after j+1). Direct substitution of the tree-quartet major/minor probabilities gives the complete table:

| Outside pair | LL | LM | LR | MM | MR | RR |
|---|---:|---:|---:|---:|---:|---:|
| Four-term sum | 0 | 0 | K | 0 | 0 | 0 |

where `K=(prod_{k=i+1}^{j−1}z_k)(1−z_i)(1−z_j)/3`. In the LR case all four pair probabilities are minor; factoring their contribution gives `K = [z_i z_j P + P − z_i P − z_j P]/3`, `P=prod_{k=i+1}^{j−1}z_k`. In every other zone pair at least one adjacent replacement leaves the quartet middle-edge product unchanged, causing the signed terms to cancel. Exactly i(d−j−2) outside pairs are LR, proving the formula. Zero-length endpoint edges (survival one) cause no exception. □

The two parental trees can be regarded as linear orders (0,1,...,d−1) with a survival-one edge before leaf 1, and (1,...,d−1,0) with a survival-one edge after leaf d−1. The respective outer-zone counts are `i(d−j−2)` and `(i−1)(d−j−1)`. Linearity of the mixture proves **for every positive d-cycle**:

```text
Δ(i,j) = [g·i(d−j−2)+(1−g)(i−1)(d−j−1)]/3
       · (prod_{k=i+1}^{j−1} x_k)(1−x_i)(1−x_j).       (1)
```

No statistical independence among quartets is needed for this algebraic identity. The accompanying independent checker inspects the six zone cases from literal individual quartets, not merely the final formula.

## Theorem 2: recover all middle edges for d≥8 (rational)

Let `L_j=Δ(1,j)`, j=3,...,d−3, and `R_i=Δ(i,d−2)`, i=2,...,d−4. From (1),

```text
L_j = g(d−j−2)/3 · (prod_{k=2}^{j−1}x_k)(1−x1)(1−x_j),
R_i = (1−g)(i−1)/3 · (prod_{k=i+1}^{d−3}x_k)(1−x_i)(1−x_(d−2)).
```

All these observables are strictly positive. Define

```text
p = (d−5)/(d−6) · L4/L3 = x3(1−x4)/(1−x3),
q = 3/2 · R3/R4          = x4(1−x3)/(1−x4).
```

Their inverse and the remaining middle edges are

```text
x3 = p(1+q)/(1+p),       x4 = q(1+p)/(1+q),
x2 = 1 − 2(R2/R3)(1−x3)/x3,
x_(j+1) = 1 − [(d−j−2)/(d−j−3)](L_(j+1)/L_j)(1−x_j)/x_j
           for j=4,...,d−4.
```

**Proof.** The two equations for p,q are a nonsingular linear system for x3,x4. The R2/R3 and consecutive Lj+1/Lj identities follow by cancelling common factors in (1). Inductively these formulas recover x2,...,x_(d−3) throughout the open domain, including d=8 where only one forward-recursion iteration is needed. □

## Theorem 3: seven components (one stochastic quadratic root)

When d=7 define `p=2L4/L3`, `q=2R2/R3` and `M=Δ(2,4)`. Formula (1) gives `M=2x3(1−x2)(1−x4)/3`, so

```text
K=3M/(2pq) = (1−x3)^2/x3 >0.
x3 = (2+K−sqrt(K²+4K))/2,
x2 = 1−q(1−x3)/x3,
x4 = 1−p(1−x3)/x3.
```

The function x↦(1−x)²/x is strictly decreasing on (0,1), so this root is the **unique** one in the stochastic interval. The second quadratic root lies outside (0,1). □

## Lemma 4: the inheritance coefficient is strictly positive

The preceding theorems recover every edge except x1 and x_(d−2). Define their weighted absence masses:

```text
a = g(1−x1) = 3L3/[(d−5)x2(1−x3)],
b = (1−g)(1−x_(d−2))
  = 3R_(d−4)/[(d−5)x_(d−3)(1−x_(d−4))].
```

All the following quantities involve **only recovered middle edges**:

```text
T_k = prod_{r=2}^{k−1}x_r                         (2≤k≤d−2);
y_r = x_r (2≤r≤d−3), y_(d−2)=1;
U_(k,l) = prod_{r=k}^{l−1}y_r                     (2≤k<l≤d−1);
S_L = sum_{k=2}^{d−2}(d−k−1)T_k;
S_R = sum_{2≤k<l≤d−1} U_(k,l);
S_E = sum_{k=2}^{d−2} prod_{r=k}^{d−3} x_r;
N = binomial(d−2,2);             C_g = N−(2S_L+S_R)/3.
```

The quartet containing {0,1,k,l} contributes to F01, under the first parental tree, the **major** CF `1−2x1 T_k/3`, and under the second the **minor** CF `U_(k,l)·x_(d−2)^[l=d−1]/3`. Summing and substituting `gx1=g−a`, `(1−g)x_(d−2)=1−g−b` yields

```text
F01 = S_R/3 + g C_g + 2 a S_L/3 − b S_E/3.         (2)
```

Moreover each pair k<l contributes to `C_g` the nonnegative quantity `1−(2T_k+U_(k,l))/3`. At (k,l)=(3,4), `T_3=x2<1`, so at least one summand is **strictly positive**. Thus `C_g>0`. □

## Theorem 5: global injectivity for all d≥7

Having recovered the middle edges and a,b, equations (2) give the unique inheritance and endpoint edges:

```text
g = [F01−S_R/3−(2/3)a S_L+(1/3)b S_E]/C_g,
x1 = 1−a/g,                   x_(d−2) = 1−b/(1−g).
```

Every denominator is nonzero on the positive model. Therefore **no two strictly stochastic points with the same cycle orientation have the same F matrix**. The map is birational for d≥8 and admits an explicit quadratic-algebraic inverse for d=7. □

An exact **necessary-and-sufficient stochastic-image recognition algorithm** checks symmetry, zero diagonal, row sums, positivity of used contrasts, computes this inverse, checks every reconstructed parameter is in (0,1), and then independently reconstructs *all* F entries from the literal quartet model. Passing exhibits an exact stochastic preimage; Theorem 5 proves uniqueness. The final direct quartet check takes O(d⁴) arithmetic operations and O(d²) storage; these are arithmetic-operation, not bit-complexity, bounds.

## Corollary 6: strong statistical consistency with independent complete gene trees

Fix a positive parameter point and the true cyclic orientation. Let m i.i.d. **whole gene trees** be sampled from the NMSC. Each Fij contribution from one gene tree sums `B_d=binomial(d−2,2)` indicators and lies in `[0,B_d]`. Thus Hoeffding and union bound give

```text
P(max_{i<j} |Fhat_ij−F_ij| > ε)
    ≤ d(d−1) exp(−2m ε²/B_d²).
```

The full matrix Fhat converges almost surely entrywise to F. All inverse denominators and any quadratic discriminants have strict valid-domain margins at the true point; the formula is continuous in a neighborhood of F. **Apply the inverse directly to empirical Fhat without demanding exact model membership**: it is eventually defined and strongly consistent almost surely. This does **not** assume independence of quartets from the same gene tree. It does assume independent complete gene trees, a known orientation, and a positive stochastic point; estimated gene-tree errors or finite-sequence consistency are not proved.

The earlier five- and six-component inverses in this directory are likewise continuous on their open domains, so combining the two papers covers **all d≥5** for locally observable parameters, given the correct order/hybrid component.

## Validation, Lean scope, and remaining open tasks

The direct quartet model and the algebraic inverse are independent exact implementations. The separate combinatorial checker verified **84,080 quartet-partition zone groups** over d=7,...,12 and both parental trees, including the 3-/4-focal cancellations. The seven-cycle exact inverter passed 729 grid points. The rational all-size inverse passed additional independent reconstructions for every d=8,...,20. Symbolic full-quartet contrast expansion passed d=6,...,10. Finite tests are not substituted for the mathematical general proof.

The Lean extension targets the explicit algebraic contrast model and inverse lemmas. Its scope does not include a kernel-checked implementation of the NMSC graph reduction, all quartet-counting steps, or Hoeffding's inequality. **No Lean compilation, kernel check, Comparator/NanoDa run, human review or external Palomar submission occurred.** Draft proof source must not be mistaken for verified Lean.

**Unresolved catalogue-level scope:** four-cycle singularities, incoming-hybrid lengths invisible to one-lineage-per-component quartet CFs, arbitrary higher-level networks, statistically reliable unknown-order/hybrid recovery (BROOQS-Spectral conjecture), missing data and gene-tree estimation errors. The original BROOQS parameter inference question is retained as **Partial**, while the positive population inverse for all d≥5 is **Claimed complete** within the explicitly stated model.

### References

Arasti and Mirarab (2026), *BROOQS*, DOI 10.64898/2026.08.31.748319. Allman, Baños, Garrote-Lopez and Rhodes (2024), *Identifiability of Level-1 Species Networks from Gene Tree Quartets*, DOI 10.1007/s11538-024-01339-4. Hoeffding (1963), *Probability inequalities for sums of bounded random variables*, JASA 58:13–30.