# Addendum: nonuniform-root complete-history reconstruction

**Question:** \`gascuel2014.2\`. **Original broad question:** Partial.
**Result claimed in this addendum:** exact five-state accuracy algorithm and prior-robust threshold for homogeneous binary edge channels.
**Proof status:** mathematical derivation and independent finite testing; Lean source is an uncompiled proof draft. This addendum does not claim external peer review or kernel verification.

## 1. Setting and prior work

Let T be any fully binary rooted tree with n observed leaves. Internal vertices, including the root, are hidden. The root has prior probability alpha of state 0 and beta=1-alpha of state 1; alpha can be anywhere in [0,1]. Each edge independently flips a Boolean state with a common p in [0,1/2]. The objective is the *joint* probability of correctly guessing every hidden state, averaged over the generated leaf data.

Classical maximum-product ancestral decoding itself is prior work (Pupko et al. 2000); the binary Fitch score enumeration is prior work (Steel 1993). Our preceding manuscript in this directory established an exact, topology-independent complete-history accuracy recurrence with a uniform root prior. The contribution claimed here is the small exact *expected whole-history accuracy* automaton for an arbitrary prior and its prior-uniform critical law, not the classical decoder.

For n=1, the root is observed and optimal success is 1. Assume n>=2, put q=1-p and t=p/q (so 0<=t<=1), and let E=2n-2. Root-conditioned minimal-change costs for an observed leaf pattern x are C_0(x), C_1(x). A leaf fixed at 0 has costs (0,infinity), and a leaf fixed at 1 has (infinity,0). At a fork with children L and R,

C_s(x) = min[C_0(x_L)+[s!=0], C_1(x_L)+[s!=1]]
       + min[C_0(x_R)+[s!=0], C_1(x_R)+[s!=1]].

For a non-leaf, set m=min(C_0,C_1) and d=C_1-C_0. Then d lies in {-2,-1,0,1,2}. We also use the signs + and - for the two leaf types. For any child, the cost after attaching its parent edge is m plus (0,1), (0,0), or (1,0) according as d is positive, zero, or negative, respectively. Thus, for child signs, at a fork,

d_parent = number_of_positive_children - number_of_negative_children,
m_parent = m_left + m_right + [one child positive and the other negative].

The leaf sign is all that matters to this transition; it is **not** an assertion that an incompatible leaf root is an allowed hidden history.

## 2. Exact five-state recurrence

For each internal subtree define H_d(T;t) = sum over leaf patterns x with gap d of t^{m(x)}. For the purpose of joining a leaf to its parent, initialize its *sign-sentinel* histogram as

(H_-2,H_-1,H_0,H_1,H_2) = (0,1,0,1,0).

For any histogram L, write L_+=L_1+L_2, L_-=L_-1+L_-2, and L_0 as usual; likewise for R. Joining two children gives

H_-2 = L_- R_-;
H_-1 = L_- R_0 + L_0 R_-;
H_0  = L_0 R_0 + t (L_+ R_- + L_- R_+);
H_1  = L_+ R_0 + L_0 R_+;
H_2  = L_+ R_+.

**Theorem A (exact average success).** For every T with n>=2 and every alpha,p in their stated ranges, the optimal complete-hidden-state Bayes success is

B_T(alpha,p) = q^E [
 H_-2 max(alpha t^2,beta) + H_-1 max(alpha t,beta)
 + H_0 max(alpha,beta)
 + H_1 max(alpha,beta t) + H_2 max(alpha,beta t^2) ].

The same optimum holds for guessing *all* endpoint-change indicators, because the observed leaves together with a feasible complete edge record uniquely determine all internal states. Infeasible edge records have zero success.

**Proof.** With a fixed observed leaf vector x and a specified root state s, the probability of the most likely complete internal assignment with this root equals q^E t^{C_s(x)}. This follows by maximizing the independent edge-transition product and minimizing changes (including t=0 by 0^0=1). Under root weights alpha,beta the MAP contribution for x is q^E max(alpha t^{C_0(x)}, beta t^{C_1(x)}). The child transition displayed above follows from the two permitted edge states. Its sign arithmetic yields precisely the five finite histogram entries. Summing the MAP contributions by d gives the formula. Each child merge uses a constant number of scalar additions and multiplications; postorder evaluation takes **O(n) arithmetic operations** and O(h) recursion memory on a tree of height h (or O(n) memory with an explicit array). This is not a bit-complexity claim. A MAP assignment for a particular leaf pattern can still be obtained by the classical max-product decoder.

## 3. Robustness to every root prior

For the uniform prior, write U_n(p) for the accuracy from the preceding manuscript, which is independent of T and satisfies U_1=1, U_2=q, and U_n=q^2 U_{n-1}+2pq^3 U_{n-2}. The sign-symmetric histogram obeys H_-d=H_d. Put A=H_1+H_2 and D=H_0. Then U_n=q^E(A+D/2).

**Lemma B (uniform histogram bound).** For every tree and 0<=t<=1, D<=2tA.

**Proof.** The leaf has A=1,D=0. Under a fork,
A=A_L A_R+A_L D_R+D_L A_R and D=D_L D_R+2t A_L A_R.
By induction D_R<=2tA_R. Using nonnegativity,
D <= 2t D_L A_R+2t A_L A_R <= 2t A.
Symmetry follows simultaneously by complementing every leaf state.

**Theorem C (uniform prior-robust sandwich).** For every tree, every p in [0,1/2], and every alpha in [0,1],

U_n(p) <= B_T(alpha,p) <= (1+2p/(1-p)) U_n(p).

**Proof.** For n=1 the conclusion is equality. For n>=2 exchange the state labels if necessary, so alpha>=beta. Group the two positive and two negative histogram terms. A positive gap contributes alpha per unit histogram mass; a negative gap of size j contributes max(alpha t^j,beta). Thus
B_T/q^E = alpha A + sum_{j=1,2} H_j max(alpha t^j,beta) + alpha D.
Since max(alpha t^j,beta)>=beta and alpha>=1/2, this is at least A+D/2.
For the upper bound, max(alpha t^j,beta)<=beta+alpha t^j<=beta+t. Hence
B_T/q^E <= A+tA+alpha D <= A+D/2+tA+D/2
 <= A+D/2+2tA <= (1+2t)(A+D/2),
where D<=2tA was used. All inequalities include the endpoints and degenerate priors.

**Corollary D (sharp limit under arbitrary varying root priors).** Let T_n be any sequence of fully binary rooted trees with n observed leaves, p_n in [0,1/2], and *arbitrary* alpha_n in [0,1] (not necessarily converging). Then

* If n p_n^2 -> lambda < infinity, B_{T_n}(alpha_n,p_n) -> exp(-5lambda).
* B_{T_n}(alpha_n,p_n) -> 1 **iff** n p_n^2 -> 0.
* B_{T_n}(alpha_n,p_n) -> 0 **iff** n p_n^2 -> infinity.

**Proof.** The preceding manuscript proves all three assertions for U_n, as well as U_n <= exp(-(5/4)(n-1)p^2). If n p_n^2 is bounded then p_n->0, so the multiplicative sandwich tends to equality. For consistency necessity, if B_n->1 but p_n does not tend to zero, a subsequence has p_n>=epsilon>0, forcing U_n->0 and B_n<=3U_n->0: contradiction. Hence p_n->0, so B_n->1 forces U_n->1 and thus n p_n^2->0. Conversely the uniform theorem and sandwich give sufficiency. For vanishing, U_n<=B_n gives necessity; B_n<=3U_n gives sufficiency. No positive lower bound on alpha_n or beta_n is assumed.

## 4. Topology really can matter

Take p=1/5 and alpha=9/10. Four-leaf balanced T=((leaf,leaf),(leaf,leaf)) gives
B_T=57344/78125. Four-leaf comb T=(leaf,(leaf,(leaf,leaf))) gives
B_T=56064/78125. Under a uniform prior both give U_4=9728/15625.
Therefore the preceding shape-independence theorem does **not** extend to arbitrary root priors, even though its critical scaling and constant do.

## 5. Reproduction and exact checks

The supplied independent oracle enumerates complete vertex assignments with their actual root prior and branch masses; it does not use the five-state recurrence or Fitch scores. It agrees in 258 root-prior MAP comparisons involving all 48 rooted unordered shapes through eight leaves and 1,069,728 enumerated assignments. A separate loop checks 3,840 exact prior-sandwich cases, histogram symmetry, tie bound, and equality with the previous uniform recurrence for shapes through ten leaves.

Run \`python3 checks/prior_verify.py\` from this directory. The five-state evaluator is \`src/prior_accuracy.py\`.

**Formalization boundary.** The existing 43 Palomar targets in this directory correspond to the uniform-prior paper. The attached \`Prior.lean\` records the five-state recurrence and source-level algebraic proof drafts, but the new conditional-cost-to-actual-history bridge, the entire new algorithm correctness theorem, and the three varying-prior limit statements are not yet independently matched Palomar targets or kernel-verified. This addendum is therefore a mathematically argued research continuation with **partial new Lean coverage**, not an assertion of a fully verified additional Palomar submission.

## References

- Gascuel & Steel, *Systematic Biology* 63 (2014), 421-435, https://doi.org/10.1093/sysbio/syu010 .
- Steel, *Discrete Applied Mathematics* 41 (1993), 245-261, https://doi.org/10.1016/0166-218X(90)90058-K .
- Pupko et al., *Molecular Biology and Evolution* 17 (2000), 890-896, https://doi.org/10.1093/oxfordjournals.molbev.a026369 (classical joint ancestral reconstruction); see also contemporary review https://academic.oup.com/bioinformatics/article/35/21/4290/5448860 .
- Preceding uniform-prior manuscript and source audit: \`docs/paper.tex\`, \`docs/selection-audit.md\` in this directory.
