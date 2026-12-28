# Research record: hein2000.8

Date: **29 November 2026**. Primary scope frozen after mathematical and independent source review.

## Selection and duplication audit

The requested source question is from Hein et al. (2000), discussion p. 276: whether whole sequences can be born from an equilibrium distribution and killed by a tractable process, eliminating the immortal link and improving equilibrium length shape. The primary author copy is [Hein.jmb.00.pdf](https://www.stats.ox.ac.uk/~hein/articles/Hein.jmb.00.pdf), DOI [10.1006/jmbi.2000.4061](https://doi.org/10.1006/jmbi.2000.4061).

The local catalog and prior-work audit were checked, followed by fresh GitHub all-state PR searches for `hein2000` and the exact question ID. They returned no prior work on this ID at the time of this packet. Existing Xue and Denton packets were preserved. The separately investigated Dask and Fan end-to-end routes were parked with their own blockers; no intermediate-certificate package was relabelled as a Hein solution.

The original question does not require a constant whole-sequence killing clock, local insertion within surviving lineages, reversibility, or an unbounded length state space. We retain the literal requirement that every birth is sampled from the process's own stationary word law. These distinctions determine both the construction and its limits.

## Prior theory and bounded novelty audit

Generic target-correcting regeneration is established prior work: Wang, Pollock, Roberts and Steinsaltz, *Regeneration-enriched Markov processes with application to Monte Carlo* (2021), [DOI](https://doi.org/10.1214/20-AAP1602), [arXiv manuscript](https://arxiv.org/abs/1910.05037), [institutional manuscript](https://wrap.warwick.ac.uk/id/eprint/189639/1/WRAP-Regeneration-enriched-Markov-processes-application-Monte-Carlo-23.pdf). The generic hazard formula is not claimed as new.

Targeted searches covered the original question, sequence birth/killing, sequence regeneration/resurrection, binomial equilibrium indel models and later regeneration work. They did not locate the present sharp finite-target rate fibre or exact ordered-word binomial kernel. The Poisson Indel Process uses individual character insertions and deletions and has a Poisson equilibrium length law. Its events differ from the whole-word deaths and stationary redraws proposed here. [Bouchard-Côté and Jordan (2013)](https://doi.org/10.1073/pnas.1220450110). The search was limited to directly related models and mechanisms.

Standard finite-state generator existence, stationarity, killed-chain backward equations and uniqueness are cited to Norris, *Markov Chains* (1997), Chapter 2, [DOI](https://doi.org/10.1017/CBO9780511810633). The novel finite model identities are supplied explicitly; no desired kernel or stationary eigenlaw is assumed in the Lean target premises.

## Decisive derivation

For deletion-only local length dynamics, stationarity with equilibrium redraw yields

`μ(n+1)p[n+1] − μn p[n] + κp[n] − p[n]q[n] = 0`.

A zero mass forces its successor to be zero. On positive support the hazard is unique once the mean rate `κ` is fixed. If the maximum positive-support length is `M`, its boundary equation forces `κ≥μM`; the same bound makes all lower rates nonnegative. Telescoping proves their mean equals `κ`. This settles the entire finite target class and gives a sharp universal rate bound rather than a single example.

The binomial ratio gives `q[n]=μ(L−n)/(1−p)` at the minimum `κ=μL`. Its killed generator has an affine diagonal, making each specified survivor subset have weight `C A^m D^(n−m)`. The concrete ordered-position sum is the ordinary subsequence DP. The full stationary word eigenlaw follows from summing both ancestral letters and lengths, using an explicitly proved binomial thinning identity. That eigenlaw and actual event-level checks distinguish the final result from an abstract regeneration interface.

The stationary length law is underdispersed and can peak far from zero. The necessary turnover is also restrictive: the expected local deletions per regeneration cycle are `μ Eη[N]/κ≤1`, equal to `p` for the optimal binomial family. The paper records this biological limitation rather than claiming a replacement for all TKF features.

## Routes considered and discarded

Constant-rate redraw from a different birth law can preserve prescribed nongeometric equilibria, but does not meet the literal equilibrium-birth requirement. Redraw from equilibrium with state-dependent killing does meet it, as known general regeneration theory predicts.

Unbounded negative-binomial and beta-negative-binomial families were considered. Some have nonnegative hazards, but the surviving-word kernels require extra uniformization or matrix-analysis work; a simple candidate also had broader relative variance than a geometric law. Those exploratory drafts are excluded. The finite binomial route gives a stronger peaked-length example and an exact practical word likelihood without an infinite-series truncation.

The primary model omits positive local insertion: in an unbounded positive per-residue birth process, a nontrivial finite target support would leak mass above its maximum. Capping those births would define a different model. No such extension is claimed here.

## Prospective common-ancestor two-tip extension — not formalized

The completed primary result is the oriented single-lineage kernel. Because the process is nonreversible, the correct two-tip joint law is

\[
J_{s,t}(x,y)=\sum_z\eta(z)K_s(z,x)K_t(z,y),
\]

not a use of the reversible pulley principle. The following algebraic route was derived and checked by the coordinating agent but deliberately left out of the paper's numbered results and Lean target list to avoid delaying the complete primary result.

Define

\[
T(x,y)=\sum_z\eta(z)S_s(z,x)S_t(z,y),\quad
U_x=\sum_z\eta(z)S_s(z,x)h_t(|z|),
\]

with `U_y` defined symmetrically and `V=Σ_z η(z)h_s(|z|)h_t(|z|)`. Expanding the two completed kernels gives

\[
J=T-\eta(y)U_x-\eta(x)U_y+\eta(x)\eta(y)(1+V).
\]

For a binomial ancestor, the two-branch no-rebirth term has a finite latent-slot generating construction. For each of `L` slots use emissions

\[
e_0=(1-p)+pD_sD_t,\quad e_x(b)=pA_sD_t\pi_b,
\quad e_y(c)=pD_sA_t\pi_c,
\]

\[
e_{xy}(b,c)=pA_sA_t H_{bc},\qquad
H_{bc}=\sum_a\pi_aP_s(a,b)P_t(a,c),
\]

then multiply the total by `C_s C_t`. These slots are an auxiliary finite expansion, not immortal biological sites. A DP indexed by slot and the two consumed prefix lengths uses the four emissions; it costs `O(L(|x|+1)(|y|+1))` time and `O((|x|+1)(|y|+1))` memory.

A stable rescaling distributes the global weight over slots. Let

\[
d_r=(1-p)(1-e^{-\mu pr/(1-p)})/p,\quad B=e^{-\mu(s+t)},
\quad E=e^{-\mu(s+t)/(1-p)}.
\]

The slot weights become `f00=(1−p)E+pB d_s d_t`, `fx(b)=pB d_t π_b`, `fy(c)=pB d_s π_c`, and `fxy(b,c)=pB H_bc`. If `n=|x|`,

\[
U_x={L\choose n}[pB(1+d_t)]^n[f_{00}+pB d_s]^{L-n}\pi(x),
\]

and `U_y` swaps the branches; `V=[f00+pB(d_s+d_t+1)]^L`. Thus all marginal terms are closed.

**Remaining work:** prove the literal common-ancestor word sum equals this slot experiment, formalize the four-emission DP and its marginal identities, and implement stable signed completion. These steps are not claimed completed, included among the 99 targets, or ready for an independent two-tip submission.

## Frozen deliverable boundary

The package includes the complete finite-target characterization, explicit binomial process, exact oriented word likelihood, kernel-checked Lean proofs and executable independent checks. Published finite-CTMC and renewal results supply the process interpretation. NanoDa replay is pending. The next useful extensions are the two-tip model above, supported empirical parameter choices, and other target families with equally explicit kernels.
