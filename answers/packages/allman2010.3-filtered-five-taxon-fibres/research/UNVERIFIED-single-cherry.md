# UNVERIFIED: the exactly-one-equal-cherry locus

This is a research checkpoint, **not a theorem of the paper, not a Lean-verified
result, and not part of the Palomar Challenge**. The algebra below needs independent
checking and a full formal proof before it may change the question's status.

## Candidate classification

Let `a=b=x` and `d≠e`, with every edge fidelity in `(0,1)`. Put

\[
K=1+x^2-xu(c+1/c).
\]

The candidate claim is that the numerical parameters are identifiable in the full
known-tree interior model when `K≠0`, and have a one-dimensional observational fibre
when `K=0`. The right-equal-cherry statement should follow by reflection. Together
with the paper's both-equal classification, this would settle the entire positive-fidelity exceptional
union in `allman2010.3`.

## Six model coordinates

Use

\[
X=x^2,\quad Y=de,\quad A=xuc,\quad B=dcv,\quad E=ecv,\quad L=xu/c.
\]

The proposed physical domain is

\[
0<X,Y<1,\quad A,B,E,L>0,\quad A<L,\quad AL<X,
\quad YB<E,\quad YE<B,\quad BEL<YA.
\]

With `k=√(AL)`, a proposed inverse is

\[
x=\sqrt X,\quad c=A/k,\quad u=k/x,\quad
d=\sqrt{YB/E},\quad e=Y/d,\quad v=B/(dc).
\]

## Proposed pruning table

Each entry below is `32Pij`. The repeated classes are forced only by `a=b`.

\[
\begin{aligned}
F_{12}&=(1+X)(1+Y)-2L(B+E)-2A(1+Y)+(1+X)(B+E),\\
F_{45}&=(1+X)(1+Y)-2L(B+E)+2A(1+Y)-(1+X)(B+E),\\
F_{13}=F_{23}&=(1-X)(1+Y-B-E),\\
F_{14}=F_{24}&=(1-X)(1-Y-B+E),\\
F_{15}=F_{25}&=(1-X)(1-Y+B-E),\\
F_{34}&=(1+X)(1-Y+B-E)-2A(1-Y)-2L(B-E),\\
F_{35}&=(1+X)(1-Y-B+E)-2A(1-Y)+2L(B-E).
\end{aligned}
\]

The paper already proves the general asymmetry identity whose vanishing forces
`a=b` from the exchange symmetry of the observations. For this extension, that
argument would need to be separated into a left-only symmetry theorem.

## Proposed reconstruction

Set `W=(F14+F15)/2=(1-X)(1-Y)` and define observable ratios

\[
R=F_{13}/W,\quad S=(F_{34}+F_{35})/(2W),\quad
\delta=(F_{15}-F_{14})/(2W),
\]

\[
J=(F_{34}-F_{35})/(2W),\quad
D=(F_{12}-F_{45})/(2W),\quad H=(F_{12}+F_{45})/(2W).
\]

Strict positivity should give `R,S>0`; `d≠e` should be equivalent to `δ≠0`.
Put

\[
U=(1+X)/(1-X),\quad V=(1+Y)/(1-Y),\quad Z=J/\delta.
\]

The identities to verify are

\[
Z=U-2L/(1-X),\qquad D=SV-RU,\qquad
H=RU+ZV-ZR.
\]

Therefore, if `S+Z≠0`,

\[
V=(H+D+ZR)/(S+Z),\qquad U=(SV-D)/R,
\]

followed by

\[
X=(U-1)/(U+1),\quad Y=(V-1)/(V+1),
\]

\[
A=(U-S)/(U+1),\quad L=(U-Z)/(U+1),
\]

\[
B=(V-R+\delta)/(V+1),\quad E=(V-R-\delta)/(V+1).
\]

The exceptional denominator is

\[
S+Z=\frac{2(1+X-A-L)}{1-X}
=\frac{2K}{1-X}.
\]

## Proposed singular fibre

When `K=0`, the data should satisfy

\[
J=-S\delta,\qquad H=RS-D.
\]

For a free `t`, put `w=(D+Rt)/S` and use

\[
X=(t-1)/(t+1),\quad Y=(w-1)/(w+1),
\]

\[
A=(t-S)/(t+1),\quad L=(t+S)/(t+1),
\]

\[
B=(w-R+\delta)/(w+1),\quad E=(w-R-\delta)/(w+1).
\]

The candidate construction has the original six observed ratios for every
admissible `t`. A continuity argument with the strict physical inequalities would
produce an interval of realizations, as in the both-equal case. All of this remains
to be proved and checked against the original Markov sum. No original-problem closure
is claimed from this note.
