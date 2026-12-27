# An equilibrium word model with block indels, inversions and context-dependent rates

Thorne, Kishino and Felsenstein ask for a continuous-time model with block indels and inversions, and for regional and context-dependent rates. Their sequel permits indivisible multiletter fragments and regional variation. Miklós, Lunter and Holmes give an overlapping long-indel process with geometric length equilibrium. Hwang and Green give a position- and flank-dependent substitution model conditional on an alignment and assigned indel locations. The following construction gives a single continuous-time model on abstract words. [Thorne et al., pp. 115 and 124](https://doi.org/10.1007/BF02193625) · [TKF92](https://doi.org/10.1007/BF00163848) · [Miklós et al., pp. 530–531](https://doi.org/10.1093/molbev/msh043) · [Hwang and Green, Basic model](https://doi.org/10.1073/pnas.0404142101)

## Generator and equilibrium

Let $\mathcal A$ be a nonempty finite alphabet with a positive letter distribution $\pi$. Write $\pi^*(x)=\prod_i\pi(x_i)$. Fix $c\in(0,1)$ and let $Q$ be a letter substitution generator with $\pi(a)Q(a,b)=\pi(b)Q(b,a)$ for distinct letters. Let $(d_k)$ and $(v_k)$ for $k\ge1$ be summable, nonnegative sequences. Set $b_k=c^k d_k$. The state space is the set of finite words, including the empty word.

- At each boundary, insert a block of length $k$ at rate $b_k$ with letters drawn independently from $\pi$. At each available interval of length $k$, delete its block at rate $d_k$.
- At each interval of length $k$, reverse the symbol order and apply an involutive alphabet map to its letters, with base rate $v_k$. Ordinary reversal uses the identity alphabet map. If the alphabet involution preserves $\pi$, use the base rate directly. For general $\pi$, multiply it by $\min(1,\pi^*(y)/\pi^*(x))$ for the proposed change from $x$ to $y$.
- At position $i$, replace $a$ by $b$ at rate $Q(a,b)h(i)g(i,x,y)$. Here $h$ is positive and bounded, and $g$ is positive, bounded, and symmetric in the endpoints. For example, $h$ can distinguish coordinate regions and $g$ can distinguish an edge of the state graph when either endpoint has a specified local repeated or palindromic symbol pattern overlapping $i$.

The generator adds all placements yielding the same change and takes its diagonal as minus the total state-changing rate. An event that leaves every coordinate of the chosen state unchanged can be omitted.

Define $\rho(x)=(1-c)c^{|x|}\pi^*(x)$. Summation first over words of a fixed length and then over lengths gives total mass one. Inserting a particular block $w$ at a particular placement multiplies its word weight by $c^{|w|}\pi^*(w)$. The matched deletion has rate $d_{|w|}$, giving equal fluxes. The inversion map is involutive at each specified interval and preserves word weight when $\pi$ is invariant. With the acceptance factor, each directed inversion flux equals $v_k\min(\rho(x),\rho(y))$. For substitutions all unchanged sites contribute the same product of factors, and the remaining flux equality follows from letter balance and endpoint symmetry. Aggregating matched events gives $\rho(x)q(x,y)=\rho(y)q(y,x)$.

Taking $v_k=0$, $d_k=0$ for $k>1$, and $h=g=1$ gives TKF91 with insertion rate $cd_1$ per boundary and deletion rate $d_1$ per letter, when the letter generator is the TKF91 substitution generator. Taking all $d_k,v_k>0$ allows every finite block length. [Thorne et al., pp. 115–117](https://doi.org/10.1007/BF02193625) · [Miklós et al., Eqs. 5–8 and Long Indel Model](https://doi.org/10.1093/molbev/msh043)

## Nonexplosion and time reversibility

At length $n$ the total jump rate is bounded by $K(n+1)$ for a finite $K$. There are $n+1$ insertion boundaries, at most $n$ candidate intervals for each given length, and at most a fixed finite substitution rate per site. With $V(x)=|x|+1$, the positive drift satisfies $\mathcal LV(x)\le B V(x)$, where $B=\sum_{k\ge1} k b_k<\infty$ since $k c^k$ is bounded and $\sum_k d_k<\infty$.

For $|x|\le M$, stop at the first jump above length $M$, at time $\tau_M$. Before this exit, the rate and absolute first-moment contribution of jumps are bounded. In particular the overshoot has finite first moment by $B<\infty$. The stopped expectation inequality and Grönwall give

$$
\mathbb E_x[V(X_{t\wedge\tau_M})]\le V(x)e^{Bt},\qquad
\mathbb P_x(\tau_M\le t)\le \frac{V(x)e^{Bt}}{M+2}.
$$

Any explosion before time $t$ would have to exit each finite length set, since rates are bounded on each set. The exit bound excludes this. On a finite length set, keep original diagonal rates and restrict the generator to transitions within the set. This killed matrix satisfies the same detailed-balance identity. Its powers and exponential satisfy the corresponding flux equality by matrix multiplication, or by reversing retained jump paths. As $M$ increases, the killed transition probabilities converge to those of the nonexplosive process. The flux identity passes to the limit, and summing it over the initial word gives stationarity.

## Likelihood enclosure

Let $P_t^M$ be the killed transition matrix for lengths through $M$. It sums paths that stay in the set until time $t$. For an endpoint event $A$ and initial $x$ within that set,

$$
P_t^M(x,A)\le P_t(x,A)\le 1-P_t^M(x,A^c).
$$

The width is the missing row mass $\mathbb P_x(\tau_M\le t)$, where $A^c$ refers to the complement of the event in the full space and the killed kernel assigns zero mass outside its retained set. Multiplying the bounds by $\rho(x)$ gives an additive likelihood interval for the joint observation of $x$ and the endpoint event. The exit bound tends to zero as $M$ increases. For computable rates with computable tails, finite matrix exponential entries can be approximated to arbitrary accuracy. Direct word enumeration grows exponentially in $M$ for alphabets with at least two letters. [Munsky and Khammash, Theorems 2.1–2.2](https://doi.org/10.1063/1.2145882)

For rational geometric rates one can use rational uniformization. Choose $\Omega>0$ at least as large as the largest retained full exit rate. The matrix $A_M=I+Q_M/\Omega$ is substochastic. For $z=\Omega t$, the uniformization series uses weights $z^r/r!$ and divides by $e^z$. Let $D_N=\sum_{r=0}^N z^r/r!$. If $z<N+2$, then

$$
e^z \le U_N = D_N+\frac{z^{N+1}}{(N+1)!}\frac{1}{1-z/(N+2)} .
$$

The omitted positive terms are bounded by a geometric series because their successive ratios are at most $z/(N+2)$. Sum the retained event and complement masses for the first $N+1$ powers with their rational weights. Dividing each partial sum by $U_N$ gives a lower bound for its killed mass. The two lower bounds give a rational interval for the full event probability. The interval is valid for each cutoff and series order satisfying the bound.

## Marked endpoint events

To ask about correspondence to a specified initial word, give each original position a distinct tag and an orientation. An insertion gives the new letters a common unmarked tag. Deletions remove the corresponding tags, substitutions preserve them, and inversions reverse their order and flip the orientations of the original tags. Unmarked tags remain unmarked. A word-preserving inversion can still move tags or change orientations and must remain in the marked generator.

The rates depend on the visible word. Grouping states by their visible word therefore yields the same unmarked process. For a fixed initial tag set and length bound there are finitely many marked words, and projection uses the same exit event and exit bound driven by visible length. Sum over retained terminal tag states satisfying the desired correspondence. This gives directional marked likelihood intervals conditional on the initial word and tags and permits crossed correspondences after an inversion.
