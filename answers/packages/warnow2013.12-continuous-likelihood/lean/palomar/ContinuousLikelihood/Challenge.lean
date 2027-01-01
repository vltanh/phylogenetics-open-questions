module

public import Mathlib

@[expose] public noncomputable section

open scoped BigOperators

namespace ContinuousLikelihood


abbrev Law (Ω : Type*) := Ω → ℝ

def ProbabilityLaw {Ω : Type*} [Fintype Ω] (p : Law Ω) : Prop :=
  (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

def tv {Ω : Type*} [Fintype Ω] (p q : Law Ω) : ℝ :=
  (∑ x, |p x - q x|) / 2

def affinity {Ω : Type*} [Fintype Ω] (p q : Law Ω) : ℝ :=
  ∑ x, Real.sqrt (p x * q x)

def roundRow {r : ℕ} (m : ℕ) (p : Law (Fin r)) : Law (Fin r) :=
  fun i => ((⌈(m : ℝ) * p i⌉ : ℤ) : ℝ) / ∑ j, ((⌈(m : ℝ) * p j⌉ : ℤ) : ℝ)

def likelihood {Ω : Type*} {k : ℕ} (p : Law Ω) (x : Fin k → Ω) : ℝ :=
  ∏ i, p (x i)

def independentMass {Ω : Type*} [Fintype Ω] {k : ℕ} (p : Law Ω)
    (E : Set (Fin k → Ω)) : ℝ := by
  classical
  exact ∑ x ∈ Finset.univ.filter (fun x => x ∈ E), likelihood p x

def CompetitiveSup {Ω : Type*} {k : ℕ} (p : Law Ω) (wrong : Set (Law Ω))
    (b : ℝ) : Set (Fin k → Ω) :=
  {x | wrong.Nonempty ∧ Real.exp (-(k : ℝ) * b) * likelihood p x ≤
    sSup (Set.range fun q : wrong => likelihood q.1 x)}

def Envelope {Ω : Type*} (c : ℝ) (wrong : Set (Law Ω))
    (grid : Finset (Law Ω)) : Prop :=
  ∀ q ∈ wrong, ∃ q' ∈ grid, ∀ x, q x ≤ Real.exp c * q' x

def ProbabilityMatrix {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) : Prop :=
  (∀ i j, 0 ≤ A i j) ∧ ∑ i, ∑ j, A i j = 1

end ContinuousLikelihood

namespace ContinuousLikelihood

open Classical

variable {n r j k : ℕ} {ι : Type} {Ω : Type}

abbrev Pattern (n r : ℕ) := Fin n → Fin r
abbrev Draws (j r : ℕ) := Fin j → Fin r
abbrev Rows (j r : ℕ) := Fin j → Law (Fin r)
abbrev Side (n : ℕ) := Set (Fin n)
abbrev Sides (n : ℕ) := Set (Side n)
abbrev Link (n : ℕ) := Fin n → Fin n → Prop

def stochastic (u : Rows j r) : Prop :=
  ∀ i, ProbabilityLaw (u i)

def output [DecidableEq Ω] (d : Draws j r → Ω) (u : Rows j r) : Law Ω :=
  fun x => ∑ z, if d z = x then ∏ i, u i (z i) else 0

def family [DecidableEq Ω] (d : ι → Draws j r → Ω) (bad : ι → Prop) : Set (Law Ω) :=
  {q | ∃ t, bad t ∧ ∃ u, stochastic u ∧ q = output (d t) u}

def scale (j r m : ℕ) : ℝ := (j : ℝ) * r / m

def budget (c j r m : ℕ) : ℕ := c * (m + 1) ^ (j * r)

def compatible (S : Sides n) : Prop :=
  (∀ A ∈ S, Aᶜ ∈ S) ∧
  ∀ A ∈ S, ∀ B ∈ S, (A ∩ B).Nonempty → (Aᶜ ∩ Bᶜ).Nonempty → A ⊆ B ∨ B ⊆ A

def linked (A : Side n) (E : Link n) : Prop :=
  ∀ B : Side n, (A ∩ B).Nonempty → ¬ A ⊆ B →
    ∃ x ∈ A, ∃ y ∈ A, x ∈ B ∧ y ∉ B ∧ E x y

def displays (S : Sides n) (a b c d : Fin n) : Prop :=
  ∃ A ∈ S, a ∈ A ∧ b ∈ A ∧ c ∉ A ∧ d ∉ A

abbrev Table (r : ℕ) := Matrix (Fin r) (Fin r) ℝ

def joint (p : Law (Pattern n r)) (a b : Fin n) : Table r :=
  fun i l => ∑ x, if x a = i ∧ x b = l then p x else 0

def mag (p : Law (Pattern n r)) (a b : Fin n) : ℝ :=
  |(joint p a b).det|

def crosses (p : Law (Pattern n r)) (a b c d : Fin n) : Prop :=
  ∃ X Y Z W M : Table r,
    joint p a b = X * M * Y ∧ joint p c d = Z * M * W ∧
    joint p a d = X * M * W ∧ joint p c b = Z * M * Y

def quartetLaw (S : Sides n) (p : Law (Pattern n r)) : Prop :=
  ∀ a b c d, a ≠ b → c ≠ d → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
    ¬ displays S a b c d → crosses p a b c d ∨ crosses p a b d c

def arms (p : Law (Pattern n r)) (s u : ℝ) (a b c d : Fin n) : Prop :=
  ∃ A B C D : ℝ, s ≤ A ∧ s ≤ B ∧ s ≤ C ∧ s ≤ D ∧
    mag p a b = A * B ∧ mag p c d = C * D ∧
    mag p a c ≤ u * (A * C) ∧ mag p a d ≤ u * (A * D) ∧
    mag p b c ≤ u * (B * C) ∧ mag p b d ≤ u * (B * D)

def shortPairs (p : Law (Pattern n r)) (s u : ℝ) (A : Side n) : Prop :=
  ∃ E F : Link n, linked A E ∧ linked Aᶜ F ∧
    ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ Aᶜ, ∀ d ∈ Aᶜ,
      a ≠ b → c ≠ d → E a b → F c d → arms p s u a b c d

def internal (A : Side n) : Prop :=
  (∃ a ∈ A, ∃ b ∈ A, a ≠ b) ∧ (∃ c ∈ Aᶜ, ∃ d ∈ Aᶜ, c ≠ d)

def gap (s u : ℝ) := s ^ 2 * (1 - u) / 4

def score (M : Set (Law Ω)) (x : Fin k → Ω) : ℝ :=
  sSup (Set.range fun q : M => likelihood q.1 x)

def pool (L : ι → Set (Law Ω)) : Set (Law Ω) := {q | ∃ t, q ∈ L t}

def near (L : ι → Set (Law Ω)) (W : ℝ) (x : Fin k → Ω) (t : ι) : Prop :=
  (L t).Nonempty ∧ Real.exp (-W) * score (pool L) x ≤ score (L t) x

def accepted (L : ι → Set (Law Ω)) (T : ι → Sides n) (W : ℝ) (x : Fin k → Ω) : Sides n :=
  {A | ∀ t, near L W x t → A ∈ T t}

def failure (L : ι → Set (Law Ω)) (T : ι → Sides n) (t₀ : ι) (R : Sides n)
    (W : ℝ) (k : ℕ) : Set (Fin k → Ω) :=
  {x | ¬ near L W x t₀ ∨ ¬ R ⊆ accepted L T W x}

end ContinuousLikelihood

namespace ContinuousLikelihood

def tally {Ω : Type} [DecidableEq Ω] {k : ℕ} (x : Fin k → Ω) (y : Ω) : ℝ :=
  ∑ i, if x i = y then (1 : ℝ) else 0

def residual {Ω : Type} [Fintype Ω] [DecidableEq Ω] {k : ℕ}
    (q : Law Ω) (x : Fin k → Ω) : ℝ :=
  ∑ y, (tally x y - k * q y) ^ 2 / q y

end ContinuousLikelihood

open ContinuousLikelihood

namespace ContinuousLikelihoodChallenge

theorem rounded_row_dominates (r m : ℕ) (hm : 0 < m) (p : Law (Fin r))
    (hp : ProbabilityLaw p) :
    ProbabilityLaw (roundRow m p) ∧
      ∀ i, p i ≤ (1 + (r : ℝ) / m) * roundRow m p i := by
  sorry

theorem likelihood_factors_dominate {H : Type*} [Fintype H] {k : ℕ}
    (f g : H → Fin k → ℝ) (c : ℝ) (positive : ∀ h i, 0 ≤ f h i)
    (dom : ∀ h i, f h i ≤ c * g h i) :
    (∑ h, ∏ i, f h i) ≤ c ^ k * ∑ h, ∏ i, g h i := by
  sorry

theorem affinity_deficit {Ω : Type*} [Fintype Ω] (p q : Law Ω)
    (hp : ProbabilityLaw p) (hq : ProbabilityLaw q) :
    affinity p q ≤ 1 + (-tv p q ^ 2 / 2) := by
  sorry

theorem affinity_upper_bound {Ω : Type*} [Fintype Ω] (p q : Law Ω)
    (hp : ProbabilityLaw p) (hq : ProbabilityLaw q) :
    affinity p q ≤ Real.exp (-tv p q ^ 2 / 2) := by
  sorry

theorem probability_determinant_lipschitz (r : ℕ) (A B : Matrix (Fin r) (Fin r) ℝ)
    (hA : ProbabilityMatrix A) (hB : ProbabilityMatrix B) :
    |A.det - B.det| ≤ ∑ i, ∑ j, |A i j - B i j| := by
  sorry

theorem continuous_likelihood_supremum_union_bound {Ω : Type*} [Fintype Ω] {k : ℕ}
    (p : Law Ω) (wrong : Set (Law Ω)) (grid : Finset (Law Ω))
    (δ b c : ℝ) (hp : ProbabilityLaw p) (hδ : 0 ≤ δ)
    (hwrong : ∀ q ∈ wrong, ProbabilityLaw q)
    (hgrid : ∀ q ∈ grid, ProbabilityLaw q ∧ δ ≤ tv p q)
    (hcover : Envelope c wrong grid) (hpenalty : b + c ≤ δ ^ 2 / 2) :
    independentMass (k := k) p (CompetitiveSup p wrong b) ≤
      (grid.card : ℝ) * Real.exp (-(k : ℝ) * δ ^ 2 / 4) := by
  sorry

theorem linked_split {n : ℕ} (T : Sides n) (A : Side n) (E F : Link n)
    (hT : compatible T) (hi : internal A) (hE : linked A E) (hF : linked Aᶜ F)
    (hall : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ Aᶜ, ∀ d ∈ Aᶜ, a ≠ b → c ≠ d →
      E a b → F c d → displays T a b c d) :
    A ∈ T := by
  sorry

theorem pair_perturbation {n r : ℕ} (p q : Law (Pattern n r))
    (hp : ProbabilityLaw p) (hq : ProbabilityLaw q) (a b : Fin n) :
    |mag p a b - mag q a b| ≤ 2 * tv p q := by
  sorry

theorem cross_identity {n r : ℕ} (q : Law (Pattern n r)) (a b c d : Fin n)
    (hc : crosses q a b c d) :
    mag q a b * mag q c d = mag q a d * mag q c b := by
  sorry

theorem quartet_separation {n r : ℕ} (p q : Law (Pattern n r)) (s u : ℝ)
    (hp : ProbabilityLaw p) (hq : ProbabilityLaw q) (hs : 0 < s) (hu : 0 ≤ u) (hu1 : u < 1)
    (a b c d : Fin n) (ht : arms p s u a b c d)
    (hqf : crosses q a b c d ∨ crosses q a b d c) :
    gap s u ≤ tv p q := by
  sorry

theorem output_probability {Ω : Type} [Fintype Ω] [DecidableEq Ω] {j r : ℕ}
    (d : Draws j r → Ω) (u : Rows j r) (hu : stochastic u) :
    ProbabilityLaw (output d u) := by
  sorry

theorem grid_envelope {Ω ι : Type} [Fintype Ω] [DecidableEq Ω] [Fintype ι] {j r : ℕ}
    (d : ι → Draws j r → Ω) (bad : ι → Prop) (m : ℕ) (hm : 0 < m) :
    ∃ G : Finset (Law Ω), (∀ q ∈ G, q ∈ family d bad) ∧
      G.card ≤ budget (Fintype.card ι) j r m ∧ Envelope (scale j r m) (family d bad) G := by
  sorry

theorem split_separation {n r : ℕ} (p q : Law (Pattern n r)) (s u : ℝ) (A : Side n)
    (T : Sides n) (hp : ProbabilityLaw p) (hq : ProbabilityLaw q)
    (hs : 0 < s) (hu : 0 ≤ u) (hu1 : u < 1)
    (hi : internal A) (hw : shortPairs p s u A)
    (hT : compatible T) (hQ : quartetLaw T q) (hmiss : A ∉ T) : gap s u ≤ tv p q := by
  sorry

theorem upper_tail {Ω : Type} [Fintype Ω] {k : ℕ}
    (p : Law Ω) (M : Set (Law Ω)) (G : Finset (Law Ω)) (c W : ℝ)
    (hm : ∀ q ∈ M, ProbabilityLaw q)
    (hg : ∀ q ∈ G, ProbabilityLaw q) (hc : Envelope c M G) :
    independentMass (k := k) p {x | Real.exp W * likelihood p x < score M x} ≤
      (G.card : ℝ) * Real.exp (k * c - W) := by
  sorry

theorem continuous_recovery {ι : Type} [Fintype ι] {n j r k : ℕ}
    (p : Law (Pattern n r)) (d : ι → Draws j r → Pattern n r)
    (T : ι → Sides n) (R : Sides n) (s u b : ℝ) (m : ℕ)
    (hp : ProbabilityLaw p) (hs : 0 < s) (hu : 0 ≤ u) (hu1 : u < 1)
    (hR : ∀ A ∈ R, internal A ∧ shortPairs p s u A)
    (hT : ∀ t, compatible (T t))
    (hQ : ∀ t v, stochastic v → quartetLaw (T t) (output (d t) v))
    (hm : 0 < m) (hb : b + scale j r m ≤ gap s u ^ 2 / 2) :
    independentMass (k := k) p (CompetitiveSup p (family d (fun t => ¬ R ⊆ T t)) b) ≤
      (budget (Fintype.card ι) j r m : ℝ) * Real.exp (-(k : ℝ) * gap s u ^ 2 / 4) := by
  sorry

theorem reliable_consensus {ι : Type} [Fintype ι] {n j r k : ℕ}
    (p : Law (Pattern n r)) (d : ι → Draws j r → Pattern n r)
    (T : ι → Sides n) (L : ι → Set (Law (Pattern n r))) (t₀ : ι)
    (R : Sides n) (s u W : ℝ) (m : ℕ)
    (hp : ProbabilityLaw p) (hs : 0 < s) (hu : 0 ≤ u) (hu1 : u < 1)
    (hR : ∀ A ∈ R, internal A ∧ shortPairs p s u A)
    (hT : ∀ t, compatible (T t))
    (hQ : ∀ t v, stochastic v → quartetLaw (T t) (output (d t) v))
    (hfit : ∀ t, ∀ q ∈ L t, ∃ v, stochastic v ∧ q = output (d t) v)
    (htrue : p ∈ L t₀) (hm : 0 < m) (hk : 0 < k)
    (hW : W / k + scale j r m ≤ gap s u ^ 2 / 2) :
    independentMass p (failure L T t₀ R W k) ≤
      (budget (Fintype.card ι) j r m : ℝ) *
        (Real.exp (-(k : ℝ) * gap s u ^ 2 / 4) + Real.exp (k * scale j r m - W)) := by
  sorry

theorem residual_mass {Ω : Type} [Fintype Ω] [DecidableEq Ω] {k : ℕ} (q : Law Ω)
    (hq : ProbabilityLaw q) (hpos : ∀ y, 0 < q y) (hk : 0 < k) :
    1 / 2 ≤ independentMass (k := k) q
      {x | residual q x ≤ 2 * k * (Fintype.card Ω : ℝ)} := by
  sorry

theorem residual_ratio {Ω : Type} [Fintype Ω] [DecidableEq Ω] {k : ℕ} (q z : Law Ω)
    (hq : ProbabilityLaw q) (hz : ProbabilityLaw z) (hpos : ∀ y, 0 < q y)
    (hk : 0 < k) (x : Fin k → Ω) :
    likelihood z x ≤ Real.exp (2 * residual q x / k - k * tv q z ^ 2 / 2) * likelihood q x := by
  sorry

theorem transfer_event {Ω : Type} [Fintype Ω] {k : ℕ} (p q : Law Ω)
    (hp : ∀ y, 0 < p y) (C : ℝ) (hk : 0 < k)
    (hchi : ∑ y, q y ^ 2 / p y ≤ 1 + C / k)
    (E : Set (Fin k → Ω)) (he : 1 / 2 ≤ independentMass q E) :
    Real.exp (-C) / 4 ≤ independentMass p E := by
  sorry

theorem local_alternative {Ω : Type} [Fintype Ω] [DecidableEq Ω] {k : ℕ}
    (p q : Law Ω) (M : Set (Law Ω)) (C W : ℝ) (hk : 0 < k)
    (hp : ∀ y, 0 < p y) (hq : ProbabilityLaw q) (hpos : ∀ y, 0 < q y)
    (hchi : ∑ y, q y ^ 2 / p y ≤ 1 + C / k)
    (hm : ∀ z ∈ M, ProbabilityLaw z ∧
      8 * (Fintype.card Ω : ℝ) + 2 * W + 2 ≤ k * tv q z ^ 2) :
    Real.exp (-C) / 4 ≤ independentMass (k := k) p
      {x | Real.exp W * score M x < likelihood q x} := by
  sorry

end ContinuousLikelihoodChallenge
