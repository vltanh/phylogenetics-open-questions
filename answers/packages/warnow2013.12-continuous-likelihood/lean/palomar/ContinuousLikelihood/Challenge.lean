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

variable {n r : ℕ}

inductive Clade (p : Law (Pattern n r)) (v l : ℝ) : Side n → (Fin n → ℝ) → Prop
  | leaf (i : Fin n) (w : Fin n → ℝ) (bound : v ≤ w i) : Clade p v l {i} w
  | join {A B : Side n} {a b w : Fin n → ℝ}
      (left : Clade p v l A a) (right : Clade p v l B b) (apart : Disjoint A B)
      (edgeA : ∀ i ∈ A, l * a i ≤ w i ∧ w i ≤ a i)
      (edgeB : ∀ i ∈ B, l * b i ≤ w i ∧ w i ≤ b i)
      (fork : ∀ i ∈ A, ∀ j ∈ B, mag p i j = w i * w j) :
      Clade p v l (A ∪ B) w

def closePair (p : Law (Pattern n r)) (s : ℝ) (w : Fin n → ℝ) : Link n :=
  fun i j => ∃ x y : ℝ, s ≤ x ∧ s ≤ y ∧ 0 ≤ w i ∧ 0 ≤ w j ∧
    w i ≤ x ∧ w j ≤ y ∧ mag p i j = x * y

end ContinuousLikelihood

open ContinuousLikelihood

namespace ContinuousLikelihoodChallenge

theorem linked_split {n : ℕ} (T : Sides n) (A : Side n) (E F : Link n)
    (hT : compatible T) (hi : internal A) (hE : linked A E) (hF : linked Aᶜ F)
    (hall : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ Aᶜ, ∀ d ∈ Aᶜ, a ≠ b → c ≠ d →
      E a b → F c d → displays T a b c d) :
    A ∈ T := by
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

theorem local_alternative {Ω : Type} [Fintype Ω] [DecidableEq Ω] {k : ℕ}
    (p q : Law Ω) (M : Set (Law Ω)) (C W : ℝ) (hk : 0 < k)
    (hp : ∀ y, 0 < p y) (hq : ProbabilityLaw q) (hpos : ∀ y, 0 < q y)
    (hchi : ∑ y, q y ^ 2 / p y ≤ 1 + C / k)
    (hm : ∀ z ∈ M, ProbabilityLaw z ∧
      8 * (Fintype.card Ω : ℝ) + 2 * W + 2 ≤ k * tv q z ^ 2) :
    Real.exp (-C) / 4 ≤ independentMass (k := k) p
      {x | Real.exp W * score M x < likelihood q x} := by
  sorry

theorem mixture_obstruction {Ω : Type} [Fintype Ω] [DecidableEq Ω] {k : ℕ}
    (p v : Law Ω) (M : Set (Law Ω)) (z a W : ℝ) (hk : 0 < k)
    (hp : ProbabilityLaw p) (hv : ProbabilityLaw v) (hpos : ∀ y, 0 < p y)
    (hz : 0 ≤ z) (hz' : z < 1) (ha : 0 ≤ a)
    (hsize : 8 * (Fintype.card Ω : ℝ) + 2 * W + 2 ≤ k * (a * z) ^ 2)
    (hm : ∀ r ∈ M, ProbabilityLaw r ∧
      a * z ≤ tv (fun y => (1 - z) * p y + z * v y) r) :
    Real.exp (-(k * z ^ 2 * ∑ y, (v y - p y) ^ 2 / p y)) / 4 ≤
      independentMass (k := k) p {x | Real.exp W * score M x <
        likelihood (fun y => (1 - z) * p y + z * v y) x} := by
  sorry

theorem polynomial_consensus {ι : Type} [Fintype ι] {n j r k : ℕ}
    (p : Law (Pattern n r)) (d : ι → Draws j r → Pattern n r)
    (T : ι → Sides n) (L : ι → Set (Law (Pattern n r))) (t₀ : ι)
    (R : Sides n) (s u U : ℝ)
    (hp : ProbabilityLaw p) (hs : 0 < s) (hu : 0 ≤ u) (hu1 : u < 1)
    (hR : ∀ A ∈ R, internal A ∧ shortPairs p s u A)
    (hT : ∀ t, compatible (T t))
    (hQ : ∀ t v, stochastic v → quartetLaw (T t) (output (d t) v))
    (hfit : ∀ t, ∀ q ∈ L t, ∃ v, stochastic v ∧ q = output (d t) v)
    (htrue : p ∈ L t₀) (hk : 0 < k)
    (h1 : 1 ≤ U) (haU : Real.log (Fintype.card ι) ≤ U) (hd : (j : ℝ) * r ≤ U)
    (hδ : 1 ≤ U * gap s u ^ 2) (hkU : (32 * U ^ 2) ^ 2 ≤ k) :
    let N := (budget (Fintype.card ι) j r k : ℝ)
    let W := (j : ℝ) * r + Real.log (k * N)
    independentMass p (failure L T t₀ R W k) ≤ 2 / k := by
  sorry

theorem representative {n r : ℕ} (p : Law (Pattern n r)) (v l : ℝ)
    (A : Side n) (w : Fin n → ℝ) (hc : Clade p v l A w)
    (hv : 0 < v) (hl : 0 < l) (h1 : l ≤ 1) (d : ℕ) (hd : A.ncard < 2 ^ (d + 1)) :
    ∃ i ∈ A, v * l ^ d ≤ w i := by
  sorry

theorem clade_links {n r : ℕ} (p : Law (Pattern n r)) (v l : ℝ)
    (A : Side n) (w : Fin n → ℝ) (hc : Clade p v l A w)
    (hv : 0 < v) (hl : 0 < l) (h1 : l ≤ 1) (d : ℕ) (hd : n < 2 ^ (d + 1)) :
    linked A (closePair p (v * l ^ (d + 1)) w) := by
  sorry

theorem edge_links {n r : ℕ} (p : Law (Pattern n r)) (v l u : ℝ)
    (A : Side n) (w z : Fin n → ℝ) (ha : Clade p v l A w) (hb : Clade p v l Aᶜ z)
    (hv : 0 < v) (hl : 0 < l) (h1 : l ≤ 1) (hu : 0 ≤ u)
    (d : ℕ) (hd : n < 2 ^ (d + 1))
    (hcut : ∀ i ∈ A, ∀ j ∈ Aᶜ, mag p i j ≤ u * (w i * z j)) :
    shortPairs p (v * l ^ (d + 1)) u A := by
  sorry

theorem protected_edges {ι : Type} [Fintype ι] {n j r k : ℕ}
    (p : Law (Pattern n r)) (d : ι → Draws j r → Pattern n r)
    (T : ι → Sides n) (L : ι → Set (Law (Pattern n r))) (t₀ : ι)
    (R : Sides n) (v l u U : ℝ) (h : ℕ) (hn : n < 2 ^ (h + 1))
    (hp : ProbabilityLaw p) (hv : 0 < v) (hl : 0 < l) (hl1 : l ≤ 1)
    (hu : 0 ≤ u) (hu1 : u < 1)
    (hR : ∀ A ∈ R, internal A ∧ ∃ w z, Clade p v l A w ∧ Clade p v l Aᶜ z ∧
      ∀ a ∈ A, ∀ b ∈ Aᶜ, mag p a b ≤ u * (w a * z b))
    (hT : ∀ t, compatible (T t))
    (hQ : ∀ t x, stochastic x → quartetLaw (T t) (output (d t) x))
    (hfit : ∀ t, ∀ q ∈ L t, ∃ x, stochastic x ∧ q = output (d t) x)
    (htrue : p ∈ L t₀) (hk : 0 < k)
    (h1 : 1 ≤ U) (haU : Real.log (Fintype.card ι) ≤ U) (hd : (j : ℝ) * r ≤ U)
    (hδ : 1 ≤ U * gap (v * l ^ (h + 1)) u ^ 2) (hkU : (32 * U ^ 2) ^ 2 ≤ k) :
    let N := (budget (Fintype.card ι) j r k : ℝ)
    let W := (j : ℝ) * r + Real.log (k * N)
    independentMass p (failure L T t₀ R W k) ≤ 2 / k := by
  sorry

theorem fixed_size_fit {Ω : Type} [Fintype Ω] [DecidableEq Ω] {k : ℕ}
    (q : Law Ω) (M : Set (Law Ω)) (W : ℝ) (hk : 0 < k) (hW : 0 < W)
    (hq : ProbabilityLaw q) (hpos : ∀ y, 0 < q y) (hm : ∀ z ∈ M, ProbabilityLaw z)
    (hne : M.Nonempty) :
    independentMass (k := k) q {x | Real.exp W * likelihood q x < score M x} ≤
      2 * (Fintype.card Ω : ℝ) / W := by
  sorry

end ContinuousLikelihoodChallenge
