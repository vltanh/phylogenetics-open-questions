module
public import Mathlib

@[expose] public noncomputable section
namespace LogDetRate
open scoped BigOperators

variable {E : Type} [Fintype E]
def score (c x : E → ℝ) : ℝ := ∑ e, c e * x e
def size (c : E → ℝ) : ℝ := ∑ e, |c e|

/-- The current NJ distances are linear forms in the original unordered pair distances. -/
def njScore {V : Type} [Fintype V] (d : V → V → E → ℝ) (i j : V) (e : E) : ℝ :=
  (Fintype.card V - 2 : ℝ) * d i j e - ∑ k, d i k e - ∑ k, d j k e
def reduced {V : Type} (d : V → V → E → ℝ) (i j k : V) (e : E) : ℝ :=
  (d i k e + d j k e - d i j e)/2

/-- Each guard is a competitor score minus the score of the chosen pair.
Identical forms are removed after retaining their first representative. -/
def follows {S : Type} (c : S → E → ℝ) (x : E → ℝ) : Prop := ∀ s, 0 < score (c s) x

def rawLogDet (z : ℝ) : ℝ := -Real.log z

def typeMass {A : Type} [Fintype A] (p : A → ℝ) (c : A → ℕ) : ℝ :=
  Nat.multinomial Finset.univ c * ∏ i, (p i)^(c i)
def empirical {A : Type} (n : ℕ) (c : A → ℕ) (i : A) : ℝ := (c i : ℝ) / n
def typeRatio {A : Type} [Fintype A] (p : A → ℝ) (n : ℕ) (c : A → ℕ) : ℝ :=
  ∏ i, (p i / empirical n c i)^(c i)

def joint {A : Type} [Fintype A] {k : ℕ} (x y : A → Fin k) (p : A → ℝ) :
    Matrix (Fin k) (Fin k) ℝ := fun i j => ∑ a, if x a = i ∧ y a = j then p a else 0

def adjusted (n k : ℕ) (z : ℝ) : ℝ := (n : ℝ)^k / (n.descFactorial k : ℝ) * z

def signedKernel {k : ℕ} (x y : Fin k → Fin k) : ℝ :=
  (Matrix.of (fun a b => if x b = a then (1 : ℝ) else 0)).det *
  (Matrix.of (fun a b => if y b = a then (1 : ℝ) else 0)).det

def sampleTable {n k : ℕ} (x y : Fin n → Fin k) : Matrix (Fin k) (Fin k) ℝ :=
  fun a b => (∑ s, if x s = a ∧ y s = b then (1 : ℝ) else 0) / n

def injectiveAverage (n k : ℕ) (f : (Fin k → Fin n) → ℝ) : ℝ :=
  (∑ e : Fin k ↪ Fin n, f e) / (n.descFactorial k : ℝ)

def massOf {A : Type} [Fintype A] [DecidableEq A] (n : ℕ) (p : A → ℝ)
    (event : (A → ℕ) → Prop) : ℝ := by
  classical
  exact ∑ c ∈ (Finset.piAntidiag Finset.univ n).filter event, typeMass p c

abbrev Quartet := Fin 2 × Fin 2 × Fin 2 × Fin 2
def coord (i : Fin 4) (v : Quartet) : Fin 2 := ![v.1,v.2.1,v.2.2.1,v.2.2.2] i
def baseline (b : ℝ) (v : Quartet) : ℝ := (1-b)/16 +
  (if v.1=v.2.1 ∧ v.2.1=v.2.2.1 ∧ v.2.2.1=v.2.2.2 then b/2 else 0)
def sameSide (swap : Bool) (i j : Fin 4) : Bool :=
  if swap then (i.val%2 == j.val%2) else (i.val/2 == j.val/2)
def quartetLaw (swap : Bool) (b η : ℝ) (v : Quartet) : ℝ :=
  (1-η)*baseline b v + η*(if swap then
    (if v.1=v.2.2.1 ∧ v.2.1=v.2.2.2 then 1/4 else 0)
    else (if v.1=v.2.1 ∧ v.2.2.1=v.2.2.2 then 1/4 else 0))

end LogDetRate

namespace LogDetRateChallenge
open LogDetRate
open scoped BigOperators
variable {A E : Type} [Fintype A] [Fintype E]

theorem score_nj {V : Type} [Fintype V] (d : V → V → E → ℝ) (i j : V) (x : E → ℝ) :
    score (njScore d i j) x = (Fintype.card V - 2 : ℝ)*score (d i j) x -
      ∑ k, score (d i k) x - ∑ k, score (d j k) x := by
  sorry

theorem score_reduced {V : Type} (d : V → V → E → ℝ) (i j k : V) (x : E → ℝ) :
    score (reduced d i j k) x = (score (d i k) x + score (d j k) x - score (d i j) x)/2 := by
  sorry

theorem radius_iff {S : Type} (c : S → E → ℝ) (x : E → ℝ) (r : ℝ) (hr : 0 ≤ r) :
    (∀ y : E → ℝ, (∀ e, |y e - x e| ≤ r) → follows c y) ↔
      ∀ s, r * size (c s) < score (c s) x := by
  sorry

theorem nj_pendant {V : Type} [Fintype V] [DecidableEq V] (d : V → V → ℝ) (u : V → ℝ)
    (i j : V) (hij : i ≠ j) :
    let h := fun i j => if i=j then (0 : ℝ) else u i + u j
    (Fintype.card V - 2 : ℝ)*(d i j + h i j) - ∑ k, (d i k + h i k) - ∑ k, (d j k + h j k)
      = ((Fintype.card V - 2 : ℝ)*d i j - ∑ k, d i k - ∑ k, d j k) - 2*∑ k, u k := by
  sorry

theorem merge_pendant (a b c u v w : ℝ) :
    ((a+u+w)+(b+v+w)-(c+u+v))/2 = (a+b-c)/2+w := by
  sorry

theorem signed_mean {k : ℕ} (F : Matrix (Fin k) (Fin k) ℝ) :
    (∑ τ : Equiv.Perm (Fin k), ((Equiv.Perm.sign τ : ℤ) : ℝ) *
      ∑ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      ∏ i, F (σ i) (τ i)) = (k.factorial : ℝ) * F.det := by
  sorry

theorem signed_sample {n k : ℕ} (hn : k ≤ n) (hk : 0 < k) (x y : Fin n → Fin k) :
    injectiveAverage n k (fun e => signedKernel (x ∘ e) (y ∘ e)) =
      (k.factorial : ℝ) * adjusted n k (sampleTable x y).det := by
  sorry

theorem signed_tail [DecidableEq A] {n k : ℕ} (hk : 0 < k) (hn : k ≤ n)
    (x y : A → Fin k) (p : A → ℝ) (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (t : ℝ) (ht : 0 < t) :
    massOf n p (fun c => t ≤ |(k.factorial : ℝ) *
      (adjusted n k (joint x y (empirical n c)).det - (joint x y p).det)|) ≤
      2*Real.exp (-(n/k : ℕ) * t^2 / 2) := by
  sorry

theorem rate_bound [DecidableEq E] [DecidableEq A] {S : Type} {n k : ℕ}
    (hk : 0 < k) (hn : k ≤ n) (x y : E → A → Fin k)
    (p : A → ℝ) (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (c : S → E → ℝ) (shift : ∀ s, ∑ e, c s e = 0) (z r : ℝ) (hz : 0 < z) (hr : 0 < r)
    (hdet : ∀ e, z ≤ (joint (x e) (y e) p).det)
    (gap : ∀ s, r * size (c s) < score (c s) (fun e => rawLogDet (joint (x e) (y e) p).det)) :
    massOf n p (fun v => ¬ ((∀ e, 0 < (joint (x e) (y e) (empirical n v)).det) ∧
      follows c (fun e => rawLogDet (joint (x e) (y e) (empirical n v)).det))) ≤
      2*Fintype.card E * Real.exp (-(n/k : ℕ) * ((k.factorial : ℝ)*z*(1-Real.exp (-r)))^2/2) := by
  sorry

theorem observed_certificate [DecidableEq A] {n k : ℕ} (hk : 0 < k) (hn : k ≤ n)
    (x y : E → A → Fin k) (p : A → ℝ) (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (ε α : ℝ) (hε : 0 < ε)
    (budget : 2*Fintype.card E * Real.exp (-(n/k : ℕ) * ((k.factorial : ℝ)*ε)^2/2) ≤ α) :
    let truth := fun e => (joint (x e) (y e) p).det
    let obs := fun v e => adjusted n k (joint (x e) (y e) (empirical n v)).det
    massOf n p (fun v => ∃ (r : ℝ) (C : Finset (E → ℝ)), 0 < r ∧
      (∀ e, 0 < obs v e ∧ ε < obs v e * (1-Real.exp (-r))) ∧
      (∀ c ∈ C, r*size c < score c (fun e => rawLogDet (obs v e))) ∧
      ¬((∀ e, 0 < truth e) ∧ ∀ c ∈ C, 0 < score c (fun e => rawLogDet (truth e)))) ≤ α := by
  sorry

theorem type_normalization [DecidableEq A] (p : A → ℝ) (hp : ∑ i, p i = 1) (n : ℕ) :
    ∑ c ∈ Finset.piAntidiag Finset.univ n, typeMass p c = 1 := by
  sorry

theorem change_of_law (p : A → ℝ) (n : ℕ) (hn : 0 < n) (c : A → ℕ) :
    typeMass p c = typeMass (empirical n c) c * typeRatio p n c := by
  sorry

theorem modal_type (n : ℕ) (c d : A → ℕ) (hc : ∑ i, c i = n) (hd : ∑ i, d i = n) :
    typeMass (empirical n c) d ≤ typeMass (empirical n c) c := by
  sorry

theorem error_bounds [DecidableEq A] (p : A → ℝ) (hp : ∀ i, 0 ≤ p i) (n : ℕ) (hn : 0 < n)
    (bad : Finset (A → ℕ)) (hb : bad ⊆ Finset.piAntidiag Finset.univ n)
    (winner : A → ℕ) (hw : winner ∈ bad)
    (best : ∀ c ∈ bad, typeRatio p n c ≤ typeRatio p n winner) :
    let T := (Finset.piAntidiag (Finset.univ : Finset A) n).card
    typeRatio p n winner / T ≤ ∑ c ∈ bad, typeMass p c ∧
      ∑ c ∈ bad, typeMass p c ≤ bad.card * typeRatio p n winner := by
  sorry

theorem quartet_correlations (η b : ℝ) (hη : 0 < η) (hη' : η < 1) (hb : 0 < b) :
    let small := ((1-η)*b)/4
    let big := ((1-η)*b+η)/4
    0 < small ∧ small < big ∧ 2*rawLogDet big < 2*rawLogDet small := by
  sorry

theorem quartet_witness (sw : Bool) (b η : ℝ) (hb : 0 < b) (hb' : b < 1)
    (hη : 0 < η) (hη' : η < 1) :
    (∑ v, quartetLaw sw b η v) = 1 ∧ (∀ v, 0 < quartetLaw sw b η v) ∧
    ∀ i j : Fin 4, i ≠ j → (joint (coord i) (coord j) (quartetLaw sw b η)).det =
      ((1-η)*b + (if sameSide sw i j then η else 0))/4 := by
  sorry

theorem quartet_lower {T : Type} [DecidableEq T] (n : ℕ) (b η : ℝ)
    (hb : 0 < b) (hb' : b < 1) (hη : 0 < η) (hη' : η < 1)
    (a d : T) (hne : a ≠ d) (est : (Fin n → Quartet) → T) :
    (1-η)^n/2 ≤ max
      (∑ v, if est v = a then 0 else ∏ j, quartetLaw false b η (v j))
      (∑ v, if est v = d then 0 else ∏ j, quartetLaw true b η (v j)) := by
  sorry

end LogDetRateChallenge
