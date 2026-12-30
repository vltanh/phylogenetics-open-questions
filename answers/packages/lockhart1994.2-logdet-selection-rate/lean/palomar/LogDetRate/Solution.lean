module
public import LogDetRate.Main

public noncomputable section

namespace LogDetRateChallenge
open LogDetRate
open scoped BigOperators
variable {A E : Type} [Fintype A] [Fintype E]

theorem score_nj {V : Type} [Fintype V] (d : V → V → E → ℝ) (i j : V) (x : E → ℝ) :
    score (njScore d i j) x = (Fintype.card V - 2 : ℝ)*score (d i j) x -
      ∑ k, score (d i k) x - ∑ k, score (d j k) x := by
  exact LogDetRate.score_nj d i j x

theorem score_reduced {V : Type} (d : V → V → E → ℝ) (i j k : V) (x : E → ℝ) :
    score (reduced d i j k) x = (score (d i k) x + score (d j k) x - score (d i j) x)/2 := by
  exact LogDetRate.score_reduced d i j k x

theorem radius_iff {S : Type} (c : S → E → ℝ) (x : E → ℝ) (r : ℝ) (hr : 0 ≤ r) :
    (∀ y : E → ℝ, (∀ e, |y e - x e| ≤ r) → follows c y) ↔
      ∀ s, r * size (c s) < score (c s) x := by
  exact LogDetRate.radius_iff c x r hr

theorem nj_pendant {V : Type} [Fintype V] [DecidableEq V] (d : V → V → ℝ) (u : V → ℝ)
    (i j : V) (hij : i ≠ j) :
    let h := fun i j => if i=j then (0 : ℝ) else u i + u j
    (Fintype.card V - 2 : ℝ)*(d i j + h i j) - ∑ k, (d i k + h i k) - ∑ k, (d j k + h j k)
      = ((Fintype.card V - 2 : ℝ)*d i j - ∑ k, d i k - ∑ k, d j k) - 2*∑ k, u k := by
  exact LogDetRate.nj_pendant d u i j hij

theorem merge_pendant (a b c u v w : ℝ) :
    ((a+u+w)+(b+v+w)-(c+u+v))/2 = (a+b-c)/2+w := by
  exact LogDetRate.merge_pendant a b c u v w

theorem signed_mean {k : ℕ} (F : Matrix (Fin k) (Fin k) ℝ) :
    (∑ τ : Equiv.Perm (Fin k), ((Equiv.Perm.sign τ : ℤ) : ℝ) *
      ∑ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      ∏ i, F (σ i) (τ i)) = (k.factorial : ℝ) * F.det := by
  exact LogDetRate.signed_mean F

theorem signed_sample {n k : ℕ} (hn : k ≤ n) (hk : 0 < k) (x y : Fin n → Fin k) :
    injectiveAverage n k (fun e => signedKernel (x ∘ e) (y ∘ e)) =
      (k.factorial : ℝ) * adjusted n k (sampleTable x y).det := by
  exact LogDetRate.signed_sample hn hk x y

theorem signed_tail [DecidableEq A] {n k : ℕ} (hk : 0 < k) (hn : k ≤ n)
    (x y : A → Fin k) (p : A → ℝ) (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (t : ℝ) (ht : 0 < t) :
    massOf n p (fun c => t ≤ |(k.factorial : ℝ) *
      (adjusted n k (joint x y (empirical n c)).det - (joint x y p).det)|) ≤
      2*Real.exp (-(n/k : ℕ) * t^2 / 2) := by
  exact LogDetRate.signed_tail hk hn x y p hp hp1 t ht

theorem rate_bound [DecidableEq E] [DecidableEq A] {S : Type} {n k : ℕ}
    (hk : 0 < k) (hn : k ≤ n) (x y : E → A → Fin k)
    (p : A → ℝ) (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (c : S → E → ℝ) (shift : ∀ s, ∑ e, c s e = 0) (z r : ℝ) (hz : 0 < z) (hr : 0 < r)
    (hdet : ∀ e, z ≤ (joint (x e) (y e) p).det)
    (gap : ∀ s, r * size (c s) < score (c s) (fun e => rawLogDet (joint (x e) (y e) p).det)) :
    massOf n p (fun v => ¬ ((∀ e, 0 < (joint (x e) (y e) (empirical n v)).det) ∧
      follows c (fun e => rawLogDet (joint (x e) (y e) (empirical n v)).det))) ≤
      2*Fintype.card E * Real.exp (-(n/k : ℕ) * ((k.factorial : ℝ)*z*(1-Real.exp (-r)))^2/2) := by
  exact LogDetRate.rate_bound hk hn x y p hp hp1 c shift z r hz hr hdet gap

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
  exact LogDetRate.observed_certificate hk hn x y p hp hp1 ε α hε budget

theorem type_normalization [DecidableEq A] (p : A → ℝ) (hp : ∑ i, p i = 1) (n : ℕ) :
    ∑ c ∈ Finset.piAntidiag Finset.univ n, typeMass p c = 1 := by
  exact LogDetRate.type_normalization p hp n

theorem change_of_law (p : A → ℝ) (n : ℕ) (hn : 0 < n) (c : A → ℕ) :
    typeMass p c = typeMass (empirical n c) c * typeRatio p n c := by
  exact LogDetRate.change_of_law p n hn c

theorem modal_type (n : ℕ) (c d : A → ℕ) (hc : ∑ i, c i = n) (hd : ∑ i, d i = n) :
    typeMass (empirical n c) d ≤ typeMass (empirical n c) c := by
  exact LogDetRate.modal_type n c d hc hd

theorem error_bounds [DecidableEq A] (p : A → ℝ) (hp : ∀ i, 0 ≤ p i) (n : ℕ) (hn : 0 < n)
    (bad : Finset (A → ℕ)) (hb : bad ⊆ Finset.piAntidiag Finset.univ n)
    (winner : A → ℕ) (hw : winner ∈ bad)
    (best : ∀ c ∈ bad, typeRatio p n c ≤ typeRatio p n winner) :
    let T := (Finset.piAntidiag (Finset.univ : Finset A) n).card
    typeRatio p n winner / T ≤ ∑ c ∈ bad, typeMass p c ∧
      ∑ c ∈ bad, typeMass p c ≤ bad.card * typeRatio p n winner := by
  exact LogDetRate.error_bounds p hp n hn bad hb winner hw best

theorem quartet_correlations (η b : ℝ) (hη : 0 < η) (hη' : η < 1) (hb : 0 < b) :
    let small := ((1-η)*b)/4
    let big := ((1-η)*b+η)/4
    0 < small ∧ small < big ∧ 2*rawLogDet big < 2*rawLogDet small := by
  exact LogDetRate.quartet_correlations η b hη hη' hb

theorem quartet_witness (sw : Bool) (b η : ℝ) (hb : 0 < b) (hb' : b < 1)
    (hη : 0 < η) (hη' : η < 1) :
    (∑ v, quartetLaw sw b η v) = 1 ∧ (∀ v, 0 < quartetLaw sw b η v) ∧
    ∀ i j : Fin 4, i ≠ j → (joint (coord i) (coord j) (quartetLaw sw b η)).det =
      ((1-η)*b + (if sameSide sw i j then η else 0))/4 := by
  exact LogDetRate.quartet_witness sw b η hb hb' hη hη'

theorem quartet_lower {T : Type} [DecidableEq T] (n : ℕ) (b η : ℝ)
    (hb : 0 < b) (hb' : b < 1) (hη : 0 < η) (hη' : η < 1)
    (a d : T) (hne : a ≠ d) (est : (Fin n → Quartet) → T) :
    (1-η)^n/2 ≤ max
      (∑ v, if est v = a then 0 else ∏ j, quartetLaw false b η (v j))
      (∑ v, if est v = d then 0 else ∏ j, quartetLaw true b η (v j)) := by
  exact LogDetRate.quartet_lower n b η hb hb' hη hη' a d hne est

end LogDetRateChallenge
