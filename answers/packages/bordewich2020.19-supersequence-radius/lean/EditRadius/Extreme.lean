module

public import EditRadius.Distance

@[expose] public noncomputable section

namespace EditRadius

open Finset

section

variable {E p l : ℕ} {g : Count E → ℕ} {a b : Count E}

private theorem single_extreme (hp : 0 < p) (ha : g a = Nat.dist (p*a.val) l)
    (hs : p*a.val = l ∨ (p*a.val < l ∧
      ∀ c, g c = Nat.dist (p*c.val) l → p*c.val ≤ p*a.val)) :
    ∃ w, sideLaw p l g w := by
  let w : Count E → ℕ := fun e => if e = a then 1 else 0
  have hm : mass w = 1 := by simp [mass, w]
  have hpos : 0 < p*(E+1) := by positivity
  refine ⟨w, by omega, by omega, ?_⟩
  intro c hc
  have hw : bill w (sep p c) = sep p c a := by simp [bill, w, ite_mul]
  rw [hw, hm, one_mul]
  rcases hs with he | ⟨hlt, hle⟩
  · have ga : g a = 0 := ha.trans (Nat.dist_eq_zero he)
    have hcost : sep p c a = g c := by rw [sep, he, hc]
    exact ⟨hcost.le, fun _ => ⟨a, by simp [w], by rw [ga, add_zero, hcost]⟩⟩
  · have hcost : sep p c a < g c := by
      have := hle c hc
      rw [hc, sep]
      unfold Nat.dist
      omega
    exact ⟨hcost.le, fun he => (hcost.ne he).elim⟩

/-- The endpoint masses have mean `l/p`. Each tight count is outside the open interval,
so its distance to the opposite endpoint is the sum of the distances to the mean. -/
private theorem paired_extremes (ha : g a = Nat.dist (p*a.val) l)
    (hb : g b = Nat.dist (p*b.val) l) (hla : p*a.val < l) (hlb : l < p*b.val)
    (hs : ∀ c, g c = Nat.dist (p*c.val) l → p*c.val ≤ p*a.val ∨ p*b.val ≤ p*c.val) :
    ∃ w, sideLaw p l g w := by
  let w : Count E → ℕ := fun e =>
    (if e = a then p*b.val-l else 0) + (if e = b then l-p*a.val else 0)
  have hm : mass w = (p*b.val-l) + (l-p*a.val) := by simp [mass, w, sum_add_distrib]
  have hne : a ≠ b := by
    intro e
    subst b
    omega
  have wa : 0 < w a := by simp [w, hne, hlb]
  have wb : 0 < w b := by simp [w, hne.symm, hla]
  refine ⟨w, by omega, ?_, ?_⟩
  · have := Nat.mul_le_mul_left p b.isLt.le
    omega
  intro c hc
  have hw : bill w (sep p c) = (p*b.val-l) * sep p c a + (l-p*a.val) * sep p c b := by
    simp [bill, w, add_mul, ite_mul, sum_add_distrib]
  rw [hw, hm]
  rcases hs c hc with hleft | hright
  · have ha' : g c = sep p c a + (l-p*a.val) := by
      rw [hc, sep]
      unfold Nat.dist
      omega
    have hb' : sep p c b = g c + (p*b.val-l) := by
      rw [hc, sep]
      unfold Nat.dist
      omega
    refine ⟨le_of_eq ?_, fun _ => ⟨b, wb, ?_⟩⟩
    · rw [hb', ha']
      ring
    · rw [hb', hb, Nat.dist_eq_sub_of_le_right hlb.le]
  · have ha' : sep p c a = g c + (l-p*a.val) := by
      rw [hc, sep]
      unfold Nat.dist
      omega
    have hb' : g c = sep p c b + (p*b.val-l) := by
      rw [hc, sep]
      unfold Nat.dist
      omega
    refine ⟨le_of_eq ?_, fun _ => ⟨a, wa, ?_⟩⟩
    · rw [ha', hb']
      ring
    · rw [ha', ha, Nat.dist_eq_sub_of_le hla.le]

end

/-- The auxiliary weights of `lem:round` use the nearest tight counts on either side of `l/p`. -/
theorem extreme_weights (E p l : ℕ) (hp : 0 < p) (g : Count E → ℕ)
    (hg : g 0 = l) :
    ∃ w, sideLaw p l g w := by
  let A := univ.filter fun e : Count E => g e = Nat.dist (p*e.val) l ∧ p*e.val ≤ l
  have hA : A.Nonempty := ⟨0, mem_filter.mpr ⟨mem_univ _, by simp [hg, Nat.dist]⟩⟩
  let a := A.max' hA
  have ha : g a = Nat.dist (p*a.val) l ∧ p*a.val ≤ l :=
    (mem_filter.mp (max'_mem A hA)).2
  have hmax (c : Count E) (hc : g c = Nat.dist (p*c.val) l) (hle : p*c.val ≤ l) :
      p*c.val ≤ p*a.val :=
    Nat.mul_le_mul_left p (Fin.le_def.mp (le_max' A c (mem_filter.mpr ⟨mem_univ _, hc, hle⟩)))
  rcases ha.2.eq_or_lt with he | hla
  · exact single_extreme hp ha.1 (.inl he)
  let B := univ.filter fun e : Count E => g e = Nat.dist (p*e.val) l ∧ l ≤ p*e.val
  by_cases hB : B.Nonempty
  · let b := B.min' hB
    have hb : g b = Nat.dist (p*b.val) l ∧ l ≤ p*b.val :=
      (mem_filter.mp (min'_mem B hB)).2
    have hlb : l < p*b.val := by
      refine lt_of_le_of_ne hb.2 fun e => ?_
      have := hmax b hb.1 e.symm.le
      omega
    apply paired_extremes ha.1 hb.1 hla hlb
    intro c hc
    rcases le_total (p*c.val) l with h | h
    · exact .inl (hmax c hc h)
    · exact .inr (Nat.mul_le_mul_left p
        (Fin.le_def.mp (min'_le B c (mem_filter.mpr ⟨mem_univ _, hc, h⟩))))
  · refine single_extreme hp ha.1 (.inr ⟨hla, ?_⟩)
    intro c hc
    apply hmax c hc
    exact le_of_not_ge fun h => hB ⟨c, mem_filter.mpr ⟨mem_univ _, hc, h⟩⟩

end EditRadius
