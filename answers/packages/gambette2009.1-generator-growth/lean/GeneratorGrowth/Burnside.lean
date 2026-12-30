module

public import GeneratorGrowth.Bridge
public import GeneratorGrowth.FiniteCounting

public section
noncomputable section
namespace GeneratorGrowth
open Finset
attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] [DecidableEq V]

private abbrev Good (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ) :=
  {G : Raw V // SourceGood k G}

private def cls {k : ℕ} (G : Good V k) : SourceClass V k := Quotient.mk _ G

private def push {k : ℕ} (R : Good V k) (p : Equiv.Perm V) : Good V k :=
  ⟨relabelRaw p R.1,sourceGood_iso R.2 p (fun u v => by simp [relabelRaw])⟩

private theorem push_eq {k : ℕ} (R H : Good V k) (p : Equiv.Perm V) :
    push R p = H ↔ ∀ u v, R.1 u v = H.1 (p u) (p v) := by
  constructor
  · rintro rfl u v
    simp [push,relabelRaw]
  · intro h
    apply Subtype.ext
    funext u v
    simpa [push,relabelRaw] using h (p.symm u) (p.symm v)

private theorem push_card {k : ℕ} (R H : Good V k) :
    Fintype.card {p // push R p = H} =
      if cls H = cls R then Fintype.card {p // Preserves H.1 p} else 0 := by
  classical
  split
  next he =>
    have eq : GraphIso R.1 H.1 := Quotient.exact he.symm
    obtain ⟨e,he⟩ := eq
    apply Fintype.card_congr
    refine ⟨fun p => ⟨e.symm.trans p.1,?_⟩, fun a => ⟨e.trans a.1,?_⟩,?_,?_⟩
    · intro u v
      simpa using (he (e.symm u) (e.symm v)).symm.trans
        ((push_eq _ _ _).mp p.2 (e.symm u) (e.symm v))
    · apply (push_eq _ _ _).mpr
      intro u v
      exact (he _ _).trans (a.2 _ _)
    · intro p
      apply Subtype.ext
      ext x
      simp
    · intro a
      apply Subtype.ext
      ext x
      simp
  next he =>
    apply Fintype.card_eq_zero_iff.mpr
    refine ⟨?_⟩
    rintro ⟨p,hp⟩
    apply he
    symm
    apply Quotient.sound
    exact ⟨p,(push_eq _ _ _).mp hp⟩

theorem burnside (k : ℕ) :
    (∑ G : {G : Raw V // SourceGood k G}, Fintype.card {p // Preserves G.1 p}) =
      Fintype.card (SourceClass V k) * (Fintype.card V).factorial := by
  classical
  have single (R : Good V k) : (∑ H : Good V k,
      if cls H = cls R then Fintype.card {p // Preserves H.1 p} else 0)
      = (Fintype.card V).factorial := by
    simp_rw [← push_card R]
    rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv (push R))]
    simpa only [Nat.card_eq_fintype_card] using (Nat.card_perm (α := V))
  have row (c : SourceClass V k) : (∑ H : Good V k,
      if cls H = c then Fintype.card {p // Preserves H.1 p} else 0)
      = (Fintype.card V).factorial := Quotient.inductionOn c single
  have total := sum_congr (rfl : (univ : Finset (SourceClass V k)) = univ)
    (fun c _ => row c)
  rw [sum_comm] at total
  simpa using total

private def removeCut (k : ℕ) :
    {G : {G : Raw V // Candidate k G} // Biconnected G.1} ≃ Good V k where
  toFun G := ⟨G.1.1,G.1.2.1,G.1.2.2.1,G.2,G.1.2.2.2.2⟩
  invFun G := ⟨⟨G.1,G.2.1,G.2.2.1,no_ordinary_leaf G.2,G.2.2.2.2⟩,G.2.2.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem signed_count (k : ℕ) :
    signedCount V k =
      (Fintype.card (SourceClass V k) : ℤ) * (Fintype.card V).factorial := by
  classical
  let w := fun G : {G : Raw V // Candidate k G} =>
    (Fintype.card {p // Preserves G.1 p} : ℤ)
  have row (G : {G : Raw V // Candidate k G}) :
      (∑ p : {p // Preserves G.1 p}, markWeight G.1 p.1) =
        if Biconnected G.1 then w G else 0 := by
    obtain ⟨r,hr⟩ := G.2.1
    simp_rw [marking_weight hr G.2.2.1]
    by_cases h : Biconnected G.1 <;> simp [w,h]
  have one := Equiv.sum_comp (removeCut (V := V) k)
    (fun G => (Fintype.card {p // Preserves G.1 p} : ℤ))
  unfold signedCount
  simp_rw [row]
  rw [← sum_filter, sum_subtype (p := fun G => Biconnected G.1) _ (fun G => by simp) w]
  refine one.trans ?_
  exact_mod_cast (burnside (V := V) k)

theorem generator_signed (k : ℕ) :
    (g k : ℚ) = ∑ n ∈ range (3*k), (signedCount (Fin n) k : ℚ) / n.factorial := by
  classical
  unfold g
  rw [Nat.cast_sum]
  apply sum_congr rfl
  intro n _
  rw [signed_count,Fintype.card_fin]
  push_cast
  rw [mul_div_cancel_right₀ _ (by positivity)]

end GeneratorGrowth
