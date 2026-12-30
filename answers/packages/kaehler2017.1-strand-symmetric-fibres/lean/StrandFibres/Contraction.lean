module

public import StrandFibres.Basis

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace StrandFibres

variable {ι : Type*} [Fintype ι]

theorem transport_intensity (c : Equiv.Perm ι) (p q : ι → ℝ) (ρ : Equiv.Perm ι)
    (h : Supports c p q ρ) : intensity c p = intensity c q := by
  apply Fintype.sum_equiv ρ
  intro i
  rw [(h i).1, (h i).2]

omit [Fintype ι] in
theorem support_unique (c : Equiv.Perm ι) (p q : ι → ℝ) (ρ τ : Equiv.Perm ι)
    (hs : Simple c q) (hρ : Supports c p q ρ) (hτ : Supports c p q τ) : ρ = τ := by
  ext i
  apply hs
  rw [← (hρ i).1,← (hρ i).2,← (hτ i).1,← (hτ i).2]

theorem flow_equivariant (c : Equiv.Perm ι) (A : Table ι)
    (h : SymmetricUnder c A) (p : ι → ℝ) (j : ι) :
    flow (p ∘ c) A j = flow p A (c j) := by
  apply Fintype.sum_equiv c
  intro i
  rw [h i j]
  rfl

/-- `lem:decrease` Loss of intensity is a weighted sum of squares. -/
theorem intensity_difference (c : Equiv.Perm ι) (A : Table ι)
    (hn : Normal A) (hs : SymmetricUnder c A) (p q : ι → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (he : flow p A = q) :
    intensity c p - intensity c q =
    ∑ i, ∑ j, p (c i) * A i j * (p i / p (c i) - q j / q (c j)) ^ 2 := by
  have split (i j : ι) : p (c i) * A i j * (p i / p (c i) - q j / q (c j)) ^ 2 =
      p i ^ 2 / p (c i) * A i j -
      (p i * A i j * (2 * q j / q (c j)) - p (c i) * A i j * (q j / q (c j)) ^ 2) := by
    field_simp [(hp (c i)).ne',(hq (c j)).ne']
    ring
  unfold Normal at hn
  simp_rw [split,Finset.sum_sub_distrib]
  simp only [← Finset.mul_sum,hn,mul_one,intensity]
  congr 1
  rw [Finset.sum_comm,Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun i j => p (c i) * A i j * (q j / q (c j)) ^ 2)]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_mul,← Finset.sum_mul]
  change _ = flow p A j * _ - flow (p ∘ c) A j * _
  rw [flow_equivariant c A hs,he]
  field_simp [(hq (c j)).ne']
  ring

/-- `lem:decrease` A mixing transition decreases intensity strictly at simple ratios. -/
theorem intensity_strict (c : Equiv.Perm ι) (A : Table ι)
    (hA : Regular A) (hs : SymmetricUnder c A) (hm : Mixing A) (p q : ι → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (he : flow p A = q) (hsim : Simple c p) :
    intensity c q < intensity c p := by
  rw [← sub_pos,intensity_difference c A hA.1 hs p q hp hq he]
  let f i j := p (c i) * A i j * (p i / p (c i) - q j / q (c j)) ^ 2
  have hf (i j) : 0 ≤ f i j :=
    mul_nonneg (mul_nonneg (hp _).le (hA.2.2 i j)) (sq_nonneg _)
  have hg (i) : 0 ≤ ∑ j, f i j := Finset.sum_nonneg fun j _ => hf i j
  apply lt_of_le_of_ne (Finset.sum_nonneg fun i _ => hg i)
  intro h
  have hz (i j) : f i j = 0 := by
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hg i)).mp h.symm i
      (Finset.mem_univ i)
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hf i j)).mp hi j
      (Finset.mem_univ j)
  have eq (i j) (hij : A i j ≠ 0) : p i / p (c i) = q j / q (c j) := by
    apply sub_eq_zero.mp
    apply sq_eq_zero_iff.mp
    exact (mul_eq_zero.mp (hz i j)).resolve_left (mul_ne_zero (hp _).ne' hij)
  obtain ⟨i,k,j,hik,hi,hk⟩ := hm
  apply hik
  apply hsim
  have ee := (div_eq_div_iff (hp (c i)).ne' (hp (c k)).ne').mp
    ((eq i j hi).trans (eq k j hk).symm)
  exact (mul_comm _ _).trans (ee.symm.trans (mul_comm _ _))

/-- `lem:products` A shared output persists under further regular transitions. -/
theorem mixing_serial (A B : Table ι) (hA : Regular A) (hB : Regular B)
    (hm : Mixing A) : Mixing (serial A B) := by
  obtain ⟨i,k,j,hik,hi,hk⟩ := hm
  obtain ⟨x,hx⟩ : ∃ x, B j x ≠ 0 := by
    by_contra! hn
    simpa [hn] using hB.1 j
  have ne (r : ι) (hr : A r j ≠ 0) : serial A B r x ≠ 0 := by
    intro hz
    have hh := (Finset.sum_eq_zero_iff_of_nonneg (fun t _ =>
      mul_nonneg (hA.2.2 r t) (hB.2.2 t x))).mp hz j (Finset.mem_univ j)
    exact mul_ne_zero hr hx hh
  exact ⟨i,k,x,hik,ne i hi,ne k hk⟩

end StrandFibres
