module
public import DirectRF.Mark
@[expose] public noncomputable section
namespace DirectRF
open Finset

theorem expand {L : Type} (a : L → ℤ) (s : Finset L) (l u : ℤ) :
    ∑ z ∈ s, sep l u (a z) =
    4 * (∑ z ∈ s, a z ^ 2) + (4 - 4*l - 4*u) * (∑ z ∈ s, a z) +
      s.card * ((1-2*l)*(1-2*u)) := by
  rw [mul_sum, mul_sum, ← sum_add_distrib, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
  apply sum_congr rfl
  intro z _
  unfold sep
  ring

theorem interval {L : Type} [DecidableEq L] (a : L → ℤ) (s t : Finset L) (l u : ℤ)
    (le : l ≤ u) (cut : ∀ z ∈ s ∪ t, z ∈ s ↔ l ≤ a z ∧ a z < u)
    (eq : Moment a s = Moment a t) : s = t := by
  classical
  simp only [Moment, Prod.mk.injEq] at eq
  have same : ∑ z ∈ s, sep l u (a z) = ∑ z ∈ t, sep l u (a z) := by
    rw [expand, expand, eq.1, eq.2.1, eq.2.2]
  let p := fun z => sep l u (a z)
  have net : ∑ z ∈ s \ t, p z = ∑ z ∈ t \ s, p z := by
    exact sum_sdiff_eq_sum_sdiff_iff.mpr same
  have right : 0 ≤ ∑ z ∈ t \ s, p z := by
    apply sum_nonneg
    intro z hz
    obtain ⟨m,n⟩ := mem_sdiff.mp hz
    have h := mt (cut z (mem_union_right _ m)).mpr n
    change 0 ≤ (2*a z+1-2*l)*(2*a z+1-2*u)
    by_cases b : a z < l
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    exact mul_nonneg (by omega) (by omega)
  apply eq_of_subset_of_card_le _ eq.1.ge
  intro z m
  by_contra h
  have neg : ∑ w ∈ s \ t, p w < 0 := by
    apply sum_neg
    · intro w hw
      obtain ⟨lo,hi⟩ := (cut w (mem_union_left _ (mem_sdiff.mp hw).1)).mp (mem_sdiff.mp hw).1
      exact mul_neg_of_pos_of_neg (by omega) (by omega)
    exact ⟨z, mem_sdiff.mpr ⟨m,h⟩⟩
  omega

theorem compare {L : Type} [Fintype L] (x y : L → ℕ) (r t : ℕ → L) (a : L → ℤ)
    (f g : L → Bool) (i j k m : ℕ)
    (fx : Split x r f i) (fy : Split y t f j)
    (gx : Split x r g k) (gy : Split y t g m)
    (l u : ℤ) (le : l ≤ u)
    (shape : ∀ z, x z = i → y z = j → (f z = true ↔ l ≤ a z ∧ a z < u)) :
    Key univ x y r t a i j f = Key univ x y r t a k m g ↔ f = g := by
  classical
  constructor
  · simp only [Key, Prod.mk.injEq]
    rintro ⟨rfl,rfl,rx,ry,eq⟩
    have same := interval a _ _ l u le (by
      intro z hz
      simp [Cell] at hz ⊢
      rcases hz with h|h <;> simp [h.1,h.2.1,shape z h.1 h.2.1]) eq
    funext z
    by_cases hx : x z = i
    · by_cases hy : y z = j
      · have h := Finset.ext_iff.mp same z
        simpa [Cell,hx,hy] using h
      exact away y t f g j fy gy ry z hy
    exact away x r f g i fx gx rx z hx
  · rintro rfl
    rw [unique x r f i k fx gx, unique y t f j m fy gy]

end DirectRF
