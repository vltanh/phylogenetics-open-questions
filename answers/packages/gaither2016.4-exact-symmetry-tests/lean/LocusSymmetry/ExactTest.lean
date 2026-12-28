import LocusSymmetry.Patterns

noncomputable section
open scoped Classical
open scoped BigOperators
namespace LocusSymmetry

/-- Finite upper ranks are superuniform, with ties retained in the upper tail. -/
theorem rank_count_bound {A B : Type*} [Fintype A] [LinearOrder B]
    (f : A → B) (c : ℝ) (hc : 0 ≤ c) :
    ((Finset.univ.filter fun a => (tailCount f (f a) : ℝ) ≤ c).card : ℝ) ≤ c := by
  classical
  let R := Finset.univ.filter fun a => (tailCount f (f a) : ℝ) ≤ c
  by_cases hR : R.Nonempty
  · obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image R f hR
    have hsub : R ⊆ Finset.univ.filter (fun b => f a ≤ f b) := by
      intro b hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ b, hmin b hb⟩
    have hcard : (R.card : ℝ) ≤ (tailCount f (f a) : ℝ) := by
      unfold tailCount
      exact_mod_cast Finset.card_le_card hsub
    have ha' : (tailCount f (f a) : ℝ) ≤ c := (Finset.mem_filter.mp ha).2
    exact hcard.trans ha'
  · have he : R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hR
    change (R.card : ℝ) ≤ c
    simpa only [he, Finset.card_empty, Nat.cast_zero] using hc

theorem rankP_count_bound {A B : Type*} [Fintype A] [Nonempty A] [LinearOrder B]
    (f : A → B) (alpha : ℝ) (ha : 0 ≤ alpha) :
    ((Finset.univ.filter fun a => rankP f a ≤ alpha).card : ℝ) ≤
      alpha * (Fintype.card A : ℝ) := by
  classical
  have hn : 0 < (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos
  have he : (Finset.univ.filter fun a => rankP f a ≤ alpha) =
      (Finset.univ.filter fun a => (tailCount f (f a) : ℝ) ≤
        alpha * (Fintype.card A : ℝ)) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, rankP,
      div_le_iff₀ hn]
  rw [he]
  exact rank_count_bound f _ (mul_nonneg ha hn.le)

theorem tailCount_equiv {A B : Type*} [Fintype A] [LinearOrder B]
    (e : A ≃ A) (f : A → B) (t : B) :
    tailCount (fun a => f (e a)) t = tailCount f t := by
  classical
  have h := e.sum_comp (fun a => if t ≤ f a then (1 : ℕ) else 0)
  simpa [tailCount] using! h

theorem orbitP_after_flip {k : ℕ} {L : Type*} [Fintype L] {lengths : L → ℕ}
    (s : Signs L) (x : Data k L lengths) :
    orbitP (flipData s x) =
      rankP (fun t : Signs L => rawScore (flipData t x)) s := by
  unfold orbitP rankP
  simp only [flipData_comp]
  rw [show tailCount (fun t : Signs L => rawScore (flipData (xorSigns t s) x))
      (rawScore (flipData s x)) =
    tailCount (fun t : Signs L => rawScore (flipData t x))
      (rawScore (flipData s x)) from
        tailCount_equiv (xorEquiv s) (fun t => rawScore (flipData t x)) _]

theorem orbit_rejection_count {k : ℕ} {L : Type*} [Fintype L] {lengths : L → ℕ}
    (x : Data k L lengths) (alpha : ℝ) (ha : 0 ≤ alpha) :
    ((Finset.univ.filter fun s : Signs L => orbitP (flipData s x) ≤ alpha).card : ℝ) ≤
      alpha * (Fintype.card (Signs L) : ℝ) := by
  classical
  simpa only [orbitP_after_flip] using
    rankP_count_bound (fun t : Signs L => rawScore (flipData t x)) alpha ha

/-- Exact size control for the actual finite alignment law, with all stabilizers counted. -/
theorem invariant_law_size {k : ℕ} {L : Type*} [Fintype L] {lengths : L → ℕ}
    (w : Data k L lengths → ℝ)
    (wnonneg : ∀ x, 0 ≤ w x) (wnorm : ∑ x, w x = 1)
    (winv : ∀ s x, w (flipData s x) = w x)
    (alpha : ℝ) (ha : 0 ≤ alpha) :
    rejectionMass w orbitP alpha ≤ alpha := by
  classical
  let N : ℝ := Fintype.card (Signs L)
  have hN : 0 < N := by
    dsimp [N]
    exact_mod_cast Fintype.card_pos (α := Signs L)
  let R : Data k L lengths → ℝ := fun x => if orbitP x ≤ alpha then 1 else 0
  have reindex (s : Signs L) :
      (∑ x, w x * R (flipData s x)) = ∑ x, w x * R x := by
    have h := (dataEquiv (k := k) (lengths := lengths) s).sum_comp
      (fun x => w x * R x)
    change (∑ x, w (flipData s x) * R (flipData s x)) = ∑ x, w x * R x at h
    simpa only [winv] using h
  have count_bound (x : Data k L lengths) :
      (∑ s : Signs L, R (flipData s x)) ≤ alpha * N := by
    simpa [R, N] using orbit_rejection_count x alpha ha
  have avg : N * rejectionMass w orbitP alpha =
      ∑ x, w x * (∑ s : Signs L, R (flipData s x)) := by
    calc
      N * rejectionMass w orbitP alpha =
          ∑ s : Signs L, ∑ x, w x * R x := by
            simp [N, rejectionMass, R, mul_comm]
      _ = ∑ s : Signs L, ∑ x, w x * R (flipData s x) := by
          apply Finset.sum_congr rfl
          intro s hs
          exact (reindex s).symm
      _ = ∑ x, ∑ s : Signs L, w x * R (flipData s x) := Finset.sum_comm
      _ = _ := by simp only [Finset.mul_sum]
  have hbound : N * rejectionMass w orbitP alpha ≤ N * alpha := by
    rw [avg]
    calc
      _ ≤ ∑ x, w x * (alpha * N) := by
        apply Finset.sum_le_sum
        intro x hx
        exact mul_le_mul_of_nonneg_left (count_bound x) (wnonneg x)
      _ = N * alpha := by rw [← Finset.sum_mul, wnorm]; ring
  exact (mul_le_mul_iff_right₀ hN).mp hbound

theorem productLaw_invariant {k : ℕ} {L : Type*} [Fintype L] {lengths : L → ℕ}
    (w : (i : L) → Locus k (lengths i) → ℝ)
    (hsym : ∀ i x, w i (flipLocus x) = w i x)
    (s : Signs L) (x : Data k L lengths) :
    productLaw w (flipData s x) = productLaw w x := by
  classical
  apply Finset.prod_congr rfl
  intro i hi
  change w i (fun j => if s i then swapSite (x i j) else x i j) = w i (x i)
  cases h : s i
  · simp only [h, Bool.false_eq_true, if_false]
  · simpa only [h, if_true, flipLocus, Function.comp_def] using hsym i (x i)

theorem productLaw_normalized {k : ℕ} {L : Type*} [Fintype L] {lengths : L → ℕ}
    (w : (i : L) → Locus k (lengths i) → ℝ)
    (hnorm : ∀ i, ∑ x, w i x = 1) :
    (∑ x : Data k L lengths, productLaw w x) = 1 := by
  classical
  change (∑ x : (i : L) → Locus k (lengths i), ∏ i, w i (x i)) = 1
  rw [← Fintype.prod_sum]
  simp only [hnorm, Finset.prod_const_one]

/-- Independent, heterogeneous, internally dependent locus laws give an exact test. -/
theorem independent_locus_size {k : ℕ} {L : Type*} [Fintype L] {lengths : L → ℕ}
    (w : (i : L) → Locus k (lengths i) → ℝ)
    (wnonneg : ∀ i x, 0 ≤ w i x)
    (wnorm : ∀ i, ∑ x, w i x = 1)
    (wsym : ∀ i x, w i (flipLocus x) = w i x)
    (alpha : ℝ) (ha : 0 ≤ alpha) :
    rejectionMass (productLaw w) orbitP alpha ≤ alpha := by
  apply invariant_law_size (productLaw w)
  · intro x
    exact Finset.prod_nonneg fun i hi => wnonneg i (x i)
  · exact productLaw_normalized w wnorm
  · exact productLaw_invariant w wsym
  · exact ha

end LocusSymmetry
