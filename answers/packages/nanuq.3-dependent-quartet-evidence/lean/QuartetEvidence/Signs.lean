module

public import QuartetEvidence.DirectionDefs
public import QuartetEvidence.Main

@[expose] public section

namespace QuartetEvidence
noncomputable section

theorem sign_coverage (p : Fin 3 → ℝ) (R : Fin 3 → Fin 3 → Prop) (hs : SoundSigns p R) :
    (Star p → KeepsStar R) ∧ ∀ r, TreeRay p r → KeepsRay R r := by
  constructor
  · intro h i j hij
    exact (hs i j hij).ne (h j i)
  · intro r hr i j hij
    have h := hs i j hij
    by_contra hi
    by_cases hj : j = r
    · exact (not_lt_of_ge (hr.1 i)) (hj ▸ h)
    · exact h.ne (hr.2 j i hj hi)

theorem sign_exact (p : Fin 3 → ℝ) (R : Fin 3 → Fin 3 → Prop)
    (hs : ∀ i j, R i j ↔ p j < p i) :
    (KeepsStar R ↔ Star p) ∧ ∀ r, KeepsRay R r ↔ TreeRay p r := by
  obtain ⟨star, ray⟩ := sign_coverage p R (fun i j => (hs i j).mp)
  constructor
  · refine ⟨?_, star⟩
    intro k i j
    exact le_antisymm (le_of_not_gt fun h => k i j ((hs i j).mpr h))
      (le_of_not_gt fun h => k j i ((hs j i).mpr h))
  · intro r
    refine ⟨?_, ray r⟩
    intro k
    have aux (i j : Fin 3) (h : i ≠ r) : p i ≤ p j :=
      le_of_not_gt fun hh => h (k i j ((hs i j).mpr hh))
    constructor
    · intro i
      by_cases he : i = r
      · exact he ▸ le_rfl
      · exact aux i r he
    · exact fun i j hi hj => le_antisymm (aux i j hi) (aux j i hj)

theorem directed_step {Ω : Type*} [Fintype Ω] (p : List Ω → Ω → ℝ)
    (hs : ∀ h, ∑ x, p h x = 1) (label : Ω → Fin 3) (i j : Fin 3)
    (b : List Ω → ℝ) (hb : ∀ h, 0 ≤ b h ∧ b h ≤ 1)
    (hn : ∀ h, mass (p h) label i ≤ mass (p h) label j)
    (h : List Ω) :
    ∑ x, p h x * directed label i j b (x :: h) ≤ directed label i j b h := by
  have hw : 0 ≤ directed label i j b h := by
    apply wealth_nonneg
    intro g x
    by_cases he : i = j
    · simp [multiplier, he]
    exact multiplier_nonneg _ ⟨by linarith [(hb g).1], (hb g).2⟩ _ _ _ he
  calc
    _ = directed label i j b h *
        avg (p h) (fun x => multiplier (b h) i j (label x)) := by
      unfold avg
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      simp only [directed, wealth]
      ring
    _ ≤ directed label i j b h := by
      rw [multiplier_average, hs]
      have hle := mul_nonpos_of_nonneg_of_nonpos (hb h).1 (sub_nonpos.mpr (hn h))
      exact mul_le_of_le_one_right hw (by linarith)

theorem sign_family {Ω J : Type*} [Fintype Ω]
    (p : List Ω → Ω → ℝ) (hp : ∀ h x, 0 ≤ p h x) (hs : ∀ h, ∑ x, p h x = 1)
    (nulls : Finset J) (label : J → Ω → Fin 3) (i j : J → Fin 3)
    (b : J → List Ω → ℝ) (hb : ∀ k ∈ nulls, ∀ h, 0 ≤ b k h ∧ b k h ≤ 1)
    (hn : ∀ k ∈ nulls, ∀ h, mass (p h) (label k) (i k) ≤ mass (p h) (label k) (j k))
    (δ : J → ℝ) (hd : ∀ k ∈ nulls, 0 ≤ δ k)
    (event : List Ω → Bool)
    (he : ∀ h, event h = true → ∃ k ∈ nulls,
      1 ≤ δ k * directed (label k) (i k) (j k) (b k) h)
    (n : ℕ) : hitProb p event n [] ≤ ∑ k ∈ nulls, δ k := by
  classical
  let u (k : J) := directed (label k) (i k) (j k) (b k)
  let w (h : List Ω) := ∑ k ∈ nulls, δ k * u k h
  have hu (h : List Ω) (k : J) (hk : k ∈ nulls) : 0 ≤ δ k * u k h := by
    apply mul_nonneg (hd k hk)
    apply wealth_nonneg
    intro g x
    by_cases hij : i k = j k
    · simp [multiplier, hij]
    exact multiplier_nonneg _ ⟨by linarith [(hb k hk g).1], (hb k hk g).2⟩ _ _ _ hij
  have hw (h : List Ω) : 0 ≤ w h := Finset.sum_nonneg (hu h)
  have step (h : List Ω) : ∑ x, p h x * w (x :: h) ≤ w h := by
    dsimp [w]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro k hk
    calc
      _ = δ k * ∑ x, p h x * u k (x :: h) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x hx
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (directed_step p hs (label k) (i k) (j k) (b k) (hb k hk) (hn k hk) h) (hd k hk)
  have cross (h : List Ω) (hh : event h = true) : 1 ≤ 1 * w h := by
    obtain ⟨k, hk, hv⟩ := he h hh
    rw [one_mul]
    exact hv.trans (Finset.single_le_sum (hu h) hk)
  simpa [w, u, directed, wealth] using
    hit_capital_bound p hp event w hw step 1 zero_le_one cross n []

end
end QuartetEvidence
