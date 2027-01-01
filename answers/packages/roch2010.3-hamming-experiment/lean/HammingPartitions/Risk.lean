module

public import HammingPartitions.Model

@[expose] public noncomputable section

namespace HammingPartitions

open Classical

variable {m n k r : ℕ}

private theorem orbit_refl (x : Alignment n k r) : sameOrbit x x :=
  ⟨Equiv.refl _, fun _ => Equiv.refl _, fun _ _ => rfl⟩

private theorem orbit_symm {x y : Alignment n k r}
    (h : sameOrbit x y) : sameOrbit y x := by
  obtain ⟨σ, τ, h⟩ := h
  refine ⟨σ.symm, fun t => (τ (σ.symm t)).symm, fun i t => ?_⟩
  rw [h, Equiv.symm_apply_apply, Equiv.apply_symm_apply]

private theorem orbit_trans {x y z : Alignment n k r}
    (h : sameOrbit x y) (h' : sameOrbit y z) : sameOrbit x z := by
  obtain ⟨σ, τ, h⟩ := h
  obtain ⟨σ', τ', h'⟩ := h'
  refine ⟨σ'.trans σ, fun t => (τ (σ' t)).trans (τ' t), fun i t => ?_⟩
  rw [h', h]
  rfl

private theorem orbit_counts {x y : Alignment n k r}
    (h : sameOrbit x y) : hamming x = hamming y := by
  obtain ⟨σ, τ, h⟩ := h
  funext i j
  symm
  apply Finset.card_bij (fun t _ => σ t)
  · intro t ht
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, h, ne_eq,
      Equiv.apply_eq_iff_eq] using ht
  · exact fun _ _ _ _ he => σ.injective he
  · intro t ht
    refine ⟨σ.symm t, ?_, σ.apply_symm_apply t⟩
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, h, ne_eq, Equiv.apply_eq_iff_eq,
      Equiv.apply_symm_apply] using ht

/-- On an identified fibre the count likelihood differs from the alignment likelihood
by the size of the orbit, independently of the model parameter. Paper `lem:simulate`. -/
theorem orbit_likelihood (p : Alignment n k r → ℝ) (hp : orbitInvariant p)
    (x : Alignment n k r) (hx : identified x) :
    mass p (fun y => hamming x = hamming y) =
      mass (fun _ => 1) (fun y => sameOrbit x y) * p x := by
  unfold mass
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : hamming x = hamming y
  · rw [ite_eq_left h, ite_eq_left (hx y h), one_mul, hp x y (hx y h)]
  · rw [ite_eq_right h, ite_eq_right (mt orbit_counts h), zero_mul]

private def orbitWeight (x y : Alignment n k r) : ℝ :=
  if sameOrbit x y then 1 else 0

private def uniformOrbit (x y : Alignment n k r) : ℝ :=
  orbitWeight x y / ∑ z, orbitWeight x z

private theorem uniformOrbit_law (x : Alignment n k r) : law (uniformOrbit x) := by
  have hw (y : Alignment n k r) : 0 ≤ orbitWeight x y := by
    unfold orbitWeight
    split <;> norm_num
  have hpos : 0 < ∑ z, orbitWeight x z := by
    refine Finset.sum_pos' (fun z _ => hw z) ⟨x, Finset.mem_univ _, ?_⟩
    rw [orbitWeight, ite_eq_left (orbit_refl x)]
    exact one_pos
  refine ⟨fun y => div_nonneg (hw y) hpos.le, ?_⟩
  unfold uniformOrbit
  rw [← Finset.sum_div, div_self hpos.ne']

private theorem uniformOrbit_eq {x y : Alignment n k r}
    (h : sameOrbit x y) : uniformOrbit x = uniformOrbit y := by
  have hw : orbitWeight x = orbitWeight y := by
    funext z
    have hz : sameOrbit x z ↔ sameOrbit y z :=
      ⟨orbit_trans (orbit_symm h), orbit_trans h⟩
    simp only [orbitWeight, hz]
  funext z
  rw [uniformOrbit, uniformOrbit, hw]

private theorem orbit_balance (p : Alignment n k r → ℝ) (hp : orbitInvariant p)
    (x y : Alignment n k r) : p x * uniformOrbit x y = p y * uniformOrbit y x := by
  by_cases h : sameOrbit x y
  · rw [hp x y h, uniformOrbit_eq h]
    simp only [uniformOrbit, orbitWeight, ite_eq_left (orbit_refl y), ite_eq_left (orbit_symm h)]
  · have h' : ¬ sameOrbit y x := mt orbit_symm h
    simp [uniformOrbit, orbitWeight, h, h']

/-- Under an invariant law, averaging the loss on each orbit preserves expectation. -/
private theorem orbit_average (p : Alignment n k r → ℝ) (hp : orbitInvariant p)
    (loss : Alignment n k r → ℝ) :
    (∑ x, p x * (∑ y, uniformOrbit x y * loss y)) = ∑ x, p x * loss x := by
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp_rw [fun x => orbit_balance p hp x y]
  rw [← Finset.sum_mul, ← Finset.mul_sum, (uniformOrbit_law y).2, mul_one]

private theorem loss_range {Ω : Type} [Fintype Ω] {q loss : Ω → ℝ} (hq : law q)
    (hl : ∀ x, loss x ∈ Set.Icc (0 : ℝ) 1) :
    (∑ x, q x * loss x) ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨Finset.sum_nonneg (fun x _ => mul_nonneg (hq.1 x) (hl x).1), ?_⟩
  calc
    _ ≤ ∑ x, q x := Finset.sum_le_sum fun x _ =>
      mul_le_of_le_one_right (hq.1 x) (hl x).2
    _ = 1 := hq.2

/-- Sampling the orbit of any chosen preimage gives a single simulation kernel
for all invariant laws. Its risk error is at most the mass of ambiguous fibres. Paper `lem:simulate`. -/
theorem hamming_risk_transfer (n k r : ℕ) (hr : 2 ≤ r) :
    ∃ K : Counts n → Alignment n k r → ℝ, kernel K ∧
      ∀ p : Alignment n k r → ℝ, law p → orbitInvariant p →
      ∀ loss : Alignment n k r → ℝ, (∀ x, loss x ∈ Set.Icc (0 : ℝ) 1) →
        riskGap p K loss ≤ mass p (fun x => ¬ identified x) := by
  let pick (h : Counts n) : Alignment n k r :=
    if h' : ∃ a : Alignment n k r, h = hamming a then h'.choose
    else fun _ _ => ⟨0, by omega⟩
  have hreal (x : Alignment n k r) : hamming x = hamming (pick (hamming x)) := by
    have h' : ∃ a : Alignment n k r, hamming x = hamming a := ⟨x, rfl⟩
    simpa only [pick, dite_eq_left h'] using h'.choose_spec
  refine ⟨fun h => uniformOrbit (pick h), fun h => uniformOrbit_law (pick h), ?_⟩
  intro p hp hpi loss hl
  unfold riskGap mass
  rw [← orbit_average p hpi loss, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  by_cases hx : identified x
  · rw [ite_eq_right (not_not.mpr hx), uniformOrbit_eq (hx _ (hreal x)), sub_self, abs_zero]
  · rw [ite_eq_left hx, ← mul_sub, abs_mul, abs_of_nonneg (hp.1 x)]
    apply mul_le_of_le_one_right (hp.1 x)
    have hs := loss_range (uniformOrbit_law (pick (hamming x))) hl
    have ht := loss_range (uniformOrbit_law x) hl
    exact abs_sub_le_iff.mpr ⟨sub_le_self _ ht.1 |>.trans hs.2,
      sub_le_self _ hs.1 |>.trans ht.2⟩

end HammingPartitions
