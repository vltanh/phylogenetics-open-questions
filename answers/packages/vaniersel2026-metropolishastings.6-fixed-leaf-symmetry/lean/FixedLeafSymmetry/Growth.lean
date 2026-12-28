module

public import FixedLeafSymmetry.Restrict

set_option autoImplicit false

@[expose] public section

namespace FixedLeafSymmetry
open Finset Relation FixedLeafSymmetry.Proof

noncomputable section

open scoped Classical

variable {n : ℕ}

variable {r : ℕ}

namespace Net

theorem mass_nonneg (G : Net n) : 0 ≤ G.mass := by
  unfold mass
  split <;> positivity

theorem mass_pos {G : Net n} (h : G.Simple) : 0 < G.mass := by
  rw [mass, ite_eq_left h]
  have := order_pos G
  positivity

theorem mass_le (G : Net n) : G.mass ≤ if G.Simple then 1 else 0 := by
  rw [mass]
  split
  · exact div_le_self (by norm_num) (by exact_mod_cast (show 1 ≤ G.order from G.order_pos))
  rfl

theorem mass_lower (G : Net n) :
    (if G.Simple then 1 else 0) ≤ G.mass + (if G.Symmetric then 1 else 0) := by
  by_cases h : G.Symmetric
  · have := mass_nonneg G
    simp [h]
    split <;> linarith
  simp [mass, order_rigid h, h]

theorem iso_card {G H : Net n} (e : G.Iso H) : Nat.card (G.Iso H) = H.order := by
  let eqv : G.Iso H ≃ H.Iso H := {
    toFun := fun j => e.symm.trans j
    invFun := fun j => e.trans j
    left_inv := by
      intro j
      apply Iso.ext
      ext x
      change j.f (e.f.symm (e.f x)) = _
      simp
    right_inv := by
      intro j
      apply Iso.ext
      ext x
      change j.f (e.f (e.f.symm x)) = _
      simp }
  exact Nat.card_congr eqv

theorem iso_mass {G : Net n} (h : G.Simple) (hr : G.rank = r) :
    (∑ y : Tier n r, (Nat.card (G.Iso y.rep) : ℝ) * y.rep.mass) = 1 := by
  let y := Tier.ofNet G hr
  obtain ⟨e⟩ := Tier.rep_iso G hr
  rw [sum_eq_single y]
  · have hs : y.rep.Simple := e.simple_iff.mp h
    have hn := y.rep.order_pos
    rw [mass, ite_eq_left hs, iso_card e]
    field_simp
    rfl
  · intro z _ hz
    have : IsEmpty (G.Iso z.rep) := ⟨fun d => hz (Tier.eq_of_iso (d.symm.trans e))⟩
    simp
  simp

namespace Flags

theorem incoming_mass (G : Net n) (h : G.Simple) (hr : G.rank = r) :
    (∑ y : Tier n (r+1), (Nat.card (Flags G y.rep) : ℝ) * y.rep.mass) =
      (G.insertions.card : ℝ) := by
  simp only [Flags, Nat.card_sigma, Nat.cast_sum, sum_mul]
  rw [sum_comm]
  have eq (p : G.Pair) :
      (∑ y : Tier n (r+1), (Nat.card (p.step.Iso y.rep) : ℝ) * y.rep.mass) = 1 :=
    iso_mass (p.step_simple h) (by rw [p.rank, hr])
  simp_rw [eq]
  simp [Pair]

def fiber (G Y : Net n) (v : ↥Y.incoming) := Nat.card {x : Flags G Y // x.mark = v}

theorem decompose (G Y : Net n) : Nat.card (Flags G Y) = ∑ v, fiber G Y v := by
  have : Fintype (Flags G Y) := Fintype.ofFinite _
  simp only [fiber, Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact (by simpa using (sum_card_fiberwise_eq_card_filter univ univ
    (mark (G := G) (Y := Y))).symm)

theorem per_mark (r : ℕ) (Y : Net n) (v : ↥Y.incoming) :
    (∑ x : Tier n r, x.rep.mass * fiber x.rep Y v) ≤ 1 := by
  by_cases h : ∃ x : Tier n r, ∃ z : Flags x.rep Y, z.mark = v
  · obtain ⟨x,z,hz⟩ := h
    rw [sum_eq_single x]
    · rw [mass]
      split
      · have hn := x.rep.order_pos
        rw [one_div, inv_mul_eq_div]
        exact (div_le_one (by positivity)).mpr (by exact_mod_cast (fiber_le (G := x.rep) v))
      simp
    · intro y _ hy
      have : IsEmpty {w : Flags y.rep Y // w.mark = v} := by
        constructor
        rintro ⟨w,hw⟩
        obtain ⟨e, _⟩ := collide w z (hw.trans hz.symm)
        exact hy (Tier.eq_of_iso e)
      simp [fiber]
    simp
  have e (x : Tier n r) : fiber x.rep Y v = 0 := by
    have : IsEmpty {z : Flags x.rep Y // z.mark = v} :=
      ⟨fun z => h ⟨x,z.val,z.property⟩⟩
    simp [fiber]
  simp [e]

theorem upper (r : ℕ) (Y : Net n) :
    (∑ x : Tier n r, x.rep.mass * (Nat.card (Flags x.rep Y) : ℝ)) ≤ 2 * Y.rank := by
  simp only [decompose, Nat.cast_sum, mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ _ : ↥Y.incoming, (1 : ℝ) := sum_le_sum fun v _ => per_mark r Y v
    _ ≤ _ := by simp; exact_mod_cast Y.incoming_count

end Flags
end Net

theorem weight_nonneg (n r : ℕ) : 0 ≤ weight n r := by
  rw [weight_eq]
  exact sum_nonneg fun _ _ => Net.mass_nonneg _

theorem weight_le (n r : ℕ) : weight n r ≤ simple n r := by
  simpa [weight_eq, simple_eq] using sum_le_sum (s := univ) (fun x (_ : x ∈ (univ : Finset (Tier n r))) =>
    x.rep.mass_le)

theorem simple_le (n r : ℕ) : (simple n r : ℝ) ≤ weight n r + moved n r := by
  simpa [weight_eq, simple_eq, moved_eq, sum_add_distrib] using sum_le_sum (s := univ)
    (fun x (_ : x ∈ (univ : Finset (Tier n r))) => x.rep.mass_lower)

theorem weighted_insert (n r : ℕ) :
    (∑ x : Tier n r, x.rep.mass * x.rep.insertions.card) ≤ 2 * ((r+1 : ℕ) : ℝ) * weight n (r+1) := by
  calc
    _ = ∑ x : Tier n r, ∑ y : Tier n (r+1),
        x.rep.mass * (Nat.card (Net.Flags x.rep y.rep) : ℝ) * y.rep.mass := by
      apply sum_congr rfl
      intro x _
      simp_rw [mul_assoc, ← mul_sum]
      by_cases hx : x.rep.Simple
      · rw [Net.Flags.incoming_mass _ hx x.rep_rank]
      simp [Net.mass, hx]
    _ ≤ _ := by
      rw [sum_comm, weight_eq, mul_sum]
      apply sum_le_sum
      intro y _
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (by simpa using Net.Flags.upper r y.rep) y.rep.mass_nonneg

/-- `lem:growth` -/
theorem Proof.growth (n r : ℕ) : (arcCount n r : ℝ) * ((arcCount n r : ℝ) - 1) * weight n r ≤
    4 * ((r+1 : ℕ) : ℝ) * weight n (r+1) := by
  have h : (arcCount n r : ℝ) * ((arcCount n r : ℝ) - 1) * weight n r ≤
      2 * ∑ x : Tier n r, x.rep.mass * x.rep.insertions.card := by
    rw [weight_eq, mul_sum, mul_sum]
    apply sum_le_sum
    intro x _
    by_cases hx : x.rep.Simple
    · have hh := Net.insertion_count hx
      rw [x.rep_rank] at hh
      have hreal : (arcCount n r : ℝ) * arcCount n r ≤
          arcCount n r + 2 * (x.rep.insertions.card : ℝ) := by exact_mod_cast hh
      nlinarith [mul_le_mul_of_nonneg_right hreal x.rep.mass_nonneg]
    simp [Net.mass, hx]
  linarith [weighted_insert n r]

end
end FixedLeafSymmetry
