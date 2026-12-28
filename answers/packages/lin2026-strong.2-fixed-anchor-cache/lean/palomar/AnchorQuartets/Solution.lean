module

public import AnchorQuartets

open AnchorQuartets
open scoped BigOperators

namespace AnchorQuartetsChallenge

public section

theorem symmetric_fiber_mass {Ω V : Type} [DecidableEq Ω] [DecidableEq V]
    (event : Finset Ω) (pair : Ω → Finset V) (weight : Ω → ℝ)
    (p q : Finset V)
    (e : {ω // ω ∈ fiber event pair p} ≃ {ω // ω ∈ fiber event pair q})
    (hw : ∀ ω : {ω // ω ∈ fiber event pair p}, weight (e ω).val = weight ω.val) :
    (∑ ω ∈ fiber event pair p, weight ω) =
      ∑ ω ∈ fiber event pair q, weight ω := by
  classical
  calc
    (∑ ω ∈ fiber event pair p, weight ω) =
        ∑ ω : {ω // ω ∈ fiber event pair p}, weight ω.val := by
          simpa using (Finset.sum_attach (fiber event pair p) weight).symm
    _ = ∑ ω : {ω // ω ∈ fiber event pair p}, weight (e ω).val :=
      Finset.sum_congr rfl (fun ω _ => (hw ω).symm)
    _ = ∑ ω : {ω // ω ∈ fiber event pair q}, weight ω.val :=
      e.sum_comp (fun ω => weight ω.val)
    _ = ∑ ω ∈ fiber event pair q, weight ω := by
      simpa using Finset.sum_attach (fiber event pair q) weight

theorem collision_after_excluding_anchor {V : Type} [DecidableEq V]
    (w : Finset V) (r : V) (collision : Finset (Finset V)) (s : ℕ)
    (hsize : w.card = s + 2) (hr : r ∈ w) (hs : 4 ≤ s)
    (hp : ∀ p ∈ collision, p.card = 2 ∧ p ⊆ w)
    (hd : ∀ x ∈ w, (collision.filter (fun p => x ∈ p)).card ≤ 4) :
    ((allowedPairs w r collision).card : ℝ) / ((s+1).choose 2 : ℝ) ≤ 4 / (s : ℝ) := by
  let eligible := w.erase r
  let pairs := allowedPairs w r collision
  have heligible : eligible.card = s + 1 := by
    dsimp [eligible]
    rw [Finset.card_erase_of_mem hr, hsize]
    omega
  have hpairs (p : Finset V) (hmem : p ∈ pairs) :
      p ⊆ eligible ∧ p.card = 2 := by
    have h := Finset.mem_filter.mp hmem
    exact ⟨h.2, (hp p h.1).1⟩
  have degree_bound (x : V) (hx : x ∈ eligible) :
      (pairs.filter (fun p => x ∈ p)).card ≤ 4 := by
    apply le_trans (Finset.card_le_card ?_)
      (hd x (Finset.mem_of_mem_erase hx))
    intro p hp
    simpa only [Finset.mem_filter, pairs, allowedPairs] using
      (show p ∈ collision ∧ x ∈ p from
        ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1,
          (Finset.mem_filter.mp hp).2⟩)
  have twice_le : 2 * pairs.card ≤ 4 * (s + 1) := by
    calc
      2 * pairs.card = ∑ p ∈ pairs, ∑ x ∈ eligible, if x ∈ p then 1 else 0 := by
        rw [mul_comm]
        have row (p : Finset V) (hmem : p ∈ pairs) :
            ∑ x ∈ eligible, (if x ∈ p then (1 : ℕ) else 0) = 2 := by
          have filtered : eligible.filter (fun x => x ∈ p) = p := by
            ext x
            simp only [Finset.mem_filter]
            exact ⟨And.right, fun hx => ⟨(hpairs p hmem).1 hx, hx⟩⟩
          simpa only [Finset.sum_boole, Nat.cast_id, filtered] using (hpairs p hmem).2
        simpa using (Finset.sum_congr rfl row).symm
      _ = ∑ x ∈ eligible, ∑ p ∈ pairs, if x ∈ p then 1 else 0 :=
        Finset.sum_comm
      _ ≤ ∑ _x ∈ eligible, 4 :=
        Finset.sum_le_sum (fun x hx => by
          simpa only [Finset.sum_boole, Nat.cast_id] using degree_bound x hx)
      _ = 4 * (s + 1) := by simp [heligible, mul_comm]
  have hspos : 0 < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  have hchoose : ((s + 1).choose 2 : ℝ) * 2 = (s : ℝ) * ((s : ℝ) + 1) := by
    have hnat : (s + 1).choose 2 * 2 = s * (s + 1) := by
      simpa [Nat.choose_one_right, mul_comm] using (Nat.add_one_mul_choose_eq s 1).symm
    exact_mod_cast hnat
  have hcpos : 0 < ((s + 1).choose 2 : ℝ) := by nlinarith
  rw [div_le_div_iff₀ hcpos hspos]
  change (pairs.card : ℝ) * (s : ℝ) ≤ 4 * ((s + 1).choose 2 : ℝ)
  have hc_bound : 2 * (pairs.card : ℝ) ≤ 4 * ((s : ℝ) + 1) := by exact_mod_cast twice_le
  nlinarith [mul_nonneg (sub_nonneg.mpr hc_bound) hspos.le]

theorem one_round_soundness (accept miss collision : ℝ)
    (m s : ℕ) (hm : 0 < m) (hs : 144 * m ≤ s)
    (ha : accept ≤ miss + collision) (hmiss : miss ≤ 1/6)
    (hcollision : collision ≤ 24 * (m : ℝ) / (s : ℝ)) :
    accept ≤ 1/3 := by
  have hpositive : 0 < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  have hscale : 144 * (m : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hb : 24 * (m : ℝ) / (s : ℝ) ≤ 1 / 6 :=
    (div_le_iff₀ hpositive).2 (by linarith)
  linarith

theorem anchored_cache_count {V : Type} [DecidableEq V]
    (u : Finset V) (r : V) (verification : Finset (Finset V)) (m : ℕ)
    (hr : r ∈ u) (hv : verification.card ≤ m) :
    (anchoredLocations u r ∪ verification).card ≤ (u.card-1).choose 3 + m := by
  calc
    _ ≤ (anchoredLocations u r).card + verification.card := Finset.card_union_le _ _
    _ ≤ (u.card - 1).choose 3 + m := by
      apply Nat.add_le_add _ hv
      unfold anchoredLocations
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_powersetCard, Finset.card_erase_of_mem hr]

end

end AnchorQuartetsChallenge
