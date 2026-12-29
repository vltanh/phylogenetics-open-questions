module

public import RobustOrientations.Rank
public import RobustOrientations.Bipolar
public import RobustOrientations.Semantics
public import RobustOrientations.Size

@[expose] public section

namespace RobustOrientations

variable {V E : Type} [Fintype E] [DecidableEq E]
variable (G : Graph V E) (n : ℕ) (d : E → Bool)

omit [Fintype E] in
@[simp] theorem flip_empty : flip d ∅ = d := by
  funext e
  simp [flip]

omit [Fintype E] in
theorem flip_lift_full (F : Finset E) :
    flip (lift d n) (F ×ˢ (Finset.univ : Finset (Fin (n + 1)))) = lift (flip d F) n := by
  funext p
  simp [flip, lift]

/-- The exact interval of safe reversal budgets under uniform subdivision. -/
theorem robust_lift_iff (k K : ℕ) (hlo : (n + 1) * k ≤ K) (hhi : K < (n + 1) * (k + 1)) :
    Robust (subdivide G n) (lift d n) K ↔ Robust G d k := by
  constructor
  · intro h F hF
    have hcard : (F ×ˢ (Finset.univ : Finset (Fin (n + 1)))).card ≤ K := by
      simpa [Nat.mul_comm] using (Nat.mul_le_mul_left (n + 1) hF).trans hlo
    have hr := h _ hcard
    rw [flip_lift_full n d F] at hr
    exact (ranked_lift_iff G n _).mp hr
  · intro h F hF
    have hsmall : (fullPaths n F).card ≤ k := by
      have hbound := fullPaths_card n F
      by_contra hnot
      have hk : k + 1 ≤ (fullPaths n F).card := by omega
      have hmul := Nat.mul_le_mul_right (n + 1) hk
      have hbad : (n + 1) * (k + 1) ≤ F.card := by
        calc
          (n + 1) * (k + 1) = (k + 1) * (n + 1) := Nat.mul_comm _ _
          _ ≤ (fullPaths n F).card * (n + 1) := hmul
          _ ≤ F.card := hbound
      exact (Nat.not_lt.mpr (hbad.trans hF)) hhi
    exact ranked_partial_flip G n d F (h _ hsmall)

/-- For the literal exactly-`n+1` question, initial acyclicity handles the empty base reversal. -/
theorem exactly_lift_iff (hR : Ranked G d) :
    ExactlyRobust (subdivide G n) (lift d n) (n + 1) ↔ Robust G d 1 := by
  constructor
  · intro h F hF
    by_cases he : F = ∅
    · simpa [he] using hR
    · have hc : F.card = 1 := by
        have hpos : 0 < F.card := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp he)
        omega
      have hcard : (F ×ˢ (Finset.univ : Finset (Fin (n + 1)))).card = n + 1 := by simp [hc]
      have hr := h _ hcard
      rw [flip_lift_full n d F] at hr
      exact (ranked_lift_iff G n _).mp hr
  · intro h F hF
    exact ((robust_lift_iff G n d 1 (n + 1) (by omega) (by omega)).mpr h) F (by omega)

omit [Fintype E] [DecidableEq E] in
theorem st_lift_iff (s t : V) :
    ST (subdivide G n) (lift d n) (Sum.inl s) (Sum.inl t) ↔ ST G d s t := by
  simp only [ST, bipolar_lift_iff, ranked_lift_iff]

/-- Reduction for every finite reversal budget, with designated endpoints preserved. -/
theorem exists_robust_subdivision_iff (s t : V) (k K : ℕ)
    (hlo : (n + 1) * k ≤ K) (hhi : K < (n + 1) * (k + 1)) :
    (∃ b : SubEdge E n → Bool,
      ST (subdivide G n) b (Sum.inl s) (Sum.inl t) ∧ Robust (subdivide G n) b K) ↔
    (∃ d : E → Bool, ST G d s t ∧ Robust G d k) := by
  constructor
  · rintro ⟨b, hST, hrobust⟩
    obtain ⟨d, rfl⟩ := bipolar_coherent G n hST.1
    exact ⟨d, (st_lift_iff G n d s t).mp hST,
      (robust_lift_iff G n d k K hlo hhi).mp hrobust⟩
  · rintro ⟨d, hST, hrobust⟩
    exact ⟨lift d n, (st_lift_iff G n d s t).mpr hST,
      (robust_lift_iff G n d k K hlo hhi).mpr hrobust⟩

/-- Exact solution of Döcker and Linz Q3's reduction: one reversal in the original graph
corresponds to exactly all `n+1` edges of one replacement path. -/
theorem exists_exactly_subdivision_iff (s t : V) :
    (∃ b : SubEdge E n → Bool,
      ST (subdivide G n) b (Sum.inl s) (Sum.inl t) ∧
      ExactlyRobust (subdivide G n) b (n + 1)) ↔
    (∃ d : E → Bool, ST G d s t ∧ Robust G d 1) := by
  constructor
  · rintro ⟨b, hST, hexact⟩
    obtain ⟨d, rfl⟩ := bipolar_coherent G n hST.1
    have hbase := (st_lift_iff G n d s t).mp hST
    exact ⟨d, hbase, (exactly_lift_iff G n d hbase.2).mp hexact⟩
  · rintro ⟨d, hST, hrobust⟩
    exact ⟨lift d n, (st_lift_iff G n d s t).mpr hST,
      (exactly_lift_iff G n d hST.2).mpr hrobust⟩

end RobustOrientations
