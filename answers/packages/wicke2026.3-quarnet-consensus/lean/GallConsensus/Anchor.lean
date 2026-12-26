module

public import GallConsensus.Amplification

@[expose] public section

namespace GallConsensus
open Finset

theorem repairRank_lt (m o a : ℕ) (ho : o ≤ m) (ha : a ≤ m) (hne : a ≠ o) :
    repairRank m o a < m := by
  unfold repairRank
  split_ifs <;> omega

theorem repairRank_injective (m o a b : ℕ) (ho : o ≤ m) (ha : a ≤ m) (hb : b ≤ m)
    (hao : a ≠ o) (hbo : b ≠ o)
    (h : repairRank m o a = repairRank m o b) : a = b := by
  unfold repairRank at h
  split_ifs at h <;> omega

/-- For a pair straddling O the four-cycle has opposite port O and
disagrees with every endpoint input. For a same-side pair unfolding preserves
its opposite port. This is a pointwise statement, not an optimality assumption. -/
theorem repair_pair_loss (m o a b u v : ℕ) (ho : o ≤ m) (ha : a ≤ m) (hb : b ≤ m)
    (hao : a ≠ o) (hbo : b ≠ o) (hab : a ≠ b) :
    loss (if repairRank m o a < repairRank m o b then (1 : Fin 3) else 2)
      (if u < v then (1 : Fin 3) else 2) ≤
    loss (anchorCode o a b) (if u < v then (1 : Fin 3) else 2) := by
  unfold repairRank anchorCode between loss
  split_ifs <;> simp_all <;> omega

theorem anchorCode_endpoint (a b : ℕ) (_hne : a ≠ b) :
    anchorCode 0 (a + 1) (b + 1) = if a < b then (1 : Fin 3) else 2 := by
  unfold anchorCode between
  split_ifs <;> simp_all

theorem variable_ne_anchor {m : ℕ} (g : Gall m) (a : Fin m) : g.variable a ≠ g.anchor := by
  intro h
  have eq : g.rank a.succ = g.rank 0 := Fin.ext h
  exact Fin.succ_ne_zero a (g.injective eq)

theorem variable_injective {m : ℕ} (g : Gall m) : Function.Injective g.variable := by
  intro a b h
  exact Fin.succ_injective m (g.injective (Fin.ext h))

def repaired {m : ℕ} (g : Gall m) : Ranking m where
  rank a := ⟨repairRank m g.anchor (g.variable a), repairRank_lt _ _ _
    (by have h := (g.rank 0).isLt; exact Nat.le_of_lt_succ h)
    (by have h := (g.rank a.succ).isLt; exact Nat.le_of_lt_succ h)
    (variable_ne_anchor g a)⟩
  injective := by
    intro a b h
    apply variable_injective g
    apply repairRank_injective m g.anchor (g.variable a) (g.variable b)
    · exact Nat.le_of_lt_succ (g.rank 0).isLt
    · exact Nat.le_of_lt_succ (g.rank a.succ).isLt
    · exact Nat.le_of_lt_succ (g.rank b.succ).isLt
    · exact variable_ne_anchor g a
    · exact variable_ne_anchor g b
    · exact congrArg Fin.val h

def endpoint {m : ℕ} (r : Ranking m) : Gall m where
  rank := Fin.cases 0 (fun x => (r.rank x).succ)
  injective := by
    intro a b
    refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun b => ?_) b
    · intro _; rfl
    · intro h
      exact ((Fin.succ_ne_zero _) h.symm).elim
    · simp
    · intro h
      exact congrArg Fin.succ (r.injective (Fin.succ_injective m h))

theorem endpoint_pairCode {m : ℕ} (r : Ranking m) {a b : Fin m} (h : a ≠ b) :
    anchorCode (endpoint r).anchor ((endpoint r).variable a) ((endpoint r).variable b) =
      pairCode r a b := by
  have neq : (r.rank a).val ≠ (r.rank b).val := by
    intro e
    exact h (r.injective (Fin.ext e))
  simpa [endpoint, Gall.anchor, Gall.variable, pairCode] using
    anchorCode_endpoint (r.rank a).val (r.rank b).val neq

theorem endpoint_anchorLoss {m : ℕ} (r s : Ranking m) :
    anchorLoss (endpoint r) s = kendallLoss r s := by
  unfold anchorLoss kendallLoss
  apply sum_congr rfl
  intro p hp
  have hlt := (mem_filter.mp hp).2
  rw [endpoint_pairCode r (ne_of_lt hlt)]

theorem repaired_loss_le {m : ℕ} (g : Gall m) (r : Ranking m) :
    kendallLoss (repaired g) r ≤ anchorLoss g r := by
  unfold kendallLoss anchorLoss
  apply sum_le_sum
  intro p hp
  have hab : p.1 ≠ p.2 := ne_of_lt (mem_filter.mp hp).2
  simpa [pairCode, repaired] using repair_pair_loss m g.anchor (g.variable p.1)
    (g.variable p.2) (r.rank p.1).val (r.rank p.2).val
    (Nat.le_of_lt_succ (g.rank 0).isLt)
    (Nat.le_of_lt_succ (g.rank p.1.succ).isLt)
    (Nat.le_of_lt_succ (g.rank p.2.succ).isLt)
    (variable_ne_anchor g p.1) (variable_ne_anchor g p.2)
    (fun h => hab (variable_injective g h))

theorem endpoint_anchorScore {m : ℕ} (r : Ranking m) (profile : List (Ranking m)) :
    anchorScore (endpoint r) profile = kendallScore r profile := by
  unfold anchorScore kendallScore
  rw [show anchorLoss (endpoint r) = kendallLoss r from funext (endpoint_anchorLoss r)]

theorem repaired_score_le {m : ℕ} (g : Gall m) (profile : List (Ranking m)) :
    kendallScore (repaired g) profile ≤ anchorScore g profile := by
  induction profile with
  | nil => simp [kendallScore, anchorScore]
  | cons r rs ih =>
      simp only [kendallScore, anchorScore, List.map_cons, List.sum_cons] at *
      exact Nat.add_le_add (repaired_loss_le g r) ih

/-- Explicit many-one decision reduction. The external complexity input is
the published NP-completeness of Kemeny for four complete rankings. -/
theorem consensus_kemeny_reduction {m : ℕ} (profile : List (Ranking m)) (B : ℕ) :
    (∃ g : Gall m, fullScore (cloneSize m profile.length) g profile ≤
      cloneSize m profile.length * cloneSize m profile.length * B +
        residualCap m profile.length (cloneSize m profile.length)) ↔
    (∃ r : Ranking m, kendallScore r profile ≤ B) := by
  constructor
  · rintro ⟨g, hg⟩
    have ha := (fullScore_threshold_iff g profile B).mp hg
    exact ⟨repaired g, le_trans (repaired_score_le g profile) ha⟩
  · rintro ⟨r, hr⟩
    refine ⟨endpoint r, (fullScore_threshold_iff (endpoint r) profile B).mpr ?_⟩
    rwa [endpoint_anchorScore]

end GallConsensus
