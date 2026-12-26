module
public import WernQuartets.Gaps
public import WernQuartets.Supported
import Mathlib.Tactic
@[expose] public noncomputable section
namespace WernQuartets
open Finset
open scoped Classical
namespace LocalRanks

private lemma gap_le {n : ℕ} (h : 6 ≤ n) {p q : Placement n}
    (eq : placementProfile p = placementProfile q) {x : Fin n} (hx : x.val < 2) :
    (if x.val = 0 then p.leftGap else p.rightGap) ≤
      (if x.val = 0 then q.leftGap else q.rightGap) := by
  by_contra! bad
  have hq : 1 ≤ (if x.val = 0 then q.leftGap else q.rightGap) := by
    have := q.left_pos
    have := q.left_le_right
    split <;> omega
  have hp : (if x.val = 0 then p.leftGap else p.rightGap) < n-2 := by
    have := p.left_le_right
    have := p.right_lt
    split <;> omega
  obtain ⟨i,hi',lt,le⟩ := witness_index hq bad hp
  have test := (gap_test h q hx hi').mpr lt
  rw [← eq, gap_test h p hx hi'] at test
  exact lt_irrefl _ (lt_of_lt_of_le test le)

end LocalRanks

open LocalRanks

lemma placement_inj {n : ℕ} (h : 6 ≤ n) : Function.Injective (placementProfile (ell := n)) := by
  intro p q eq
  have gaps (x : Fin n) (hx : x.val < 2) :
      (if x.val = 0 then p.leftGap else p.rightGap) =
        (if x.val = 0 then q.leftGap else q.rightGap) :=
    le_antisymm (gap_le h eq hx) (gap_le h eq.symm hx)
  have left : p.leftGap = q.leftGap := by
    simpa [botA] using gaps (botA h) (by simp [botA])
  have right : p.rightGap = q.rightGap := by
    simpa [botB] using gaps (botB h) (by simp [botB])
  have ch : p.cherry = q.cherry := by
    have iff : p.cherry = true ↔ q.cherry = true := by
      rw [← cherry_test h p, eq, cherry_test h q]
    exact Bool.eq_iff_iff.mpr iff
  cases p
  cases q
  congr

lemma placement_good {n : ℕ} (_h : 6 ≤ n) (p : Placement n) :
    Coherent (resolve (placementProfile p)) ∧ placementProfile p ⊆ cycleSupport n := by
  exact ⟨coherent_placement p, support_placement p⟩

lemma placement_complete {n : ℕ} (h : 6 ≤ n) (Q : Profile n) (co : Coherent (resolve Q))
    (sub : Q ⊆ cycleSupport n) : ∃ p : Placement n, placementProfile p = Q := by
  obtain ⟨p,hc,cuts⟩ := choose_placement h sub co
  have all {a b c d : Fin n} (ap : Apart a b c d)
      (e : resolve (placementProfile p) a b c d) : resolve Q a b c d :=
    reconstruct co (least_rank h p) (most_rank h p)
      (strict_rule h sub co hc cuts) (equal_rule h co hc) (no_triple p) ap
      ((resolve_shape p ap).mp e)
  refine ⟨p, ?_⟩
  ext q
  have ap := apart_quartet q
  rw [← resolve_mem (placementProfile p) q, ← resolve_mem Q q]
  refine ⟨all ap, ?_⟩
  intro e
  rcases (coherent_placement p).total ap with f | f | f
  · exact f
  · exact (co.thin ap e (all (by grind [Apart]) f)).elim
  · exact (exclude co ap e (all (by grind [Apart]) f)).elim

end WernQuartets
