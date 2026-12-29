module

public import RootedEdgeSupport.Alignment
public import RootedEdgeSupport.Metric

@[expose] public section

noncomputable section

namespace RootedEdgeSupport

universe u v w


namespace Net

open Finset

variable {A : Type u}


variable [DecidableEq A]

theorem graph_root_metric {A : Type u} [DecidableEq A] {R : Type v} [DecidableEq R]
    (P : R → Topology A) (b : ℕ) (pos : 0 < b) :
    IsNatMetric (liftDistance P (capped distance b)) := by
  exact lift_metric _ _ (charge_metric _ topology_metric b pos)

theorem edit_criterion {A : Type u} [DecidableEq A] {R : Type v} [DecidableEq R]
    (P : R → Topology A) (b : ℕ) (pos : 0 < b) (r s : R) (ne : r ≠ s)
    (G H : Graph A) (g : P r = topology G) (h : P s = topology H) :
    liftDistance P (capped distance b) r s = 1 ↔
    ∃ p : Renaming, (names p G \ H).card ≤ b ∧ (H \ names p G).card ≤ b := by
  rw [uniform_response _ _ topology_metric _ pos _ _ ne,g,h,(align_once G H).1]
  constructor
  · intro le
    obtain ⟨p,e⟩ := some_action G H
    exact ⟨p,max_le_iff.mp (e.trans_le le)⟩
  · rintro ⟨p,hp⟩
    exact (upper G H p).trans (max_le_iff.mpr hp)

lemma pair_diff (G H : Graph A) (x y : Token A) :
    ((G ∪ {x,y}) \ (G ∪ H)).card ≤ 2 := by
  have sub : (G ∪ {x,y}) \ (G ∪ H) ⊆ ({x,y} : Graph A) := by
    intro t ht
    obtain ⟨e,f⟩ := mem_sdiff.mp ht
    exact (mem_union.mp e).resolve_left (fun h => f (mem_union.mpr (Or.inl h)))
  exact (card_le_card sub).trans ((card_insert_le _ _).trans (by simp))

theorem two_replacements {A : Type u} [DecidableEq A] {R : Type v} [DecidableEq R]
    (P : R → Topology A) (r s : R) (ne : r ≠ s)
    (G : Graph A) (a b c d : Token A)
    (g : P r = topology (G ∪ {a,b})) (h : P s = topology (G ∪ {c,d})) :
    liftDistance P (capped distance 2) r s = 1 := by
  rw [edit_criterion _ _ (by decide) _ _ ne _ _ g h]
  exact ⟨Equiv.refl _, by rw [names_refl];exact ⟨pair_diff _ _ _ _,pair_diff _ _ _ _⟩⟩

end Net

end RootedEdgeSupport
