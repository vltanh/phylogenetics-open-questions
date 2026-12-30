module

public import ConfidenceQDS.Recovery

@[expose] public section
namespace ConfidenceQDS

theorem neighborhood_from_cherries {E : Type*} (q : Fin 3) (y : Slot E → Fin 4)
    (hd : y none = q.castSucc)
    (hc : ∀ e, ∃ (s : Fin 3) (p : Placement), displaysTarget s p q ∧
      ∀ i, displaysPartner s p i (y (some (e,i)))) :
    ∃ a : E → Placement, y = neighborhood q a := by
  choose s p ht hp using hc
  refine ⟨p, ?_⟩
  funext j
  cases j with
  | none => exact hd
  | some v =>
    obtain ⟨e,i⟩ := v
    have he := (target_after_deletion (s e) (p e) q).mp (ht e)
    have hy := (partner_after_deletion _ _ _ _).mp (hp e i)
    rw [he] at hy
    exact hy.symm

theorem tree_recovery {A E X : Type*} [Fintype A] [Fintype E] [Fintype X] [DecidableEq X]
    (o : A → Fin 4 → X) (w : A → ℝ) (hw : ∀ j, 0 ≤ w j)
    (index : A → Slot E → A) (hi : ∀ t, Function.Injective (index t))
    (label : A → Slot E → Fin 3 → Fin 4) (y z r : A → Fin 3) (B : ℝ)
    (hd : ∀ t, localView (index t) (label t) z none = (z t).castSucc)
    (hc : ∀ t e, ∃ (s : Fin 3) (p : Placement), displaysTarget s p (z t) ∧
      ∀ i, displaysPartner s p i (localView (index t) (label t) z (some (e,i))))
    (hs : ∀ t, 2 * B < ∑ g, floorWeight (w ∘ index t) g)
    (hb : reportLoss w y z ≤ B)
    (hr : ∀ t, IsMinimum (w ∘ index t) (localView (index t) (label t) y) (r t)) :
    r = z ∧ quartetMatrix o r = quartetMatrix o z := by
  choose a ha using fun t => neighborhood_from_cherries _ _ (hd t) (hc t)
  exact matrix_recovery o w hw index hi label y z r a B ha
    (fun t => half_mass _ _ (hs t)) hb hr

theorem strict_certificate {E : Type*} [Fintype E] (w : Slot E → ℝ)
    (hw : ∀ j, 0 ≤ w j) (B : ℝ) (hs : Separable w B)
    (y : Slot E → Fin 4) (q : Fin 3) (a : E → Placement)
    (hb : totalLoss w y q a ≤ B) (r : Fin 3) (hne : r ≠ q) :
    B < localScore w y r := by
  exact lt_of_not_ge (fun h => hne (budget_implies_unique w hw B hs y r q h
    ((score_le_loss w y q a).trans hb)))

end ConfidenceQDS
