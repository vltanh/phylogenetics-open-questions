module

public import LogDetAnomalies.RouteDefs
public import LogDetAnomalies.Network

@[expose] public section

namespace LogDetAnomalies
open Finset

theorem finish_time {E : Type*} {a b : E → ℝ} {R t : ℝ} {L : List E}
    (h : chronological a b R t L) : t ≤ R := by
  induction L generalizing t with
  | nil => exact h
  | cons e es ih =>
    obtain ⟨h1,h2,h3⟩ := h
    exact (h1.trans h2.le).trans (ih h3)

private theorem decay_order {s a b : ℝ} (hs : 0 < s) (h : a ≤ b) :
    Real.exp (-s * b) ≤ Real.exp (-s * a) :=
  Real.exp_le_exp.mpr (by nlinarith)

theorem path_bounds {E : Type*} [DecidableEq E] (a b k : E → ℝ) (s O R : ℝ)
    (hs : 0 < s) (hk : ∀ e, 0 < k e) (hO : 0 < O) (hR : O ≤ Real.exp (-s * R))
    (t : ℝ) (ht : 0 ≤ t) (V : Finset E) (L : List E) (hl : chronological a b R t L) :
    O ≤ pathValue a b k s O V L ∧ pathValue a b k s O V L ≤ Real.exp (-s * t) := by
  induction L generalizing t with
  | nil => exact ⟨le_rfl, hR.trans (decay_order hs hl)⟩
  | cons e es ih =>
    obtain ⟨ha,hab,h⟩ := hl
    have ht' := ht.trans ha
    obtain ⟨lo,hi⟩ := ih _ (ht'.trans hab.le) h
    have hp := stage_bounds hs (hk e) ht' hab (hO.le.trans lo) hi
    rw [pathValue]
    dsimp only
    split
    · exact ⟨lo.trans hp.1.le,hp.2.1.trans (decay_order hs ha)⟩
    · exact ⟨lo,hi.trans (decay_order hs (ha.trans hab.le))⟩

theorem path_comparison {E : Type*} [DecidableEq E] (a b k : E → ℝ) (s O R : ℝ)
    (hs : 0 < s) (hk : ∀ e, 0 < k e) (hO : 0 < O) (hR : O ≤ Real.exp (-s * R))
    (t : ℝ) (ht : 0 ≤ t) (V W : Finset E) (L : List E) (hl : chronological a b R t L)
    (sub : ∀ e ∈ L, e ∈ V → e ∈ W) :
    pathValue a b k s O V L ≤ pathValue a b k s O W L := by
  induction L generalizing t with
  | nil => exact le_rfl
  | cons e es ih =>
    obtain ⟨ha,hab,h⟩ := hl
    have ht' := (ht.trans ha).trans hab.le
    have hle := ih _ ht' h (fun x hx => sub x (List.mem_cons_of_mem _ hx))
    obtain ⟨lo,hi⟩ := path_bounds a b k s O R hs hk hO hR _ ht' W es h
    have hp := stage_bounds hs (hk e) (ht.trans ha) hab (hO.le.trans lo) hi
    have hv := (survival_bounds (hk e) hab).1
    simp only [pathValue]
    by_cases hV : e ∈ V
    · have hW := sub e List.mem_cons_self hV
      simp only [hV,hW,↓reduceIte,stage]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hle hv.le)
    · simp only [hV,↓reduceIte]
      split
      · exact hle.trans hp.1.le
      · exact hle

end LogDetAnomalies
