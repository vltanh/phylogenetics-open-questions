module

public import RobustOrientations.Main
public import Mathlib

public section
namespace RobustOrientations

variable {V E : Type} [DecidableEq E] (G : Graph V E) (d : E → Bool)

private theorem tail_rev (e : E) : G.tail (flip d {e}) e = G.head d e := by
  cases h : d e <;> simp [Graph.tail,Graph.head,flip,h]

private theorem head_rev (e : E) : G.head (flip d {e}) e = G.tail d e := by
  cases h : d e <;> simp [Graph.tail,Graph.head,flip,h]

private theorem reversal_blocks (e : E) (h : Ranked G (flip d {e})) :
    ¬Relation.TransGen (OtherArc G d e) (G.tail d e) (G.head d e) := by
  obtain ⟨r,hr⟩ := h
  have along {x y : V} (hxy : OtherArc G d e x y) : r x < r y := by
    obtain ⟨f,hf,rfl,rfl⟩ := hxy
    simpa [Graph.tail,Graph.head,flip,hf] using hr f
  have path {x y : V} (hxy : Relation.TransGen (OtherArc G d e) x y) : r x < r y := by
    induction hxy with
    | single h => exact along h
    | tail _ h ih => exact ih.trans (along h)
  have hrev := hr e
  rw [tail_rev,head_rev] at hrev
  exact fun h => (path h).not_ge hrev.le

variable [Fintype V]

theorem single_iff (e : E) (h : Ranked G d) :
    Ranked G (flip d {e}) ↔
      ¬Relation.TransGen (OtherArc G d e) (G.tail d e) (G.head d e) := by
  classical
  refine ⟨reversal_blocks G d e,?_⟩
  intro no
  obtain ⟨r,hr⟩ := h
  let hit (v : V) := G.tail d e = v ∨ Relation.TransGen (OtherArc G d e) (G.tail d e) v
  have start : hit (G.tail d e) := Or.inl rfl
  have stop : ¬ hit (G.head d e) := by
    rintro (he | hp)
    · exact (hr e).ne (congrArg r he)
    · exact no hp
  obtain ⟨a,ha⟩ := (Set.finite_range r).bddBelow
  obtain ⟨b,hb⟩ := (Set.finite_range r).bddAbove
  let u (v : V) := if hit v then r v - a + 1 else r v - b
  have cross {x y : V} (hx : ¬ hit x) (hy : hit y) : u x < u y := by
    simp only [u, ite_eq_left hy, ite_eq_right hx]
    have lo : a ≤ r y := ha ⟨y,rfl⟩
    have hi : r x ≤ b := hb ⟨x,rfl⟩
    linarith
  refine ⟨u,fun f => ?_⟩
  by_cases he : f = e
  · subst f
    rw [tail_rev,head_rev]
    exact cross stop start
  have keep : hit (G.tail d f) → hit (G.head d f) := by
    have edge : OtherArc G d e (G.tail d f) (G.head d f) := ⟨f,he,rfl,rfl⟩
    rintro (hstart | hp)
    · exact Or.inr (hstart.symm ▸ Relation.TransGen.single edge)
    · exact Or.inr (hp.tail edge)
  have old : u (G.tail d f) < u (G.head d f) := by
    by_cases hx : hit (G.tail d f)
    · simpa [u,hx,keep hx] using hr f
    by_cases hy : hit (G.head d f)
    · exact cross hx hy
    · simpa [u,hx,hy] using hr f
  simpa [Graph.tail,Graph.head,flip,he] using old

theorem robust_one_iff :
    Robust G d 1 ↔ Ranked G d ∧ Nontransitive G d := by
  constructor
  · intro h
    have r : Ranked G d := by simpa using h ∅ (by simp)
    exact ⟨r,fun e => (single_iff G d e r).mp (h {e} (by simp))⟩
  · rintro ⟨r,h⟩ A ha
    by_cases he : A.card = 0
    · simpa [Finset.card_eq_zero.mp he] using r
    obtain ⟨e,rfl⟩ := Finset.card_eq_one.mp (show A.card = 1 by omega)
    exact (single_iff G d e r).mpr (h e)

theorem exists_nontransitive (s t : V) :
    (∃ d : E → Bool, ST G d s t ∧ Robust G d 1) ↔
      (∃ d : E → Bool, ST G d s t ∧ Nontransitive G d) := by
  constructor
  · rintro ⟨a,hst,h⟩
    exact ⟨a,hst,((robust_one_iff G a).mp h).2⟩
  · rintro ⟨a,hst,h⟩
    exact ⟨a,hst,(robust_one_iff G a).mpr ⟨hst.2,h⟩⟩

end RobustOrientations
