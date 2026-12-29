module
public import RFOrder.Order
@[expose] public noncomputable section
namespace RFOrder
open Finset Relation
open scoped Classical

theorem criterion {V L : Type} (G : Net V L) (m : V → Prop) (r : Rule G m)
    (allm : completeMarks G m) (x y : V) :
    extra G x y ↔ m y ∧ (¬ ∃ z, extra G y z) ∧ m x ∧ reach G x y ∧ x ≠ y ∧
      ∀ z, m z → reach G z y → z ≠ y → reach G z x := by
  constructor
  · intro h
    exact ⟨(r.ends x y h).2, fun ⟨z,hz⟩ => r.stop x y z h hz, (r.ends x y h).1,
      .single h.1, G.proper x y h.1, r.nearest x y h⟩
  rintro ⟨my,no,mx,xy,ne,minimal⟩
  obtain ⟨u,hu⟩ := (allm y my).resolve_left no
  have xu := r.nearest u y hu x mx xy ne
  have ux := minimal u (r.ends u y hu).1 (.single hu.1) (G.proper _ _ hu.1)
  rw [G.anti _ _ xu ux]
  exact hu

theorem shortcuts {V W L : Type} [Fintype V]
    (G : Net V L) (H : Net W L) (e : V ≃ W) (ord : sameOrder G H e)
    (m : V → Prop) (t : W → Prop) (agree : ∀ x, m x ↔ t (e x))
    (rg : Rule G m) (rh : Rule H t) (mg : completeMarks G m) (mh : completeMarks H t)
    (x y : V) : extra G x y ↔ extra H (e x) (e y) := by
  have go : ∀ n x y, size G y < n → (extra G x y ↔ extra H (e x) (e y)) := by
    intro n
    induction n with
    | zero => intro x y h; omega
    | succ n ih =>
      intro a b bound
      have out : (∃ z, extra G b z) ↔ ∃ z, extra H (e b) z := by
        constructor
        · rintro ⟨z,h⟩
          have lt := smaller G b z (.single h.1) (G.proper _ _ h.1)
          exact ⟨e z,(ih b z (by omega)).mp h⟩
        rintro ⟨w,h⟩
        obtain ⟨z,rfl⟩ := e.surjective w
        have ne : b ≠ z := fun eq => H.proper _ _ h.1 (congrArg e eq)
        have lt := smaller G b z ((ord b z).mpr (.single h.1)) ne
        exact ⟨z, (ih b z (by omega)).mpr h⟩
      rw [criterion G m rg mg, criterion H t rh mh, agree b, agree a, out, ord a b,
        ne_eq, ne_eq, e.injective.eq_iff]
      refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
        and_congr_right fun _ => and_congr_right fun _ => ?_
      constructor
      · intro h w mark p ne
        obtain ⟨z,rfl⟩ := e.surjective w
        exact (ord z a).mp (h z ((agree z).mpr mark) ((ord z b).mpr p)
          (fun eq => ne (congrArg e eq)))
      intro h z mark p ne
      exact (ord z a).mpr (h _ ((agree z).mp mark) ((ord z b).mp p)
        (fun eq => ne (e.injective eq)))
  exact go (size G y + 1) x y (by omega)

theorem recover {V W L : Type} [Fintype V]
    (G : Net V L) (H : Net W L) (e : V ≃ W) (ord : sameOrder G H e)
    (m : V → Prop) (t : W → Prop) (agree : ∀ x, m x ↔ t (e x))
    (rg : Rule G m) (rh : Rule H t) (mg : completeMarks G m) (mh : completeMarks H t)
    (x y : V) : G.arc x y ↔ H.arc (e x) (e y) := by
  by_cases h : cover G x y
  · exact iff_of_true (coverArc _ _ _ h) (coverArc _ _ _ ((transferCover G H e ord x y).mp h))
  have no := mt (transferCover G H e ord x y).mpr h
  simpa only [extra, h, no, not_false_eq_true, and_true] using
    shortcuts G H e ord m t agree rg rh mg mh x y

end RFOrder
