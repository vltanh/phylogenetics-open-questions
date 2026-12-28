module
public import RFOrder.Metric
@[expose] public noncomputable section
namespace RFOrder
open Finset Relation
open scoped Classical

theorem orderCode {V W L : Type} [Fintype V] [Fintype W] [Fintype L]
    (G : Net V L) (H : Net W L) (e : V ≃ W) (ord : sameOrder G H e)
    (lab : ∀ i, e (G.tip i) = H.tip i) (x : V) :
    code H (e x) = code G x := by
  have eq : ∀ y, cl H (e y) = cl G y := by
    intro y
    ext i
    simp only [cl, mem_filter, mem_univ, true_and, ← lab i]
    exact (ord _ _).symm
  have mem : ∀ y, y ∈ below G x ↔ e y ∈ below H (e x) := by
    intro y
    simp only [below, fiber, mem_filter, mem_univ, true_and, eq, ne_eq, e.injective.eq_iff,
      ord x y]
  apply Prod.ext (eq x)
  change (below H (e x)).card = (below G x).card
  symm
  apply card_bij (fun y _ => e y) (fun y => (mem y).mp) (fun _ _ _ _ h => e.injective h)
  intro w hw
  obtain ⟨y,rfl⟩ := e.surjective w
  exact ⟨y,(mem y).mpr hw,rfl⟩

theorem orderZero {V W L : Type} [Fintype V] [Fintype W] [Fintype L]
    (G : Net V L) (H : Net W L) (e : V ≃ W) (ord : sameOrder G H e)
    (lab : ∀ i, e (G.tip i) = H.tip i) : twice G H = 0 := by
  apply (zeroCounts G H).mpr
  intro c
  have mem : ∀ y, y ∈ fiber G c ↔ e y ∈ fiber H c := by
    intro y
    simp only [fiber, mem_filter, mem_univ, (Prod.mk.inj (orderCode G H e ord lab y)).1]
  apply card_bij (fun y _ => e y) (fun y => (mem y).mp) (fun _ _ _ _ h => e.injective h)
  intro w hw
  obtain ⟨y,rfl⟩ := e.surjective w
  exact ⟨y,(mem y).mpr hw,rfl⟩

theorem exactTest {V W L : Type} [Fintype V] [Fintype W] [Fintype L]
    (G : Net V L) (H : Net W L) (p : PCC G) (q : PCC H) :
    (twice G H = 0 → Iso G H) ↔
    ∀ e : V ≃ W, sameOrder G H e → (∀ i, e (G.tip i) = H.tip i) →
      ∀ x y, extra G x y ↔ extra H (e x) (e y) := by
  constructor
  · intro sep e ord lab
    obtain ⟨f,fl,fa⟩ := sep (orderZero G H e ord lab)
    have rev : ∀ u v, H.arc u v → G.arc (f.symm u) (f.symm v) := by
      intro u v h
      apply (fa _ _).mpr
      simpa using h
    have fo : sameOrder G H f := by
      intro x y
      refine ⟨mapPath G H f (fun a b => (fa a b).mp) x y, ?_⟩
      intro path
      simpa using mapPath H G f.symm rev _ _ path
    have ef : e = f := by
      ext x
      exact inject H q ((orderCode G H e ord lab x).trans (orderCode G H f fo fl x).symm)
    subst f
    intro x y
    rw [extra, extra, fa, transferCover G H e ord]
  intro same hz
  obtain ⟨e,he⟩ := alignment G H p q ((zeroCounts G H).mp hz)
  obtain ⟨ord,lab⟩ := transport G H p q e he
  refine ⟨e,lab,fun x y => ?_⟩
  by_cases h : cover G x y
  · exact iff_of_true (coverArc _ _ _ h) (coverArc _ _ _ ((transferCover G H e ord x y).mp h))
  have no := mt (transferCover G H e ord x y).mpr h
  simpa only [extra, h, no, not_false_eq_true, and_true] using same e ord lab x y

theorem semiRegular {V W L : Type} [Fintype V] [Fintype W] [Fintype L]
    (G : Net V L) (H : Net W L) (p : PCC G) (q : PCC H)
    (freeG : ∀ x y, ¬ extra G x y) (freeH : ∀ x y, ¬ extra H x y) :
    twice G H = 0 ↔ Iso G H := by
  refine ⟨(exactTest G H p q).mpr ?_,isometric G H⟩
  intro e _ _ x y
  exact iff_of_false (freeG x y) (freeH _ _)

end RFOrder
