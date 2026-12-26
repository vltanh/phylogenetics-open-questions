module
public import RFOrder.Shortcut
@[expose] public noncomputable section
namespace RFOrder
open Finset Relation
open scoped Classical

theorem symmetric {V W L : Type} [Fintype V] [Fintype W] [Fintype L]
    (G : Net V L) (H : Net W L) : twice G H = twice H G := by
  unfold twice
  apply sum_congr rfl
  intro c _
  exact Nat.add_comm _ _

theorem triangle {V W U L : Type} [Fintype V] [Fintype W] [Fintype U] [Fintype L]
    (G : Net V L) (H : Net W L) (K : Net U L) :
    twice G K ≤ twice G H + twice H K := by
  unfold twice
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro c _
  unfold gap
  omega

theorem zeroCounts {V W L : Type} [Fintype V] [Fintype W] [Fintype L]
    (G : Net V L) (H : Net W L) :
    twice G H = 0 ↔ ∀ c, (fiber G c).card = (fiber H c).card := by
  constructor
  · intro h c
    have lt : gap (fiber G c).card (fiber H c).card ≤ twice G H :=
      single_le_sum (f := fun s => gap (fiber G s).card (fiber H s).card)
        (fun _ _ => Nat.zero_le _) (mem_univ c)
    unfold gap at lt
    omega
  intro h
  apply sum_eq_zero
  intro c _
  simp only [gap, h c, Nat.sub_self, Nat.add_zero]

theorem mapPath {V W L : Type} (G : Net V L) (H : Net W L) (f : V → W)
    (edges : ∀ x y, G.arc x y → H.arc (f x) (f y)) (x y : V) (p : reach G x y) :
    reach H (f x) (f y) := by
  induction p with
  | refl => exact .refl
  | tail _ last ih => exact ih.tail (edges _ _ last)

theorem isometric {V W L : Type} [Fintype V] [Fintype W] [Fintype L]
    (G : Net V L) (H : Net W L) (iso : Iso G H) : twice G H = 0 := by
  obtain ⟨e,leaf,edge⟩ := iso
  have rev : ∀ u v, H.arc u v → G.arc (e.symm u) (e.symm v) := by
    intro u v h
    apply (edge _ _).mpr
    simpa using h
  have clEq : ∀ x, cl G x = cl H (e x) := by
    intro x
    ext i
    simp only [cl, mem_filter, mem_univ, true_and, ← leaf i]
    constructor
    · exact mapPath G H e (fun u v => (edge _ _).mp) x (G.tip i)
    intro h
    simpa using mapPath H G e.symm rev _ _ h
  apply (zeroCounts G H).mpr
  intro c
  apply card_bij (fun x _ => e x)
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _, (clEq x).symm.trans (mem_filter.mp hx).2⟩
  · exact fun _ _ _ _ eq => e.injective eq
  intro y hy
  obtain ⟨x,rfl⟩ := e.surjective y
  exact ⟨x,mem_filter.mpr ⟨mem_univ _, (clEq x).trans (mem_filter.mp hy).2⟩,rfl⟩

theorem separate {V W L : Type} [Fintype V] [Fintype W] [Fintype L]
    (G : Net V L) (H : Net W L) (p : PCC G) (q : PCC H)
    (m : V → Prop) (t : W → Prop)
    (agree : ∀ e : V ≃ W, sameOrder G H e → ∀ x, m x ↔ t (e x))
    (rg : Rule G m) (rh : Rule H t) (mg : completeMarks G m) (mh : completeMarks H t) :
    twice G H = 0 ↔ Iso G H := by
  refine ⟨fun hz => ?_, isometric G H⟩
  obtain ⟨e,codeEq⟩ := alignment G H p q ((zeroCounts G H).mp hz)
  obtain ⟨ord,leaf⟩ := transport G H p q e codeEq
  exact ⟨e,leaf,recover G H e ord m t (agree e ord) rg rh mg mh⟩

theorem mainResult {V W L : Type} [Fintype V] [Fintype W] [Fintype L]
    (G : Net V L) (H : Net W L) (p : PCC G) (q : PCC H)
    (redG : reduced G) (redH : reduced H)
    (rg : Rule G (token G)) (rh : Rule H (token H)) :
    twice G H = 0 ↔ Iso G H := by
  exact separate G H p q (token G) (token H) (transferToken G H)
    rg rh (forced G redG) (forced H redH)

theorem semiRegular {V W L : Type} [Fintype V] [Fintype W] [Fintype L]
    (G : Net V L) (H : Net W L) (p : PCC G) (q : PCC H)
    (freeG : ∀ x y, ¬ extra G x y) (freeH : ∀ x y, ¬ extra H x y) :
    twice G H = 0 ↔ Iso G H := by
  have empty : ∀ {A : Type} (K : Net A L), (∀ x y, ¬ extra K x y) → Rule K (fun _ => False) := by
    intro A K h
    exact ⟨fun x y he => (h x y he).elim, fun x y he => (h x y he).elim,
      fun x y _ he => (h x y he).elim⟩
  exact separate G H p q (fun _ => False) (fun _ => False) (fun _ _ _ => Iff.rfl)
    (empty G freeG) (empty H freeH) (fun _ h => h.elim) (fun _ h => h.elim)

end RFOrder
