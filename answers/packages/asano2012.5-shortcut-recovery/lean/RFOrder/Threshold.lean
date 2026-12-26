module
public import RFOrder.Pair
@[expose] public noncomputable section
namespace RFOrder
open Finset Relation
open scoped Classical

lemma simulated (b c : Bool) (x y : Node) (h : reach (sample b) x y) :
    reach (sample c) x y := by
  have replaceEdge : ∀ i j u v, edge i u v = true → edge j u v = true ∨
      (edge j u 3 = true ∧ edge j 3 v = true) := by decide
  induction h with
  | refl => exact .refl
  | tail _ last ih =>
    rcases replaceEdge b c _ _ last with hx|⟨ht,hu⟩
    · exact ih.tail hx
    exact (ih.tail ht).tail hu

theorem collision :
    ∃ G H : Net (Fin 9) (Fin 4), family G 2 ∧ family H 2 ∧ twoParents G ∧
      twoParents H ∧ twice G H = 0 ∧ ¬ Iso G H := by
  have ord : sameOrder (sample false) (sample true) (Equiv.refl Node) :=
    fun x y => ⟨simulated false true x y,simulated true false x y⟩
  have leaf : ∀ i, (Equiv.refl Node) ((sample false).tip i) = (sample true).tip i := fun _ => rfl
  refine ⟨sample false,sample true,member false,member true,binaryIn false,binaryIn true,
    orderZero _ _ _ ord leaf,?_⟩
  intro iso
  have matchExtra := (exactTest _ _ (comparable _ (tcSample false))
    (comparable _ (tcSample true))).mp (fun _ => iso) _ ord leaf 1 4
  have shortcut : extra (sample false) 1 4 := by
    refine ⟨rfl,fun c => ?_⟩
    have h := c.2.2 3 (.single rfl) (.single rfl)
    exact (by decide : ¬((1 : Node) = 3 ∨ (3 : Node) = 4)) h
  have absent : edge true 1 4 ≠ true := by decide
  exact absent (matchExtra.mp shortcut).1

lemma enlarge {V L : Type} (G : Net V L) {a b : ℕ} (ab : a ≤ b) (mem : family G a) :
    family G b := by
  obtain ⟨r,l,h,t,c,f⟩ := mem
  exact ⟨r,l,h,t,c,fun x hx s hs => (f x hx s hs).trans ab⟩

theorem threshold (d : ℕ) :
    (∀ {V W L : Type} [Fintype V] [Fintype W] [Fintype L] (G : Net V L) (H : Net W L),
      family G d → family H d → (twice G H = 0 ↔ Iso G H)) ↔ d ≤ 1 := by
  constructor
  · intro all
    by_contra h
    have le : 2 ≤ d := by omega
    obtain ⟨G,H,g,k,_,_,hz,no⟩ := collision
    exact no ((all G H (enlarge G le g) (enlarge H le k)).mp hz)
  intro h V W L _ _ _ G H g k
  obtain ⟨_,_,_,tg,⟨u,gu⟩,bg⟩ := enlarge G h g
  obtain ⟨_,_,_,th,⟨v,hv⟩,bh⟩ := enlarge H h k
  exact timedMetric G H tg th u v gu hv (unary G tg bg) (unary H th bh)

end RFOrder
