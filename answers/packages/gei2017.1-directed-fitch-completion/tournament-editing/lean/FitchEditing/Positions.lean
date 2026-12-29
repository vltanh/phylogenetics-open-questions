module

public import FitchEditing.Decode
public import FitchEditing.Main

@[expose] public section

namespace FitchEditing

open Finset
open scoped Classical
variable {V : Type} {R T : Rel V} {w : Weight V}

def someLeaf : (s : Shape) → s.Leaf
  | .tip => ()
  | .fork l _ => .inl (someLeaf l)

theorem tournament_ordered {s : Shape} (c : Cotree s) (h : Tournament c.arc) :
    c.Ordered := by
  induction c with
  | tip => trivial
  | @fork a b m l r il ir =>
    have hl := il (tournament_pull (Sum.inl : a.Leaf → (Shape.fork a b).Leaf)
      Sum.inl_injective _ h)
    have hr := ir (tournament_pull (Sum.inr : b.Leaf → (Shape.fork a b).Leaf)
      Sum.inr_injective _ h)
    have e := h.reverse (.inl (someLeaf a)) (.inr (someLeaf b)) (by simp)
    cases m
    · cases e
    · cases e
    · exact ⟨hl,hr⟩
    · exact ⟨hl,hr⟩

theorem zero_prefix (a b : ℕ) :
    List.replicate a (0 : ℕ) <+: List.replicate b 0 ↔ a ≤ b := by
  refine ⟨fun h => by simpa using h.length_le,fun h => ⟨List.replicate (b-a) 0,?_⟩⟩
  simp [List.replicate_append_replicate,Nat.add_sub_of_le h]

variable [Fintype V]

/-- `lem:positions` A permutation order has a marked-address witness. -/
theorem order_explained (p : Position V) : Explained (inOrder p) := by
  apply (addresses_iff _).mpr
  refine ⟨fun x => List.replicate (p x).val 0,fun x y => ?_⟩
  simp [zero_prefix,inOrder]

theorem order_tournament (p : Position V) : Tournament (inOrder p) := by
  refine ⟨fun x => by simp [inOrder],?_⟩
  intro x y h
  have ne := p.injective.ne h
  rcases ne.lt_or_gt with a|a
  · simp [inOrder,a,not_lt.mpr a.le]
  · simp [inOrder,a,not_lt.mpr a.le]

/-- `lem:positions` A nonempty ordering has an ordered cotree on bijectively labelled leaves. -/
theorem order_cotree [Nonempty V] (p : Position V) :
    ∃ (s : Shape) (lab : s.Leaf ≃ V) (c : Cotree s),
      c.Ordered ∧ ∀ x y, inOrder p (lab x) (lab y) = c.arc x y := by
  obtain ⟨s,lab,c,_,eq⟩ := (models_iff _).2.mp (order_explained p)
  refine ⟨s,lab,c,tournament_ordered _ ?_,eq⟩
  have same : pull lab (inOrder p) = c.arc := funext fun x => funext (eq x)
  rw [← same]
  exact tournament_pull lab lab.injective _ (order_tournament p)

theorem tournament_position (h : Tournament R)
    (tr : ∀ x y z, R x y = true → R y z = true → R x z = true) :
    ∃ p : Position V, R = inOrder p := by
  let before (x : V) := univ.filter (fun y => R y x)
  have lt (x : V) : (before x).card < Fintype.card V := by
    have sub : before x ⊂ univ :=
      ⟨subset_univ _,fun eq => by simpa [before,h.diagonal] using eq (mem_univ x)⟩
    simpa using card_lt_card sub
  let f (x : V) : Fin (Fintype.card V) := ⟨_,lt x⟩
  have strict (x y : V) (e : R x y) : f x < f y := by
    apply card_lt_card
    constructor
    · intro z hz
      exact mem_filter.mpr ⟨mem_univ _,tr z x y (mem_filter.mp hz).2 e⟩
    · intro le
      have a := le (show x ∈ before y from mem_filter.mpr ⟨mem_univ _,e⟩)
      simp [before,h.diagonal] at a
  have rev (x y : V) (ne : x ≠ y) (no : R x y = false) : f y < f x :=
    strict y x (by rw [h.reverse x y ne,no];rfl)
  have inj : Function.Injective f := by
    intro x y e
    by_contra ne
    cases a : R x y with
    | false => exact (rev x y ne a).ne e.symm
    | true => exact (strict _ _ a).ne e
  let p : Position V := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨inj,by simp⟩)
  refine ⟨p,?_⟩
  funext x y
  change R x y = decide (f x < f y)
  by_cases eq : x = y
  · subst y; simp [h.diagonal]
  cases a : R x y with
  | false => simp [not_lt.mpr (rev x y eq a).le]
  | true => simp [strict _ _ a]

/-- `lem:positions` Every ordered cotree with bijective labels gives a permutation. -/
theorem ordered_position {s : Shape} (lab : s.Leaf ≃ V) (c : Cotree s)
    (ho : c.Ordered) :
    ∃ p : Position V, ∀ i j, inOrder p (lab i) (lab j) = c.arc i j := by
  have h := tournament_pull lab.symm lab.symm.injective _ (ordered_tournament c ho)
  obtain ⟨p,e⟩ := tournament_position h
    (fun x y z => ordered_transitive c ho (lab.symm x) (lab.symm y) (lab.symm z))
  refine ⟨p,fun i j => ?_⟩
  rw [← e]
  simp [pull]

end FitchEditing
