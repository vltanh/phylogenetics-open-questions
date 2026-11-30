module

public import BinetCounts.Defs

@[expose] public section

namespace BinetCounts

variable (F H : ℕ → Type)

abbrev TaggedLow := (Σ i, F i) ⊕ SerialTree (Σ i, H i) (Σ i, F i)
abbrev TaggedHigh := (Σ i, H i) ⊕ SerialTree (Σ i, H i) (Σ i, F i)

/-- Actual terminal factor labels in left-to-right series order. -/
def SerialTree.word : SerialTree (Σ i, H i) (Σ i, F i) → List ℕ
  | .node l r =>
      (match l with | .inl x => [x.1] | .inr t => t.word) ++
      (match r with | .inl x => [x.1] | .inr t => t.word)

def lowWord : TaggedLow F H → List ℕ
  | .inl x => [x.1]
  | .inr t => t.word

def highWord : TaggedHigh F H → List ℕ
  | .inl x => [x.1]
  | .inr t => t.word

/-- Fibres of the concrete bracketing grammar, not of a numerical recurrence. -/
abbrev LowFibre (w : List ℕ) := {x : TaggedLow F H // lowWord F H x = w}
abbrev HighFibre (w : List ℕ) := {x : TaggedHigh F H // highWord F H x = w}
abbrev TreeFibre (w : List ℕ) :=
  {x : SerialTree (Σ i, H i) (Σ i, F i) // x.word = w}

 theorem treeWord_length (t : SerialTree (Σ i, H i) (Σ i, F i)) :
    2 ≤ t.word.length := by
  cases t with
  | node l r =>
      cases l with
      | inl x =>
          cases r with
          | inl y => simp [SerialTree.word]
          | inr s =>
              have ih := treeWord_length s
              simp only [SerialTree.word, List.length_append, List.length_singleton]
              omega
      | inr s =>
          have ih := treeWord_length s
          cases r with
          | inl y =>
              simp only [SerialTree.word, List.length_append, List.length_singleton]
              omega
          | inr t =>
              have jt := treeWord_length t
              simp only [SerialTree.word, List.length_append]
              omega
termination_by sizeOf t

 theorem lowWord_pos (x : TaggedLow F H) : 0 < (lowWord F H x).length := by
  cases x with
  | inl a => simp [lowWord]
  | inr t => exact lt_of_lt_of_le (by omega) (treeWord_length F H t)

 theorem highWord_pos (x : TaggedHigh F H) : 0 < (highWord F H x).length := by
  cases x with
  | inl a => simp [highWord]
  | inr t => exact lt_of_lt_of_le (by omega) (treeWord_length F H t)

/-- A one-factor ordinary fibre contains only the actual ordinary decorations. -/
 def lowSingletonEquiv (i : ℕ) : F i ≃ LowFibre F H [i] :=
  Equiv.ofBijective (fun x => ⟨Sum.inl ⟨i, x⟩, rfl⟩) (by
    constructor
    · intro x y h
      have h' := Sum.inl.inj (congrArg Subtype.val h)
      cases h'
      rfl
    · rintro ⟨x, hx⟩
      cases x with
      | inl pair =>
          rcases pair with ⟨j, x⟩
          have hj : j = i := by simpa [lowWord] using hx
          subst j
          exact ⟨x, rfl⟩
      | inr t =>
          have ht := treeWord_length F H t
          have he : t.word.length = 1 := by simpa [lowWord] using congrArg List.length hx
          omega)

 def highSingletonEquiv (i : ℕ) : H i ≃ HighFibre F H [i] :=
  Equiv.ofBijective (fun x => ⟨Sum.inl ⟨i, x⟩, rfl⟩) (by
    constructor
    · intro x y h
      have h' := Sum.inl.inj (congrArg Subtype.val h)
      cases h'
      rfl
    · rintro ⟨x, hx⟩
      cases x with
      | inl pair =>
          rcases pair with ⟨j, x⟩
          have hj : j = i := by simpa [highWord] using hx
          subst j
          exact ⟨x, rfl⟩
      | inr t =>
          have ht := treeWord_length F H t
          have he : t.word.length = 1 := by simpa [highWord] using congrArg List.length hx
          omega)

 def treeLowEquiv (w : List ℕ) (hw : 2 ≤ w.length) :
    TreeFibre F H w ≃ LowFibre F H w :=
  Equiv.ofBijective (fun x => ⟨Sum.inr x.1, x.2⟩) (by
    constructor
    · intro x y h
      apply Subtype.ext
      exact Sum.inr.inj (congrArg Subtype.val h)
    · rintro ⟨x, hx⟩
      cases x with
      | inl pair =>
          have he : w.length = 1 := by simpa [lowWord] using
            (congrArg List.length hx).symm
          omega
      | inr t => exact ⟨⟨t, hx⟩, rfl⟩)

 def treeHighEquiv (w : List ℕ) (hw : 2 ≤ w.length) :
    TreeFibre F H w ≃ HighFibre F H w :=
  Equiv.ofBijective (fun x => ⟨Sum.inr x.1, x.2⟩) (by
    constructor
    · intro x y h
      apply Subtype.ext
      exact Sum.inr.inj (congrArg Subtype.val h)
    · rintro ⟨x, hx⟩
      cases x with
      | inl pair =>
          have he : w.length = 1 := by simpa [highWord] using
            (congrArg List.length hx).symm
          omega
      | inr t => exact ⟨⟨t, hx⟩, rfl⟩)

/-- A root cut is indexed by its left length minus one. -/
abbrev RootChoices (w : List ℕ) :=
  Σ k : Fin (w.length - 1),
    HighFibre F H (w.take (k.1 + 1)) × LowFibre F H (w.drop (k.1 + 1))

 def splitRoot (w : List ℕ) (x : TreeFibre F H w) : RootChoices F H w := by
  rcases x with ⟨.node l r, hx⟩
  have hlen : (highWord F H l).length + (lowWord F H r).length = w.length := by
    simpa [SerialTree.word, highWord, lowWord] using congrArg List.length hx
  have hl := highWord_pos F H l
  have hr := lowWord_pos F H r
  let k : Fin (w.length - 1) := ⟨(highWord F H l).length - 1, by omega⟩
  have hk : k.1 + 1 = (highWord F H l).length := by dsimp [k]; omega
  refine ⟨k, ⟨l, ?_⟩, ⟨r, ?_⟩⟩
  · rw [← hx]
    change highWord F H l = (highWord F H l ++ lowWord F H r).take (k.1 + 1)
    rw [hk]
    simp
  · rw [← hx]
    change lowWord F H r = (highWord F H l ++ lowWord F H r).drop (k.1 + 1)
    rw [hk]
    simp

 def joinRoot (w : List ℕ) (x : RootChoices F H w) : TreeFibre F H w :=
  ⟨.node x.2.1.1 x.2.2.1, by
    change highWord F H x.2.1.1 ++ lowWord F H x.2.2.1 = w
    rw [x.2.1.2, x.2.2.2]
    exact List.take_append_drop _ _⟩

 theorem join_splitRoot (w : List ℕ) (x : TreeFibre F H w) :
    joinRoot F H w (splitRoot F H w x) = x := by
  rcases x with ⟨.node l r, hx⟩
  rfl

 theorem split_joinRoot (w : List ℕ) (x : RootChoices F H w) :
    splitRoot F H w (joinRoot F H w x) = x := by
  rcases x with ⟨k, ⟨l, hl⟩, ⟨r, hr⟩⟩
  have hk : k.1 + 1 ≤ w.length := by have := k.2; omega
  have hlen : (highWord F H l).length = k.1 + 1 := by
    rw [hl, List.length_take, Nat.min_eq_left hk]
  have hk' : (splitRoot F H w (joinRoot F H w
      ⟨k, ⟨l, hl⟩, ⟨r, hr⟩⟩)).1 = k := by
    apply Fin.ext
    change (highWord F H l).length - 1 = k.1
    omega
  apply Sigma.ext hk'
  cases hk'
  rfl

/-- The actual, unrestricted decorated bracketing fibre is the disjoint union
of its root-cut products. -/
 def treeRootEquiv (w : List ℕ) : TreeFibre F H w ≃ RootChoices F H w where
  toFun := splitRoot F H w
  invFun := joinRoot F H w
  left_inv := join_splitRoot F H w
  right_inv := split_joinRoot F H w

 def lowRootEquiv (w : List ℕ) (hw : 2 ≤ w.length) :
    LowFibre F H w ≃ RootChoices F H w :=
  (treeLowEquiv F H w hw).symm.trans (treeRootEquiv F H w)

 theorem fibre_finite [∀ i, Finite (F i)] [∀ i, Finite (H i)] (w : List ℕ) :
    Finite (LowFibre F H w) ∧ Finite (HighFibre F H w) := by
  classical
  cases w with
  | nil =>
      haveI : IsEmpty (LowFibre F H []) := ⟨by
        rintro ⟨x, hx⟩
        have hp := lowWord_pos F H x
        rw [hx] at hp
        simp at hp⟩
      haveI : IsEmpty (HighFibre F H []) := ⟨by
        rintro ⟨x, hx⟩
        have hp := highWord_pos F H x
        rw [hx] at hp
        simp at hp⟩
      exact ⟨inferInstance, inferInstance⟩
  | cons a tail =>
      cases tail with
      | nil =>
          exact ⟨Finite.of_injective (lowSingletonEquiv F H a).symm
              (lowSingletonEquiv F H a).symm.injective,
            Finite.of_injective (highSingletonEquiv F H a).symm
              (highSingletonEquiv F H a).symm.injective⟩
      | cons b rest =>
          let w := a :: b :: rest
          haveI : ∀ k : Fin (w.length - 1), Finite
              (HighFibre F H (w.take (k.1 + 1))) := fun k =>
            (fibre_finite F H (w.take (k.1 + 1))).2
          haveI : ∀ k : Fin (w.length - 1), Finite
              (LowFibre F H (w.drop (k.1 + 1))) := fun k =>
            (fibre_finite F H (w.drop (k.1 + 1))).1
          haveI : Finite (LowFibre F H w) := Finite.of_injective
            (lowRootEquiv F H w (by simp [w]))
            (lowRootEquiv F H w (by simp [w])).injective
          haveI : Finite (HighFibre F H w) := Finite.of_injective
            ((treeHighEquiv F H w (by simp [w])).symm.trans
              (treeLowEquiv F H w (by simp [w])))
            ((treeHighEquiv F H w (by simp [w])).symm.trans
              (treeLowEquiv F H w (by simp [w]))).injective
          exact ⟨inferInstance, inferInstance⟩
termination_by w.length
decreasing_by
  all_goals simp_wf
  all_goals have := k.2
  all_goals simp only [List.length_cons, List.length_take, List.length_drop] at *
  all_goals omega

/-- Exact finite-fibre recurrence, established from the explicit root bijection. -/
 theorem lowFibre_card_recurrence [∀ i, Finite (F i)] [∀ i, Finite (H i)]
    (w : List ℕ) (hw : 2 ≤ w.length) :
    Nat.card (LowFibre F H w) =
      ∑ k : Fin (w.length - 1),
        Nat.card (HighFibre F H (w.take (k.1 + 1))) *
        Nat.card (LowFibre F H (w.drop (k.1 + 1))) := by
  classical
  haveI : ∀ k : Fin (w.length - 1), Finite
      (HighFibre F H (w.take (k.1 + 1))) := fun k =>
    (fibre_finite F H (w.take (k.1 + 1))).2
  haveI : ∀ k : Fin (w.length - 1), Finite
      (LowFibre F H (w.drop (k.1 + 1))) := fun k =>
    (fibre_finite F H (w.drop (k.1 + 1))).1
  rw [Nat.card_congr (lowRootEquiv F H w hw), Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro k _
  exact Nat.card_prod _ _

 theorem highFibre_card_eq_low (w : List ℕ) (hw : 2 ≤ w.length) :
    Nat.card (HighFibre F H w) = Nat.card (LowFibre F H w) :=
  Nat.card_congr ((treeHighEquiv F H w hw).symm.trans (treeLowEquiv F H w hw))

 theorem singleton_card :
    (∀ i, Nat.card (LowFibre F H [i]) = Nat.card (F i)) ∧
    (∀ i, Nat.card (HighFibre F H [i]) = Nat.card (H i)) := by
  constructor
  · intro i
    exact Nat.card_congr (lowSingletonEquiv F H i).symm
  · intro i
    exact Nat.card_congr (highSingletonEquiv F H i).symm

end BinetCounts
