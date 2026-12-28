import ForestPrior.Defs

/-!
# Concrete one-vertex extensions of finite set partitions

The new vertex is `none`; old vertices are `some v`. An extension joins
exactly one existing block or creates a new singleton. All maps below act
on the Boolean equivalence relations used by the prior, rather than on an
uninterpreted sequence of choices.
-/

namespace ForestPrior

universe u v

variable {V : Type u}

def blockSetoid (P : Partition V) : Setoid V :=
  ⟨fun x y => P.1 x y = true, P.2⟩

abbrev Block (P : Partition V) := Quotient (blockSetoid P)

def blockOf (P : Partition V) (x : V) : Block P :=
  Quotient.mk (blockSetoid P) x

theorem blockOf_eq_iff (P : Partition V) (x y : V) :
    blockOf P x = blockOf P y ↔ P.1 x y = true :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound (s := blockSetoid P) h⟩

theorem blockOf_surjective (P : Partition V) : Function.Surjective (blockOf P) := by
  intro b
  refine Quotient.inductionOn b ?_
  intro x
  exact ⟨x, rfl⟩

noncomputable instance blockFintype [Fintype V] (P : Partition V) :
    Fintype (Block P) := Fintype.ofFinite _

/-- The restriction to old vertices is the original partition. -/
def Extends (P : Partition V) (Q : Partition (Option V)) : Prop :=
  ∀ x y, Q.1 (some x) (some y) = P.1 x y

abbrev Extension (P : Partition V) := {Q : Partition (Option V) // Extends P Q}

noncomputable instance extensionFintype [Fintype V] (P : Partition V) :
    Fintype (Extension P) := by
  classical
  infer_instance

/-- The old blocks retain their identities; `none` can name a new block. -/
def extensionLabel (P : Partition V) (c : Option (Block P)) :
    Option V → Option (Block P)
  | none => c
  | some x => some (blockOf P x)

noncomputable def extend (P : Partition V) (c : Option (Block P)) :
    Partition (Option V) := by
  classical
  refine ⟨fun x y => decide (extensionLabel P c x = extensionLabel P c y), ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · intro x
    simp
  · intro x y h
    have hh : extensionLabel P c x = extensionLabel P c y := by simpa using h
    simpa using hh.symm
  · intro x y z hxy hyz
    have hx : extensionLabel P c x = extensionLabel P c y := by simpa using hxy
    have hy : extensionLabel P c y = extensionLabel P c z := by simpa using hyz
    simpa using hx.trans hy

@[simp] theorem extend_true_iff (P : Partition V) (c : Option (Block P))
    (x y : Option V) :
    (extend P c).1 x y = true ↔ extensionLabel P c x = extensionLabel P c y := by
  classical
  simp [extend]

private theorem bool_ext {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

private theorem bool_false_iff (a : Bool) : a = false ↔ ¬ a = true := by
  cases a <;> simp

@[simp] theorem extend_old (P : Partition V) (c : Option (Block P)) (x y : V) :
    (extend P c).1 (some x) (some y) = P.1 x y := by
  apply bool_ext
  rw [extend_true_iff]
  simpa only [extensionLabel, Option.some.injEq] using blockOf_eq_iff P x y

noncomputable def extensionOf (P : Partition V) (c : Option (Block P)) : Extension P :=
  ⟨extend P c, extend_old P c⟩

/-- Recover the unique old block joined by the new vertex, if there is one. -/
noncomputable def extensionChoice (P : Partition V) (Q : Extension P) :
    Option (Block P) := by
  classical
  exact if h : ∃ v, Q.1.1 none (some v) = true
    then some (blockOf P (Classical.choose h)) else none

/-- This characterization proves independence from the chosen representative. -/
theorem choice_eq_some_iff (P : Partition V) (Q : Extension P) (v : V) :
    extensionChoice P Q = some (blockOf P v) ↔ Q.1.1 none (some v) = true := by
  classical
  unfold extensionChoice
  split_ifs with h
  · rw [Option.some.injEq, blockOf_eq_iff]
    constructor
    · intro hp
      have hq : Q.1.1 (some (Classical.choose h)) (some v) = true := by
        rw [Q.2]
        exact hp
      exact Q.1.2.trans (Classical.choose_spec h) hq
    · intro hq
      have hh : Q.1.1 (some (Classical.choose h)) (some v) = true :=
        Q.1.2.trans (Q.1.2.symm (Classical.choose_spec h)) hq
      rw [Q.2] at hh
      exact hh
  · constructor
    · intro he
      cases he
    · intro hv
      exact False.elim (h ⟨v, hv⟩)

theorem extend_choice (P : Partition V) (Q : Extension P) :
    extend P (extensionChoice P Q) = Q.1 := by
  apply Subtype.ext
  funext x y
  cases x with
  | none =>
      cases y with
      | none =>
          exact ((extend P (extensionChoice P Q)).2.refl none).trans
            (Q.1.2.refl none).symm
      | some v =>
          apply bool_ext
          rw [extend_true_iff]
          exact choice_eq_some_iff P Q v
  | some v =>
      cases y with
      | none =>
          apply bool_ext
          rw [extend_true_iff]
          change some (blockOf P v) = extensionChoice P Q ↔ _
          rw [eq_comm, choice_eq_some_iff]
          exact ⟨Q.1.2.symm, Q.1.2.symm⟩
      | some w => rw [extend_old, Q.2]

theorem choice_of_extend (P : Partition V) (c : Option (Block P)) :
    extensionChoice P (extensionOf P c) = c := by
  classical
  cases c with
  | none =>
      have h : ¬ ∃ v, (extensionOf P none).1.1 none (some v) = true := by
        rintro ⟨v, hv⟩
        have hh := (extend_true_iff P none none (some v)).mp hv
        cases hh
      simp only [extensionChoice, dif_neg h]
  | some b =>
      obtain ⟨v, rfl⟩ := blockOf_surjective P b
      apply (choice_eq_some_iff P (extensionOf P (some (blockOf P v))) v).2
      simp [extensionOf, extensionLabel]

/-- All actual partition extensions, with no restrictions on the old partition. -/
noncomputable def extensionEquiv (P : Partition V) :
    Extension P ≃ Option (Block P) where
  toFun := extensionChoice P
  invFun := extensionOf P
  left_inv Q := by
    apply Subtype.ext
    exact extend_choice P Q
  right_inv := choice_of_extend P

/-- A quotient partition with a surjective system of block labels. -/
noncomputable def blocksEquiv {B : Type v} (P : Partition V) (f : V → B)
    (hf : ∀ x y, P.1 x y = true ↔ f x = f y)
    (hs : Function.Surjective f) : Block P ≃ B where
  toFun := Quotient.lift f (fun x y h => (hf x y).mp h)
  invFun b := blockOf P (Classical.choose (hs b))
  left_inv q := by
    refine Quotient.inductionOn q ?_
    intro x
    apply Quotient.sound
    exact (hf _ _).mpr (Classical.choose_spec (hs (f x)))
  right_inv b := Classical.choose_spec (hs b)

theorem extensionLabel_none_surjective (P : Partition V) :
    Function.Surjective (extensionLabel P none) := by
  intro c
  cases c with
  | none => exact ⟨none, rfl⟩
  | some b =>
      obtain ⟨v, rfl⟩ := blockOf_surjective P b
      exact ⟨some v, rfl⟩

/-- Joining an old block does not use an additional block label. -/
def joinLabel (P : Partition V) (b : Block P) : Option V → Block P
  | none => b
  | some v => blockOf P v

theorem joinLabel_surjective (P : Partition V) (b : Block P) :
    Function.Surjective (joinLabel P b) := by
  intro c
  obtain ⟨v, rfl⟩ := blockOf_surjective P c
  exact ⟨some v, rfl⟩

theorem extend_some_true_iff (P : Partition V) (b : Block P) (x y : Option V) :
    (extend P (some b)).1 x y = true ↔ joinLabel P b x = joinLabel P b y := by
  rw [extend_true_iff]
  cases x <;> cases y <;> simp [extensionLabel, joinLabel]

/-- Creating a singleton adds exactly one block to the actual partition. -/
theorem blockCount_new [Fintype V] (P : Partition V) :
    Fintype.card (Block (extend P none)) = Fintype.card (Block P) + 1 := by
  classical
  simpa using Fintype.card_congr
    (blocksEquiv (extend P none) (extensionLabel P none)
      (extend_true_iff P none) (extensionLabel_none_surjective P))

/-- Joining an old block preserves the actual number of blocks. -/
theorem blockCount_join [Fintype V] (P : Partition V) (b : Block P) :
    Fintype.card (Block (extend P (some b))) = Fintype.card (Block P) := by
  exact Fintype.card_congr
    (blocksEquiv (extend P (some b)) (joinLabel P b)
      (extend_some_true_iff P b) (joinLabel_surjective P b))

theorem extension_cardinality [Fintype V] (P : Partition V) :
    Fintype.card (Extension P) = Fintype.card (Block P) + 1 := by
  classical
  simpa using Fintype.card_congr (extensionEquiv P)

/-- At a nonroot of an ordered forest, the one forbidden old block is the
block containing the already processed parent. -/
abbrev ParentExtension (P : Partition V) (parent : V) :=
  {Q : Extension P // Q.1.1 none (some parent) = false}

abbrev AllowedChoice (P : Partition V) (parent : V) :=
  {c : Option (Block P) // c ≠ some (blockOf P parent)}

noncomputable instance parentExtensionFintype [Fintype V]
    (P : Partition V) (parent : V) : Fintype (ParentExtension P parent) := by
  classical
  infer_instance

noncomputable instance allowedChoiceFintype [Fintype V]
    (P : Partition V) (parent : V) : Fintype (AllowedChoice P parent) := by
  classical
  infer_instance

/-- Exact restriction of the extension bijection by the parent inequality. -/
noncomputable def parentExtensionEquiv (P : Partition V) (parent : V) :
    ParentExtension P parent ≃ AllowedChoice P parent where
  toFun Q := ⟨extensionChoice P Q.1, by
    intro h
    have hh := (choice_eq_some_iff P Q.1 parent).mp h
    rw [Q.2] at hh
    cases hh⟩
  invFun c := ⟨extensionOf P c.1, by
    apply (bool_false_iff _).mpr
    intro h
    apply c.2
    have hh := (choice_eq_some_iff P (extensionOf P c.1) parent).mpr h
    rw [choice_of_extend] at hh
    exact hh⟩
  left_inv Q := by
    apply Subtype.ext
    exact (extensionEquiv P).left_inv Q.1
  right_inv c := by
    apply Subtype.ext
    exact choice_of_extend P c.1

/-- Separating the fresh choice from old choices other than the parent's block. -/
def optionExceptEquiv {B : Type v} (b : B) :
    {c : Option B // c ≠ some b} ≃ Option {z : B // z ≠ b} where
  toFun c := match c with
    | ⟨none, _⟩ => none
    | ⟨some z, h⟩ => some ⟨z, fun hz => h (congrArg some hz)⟩
  invFun c := match c with
    | none => ⟨none, by simp⟩
    | some z => ⟨some z.1, by
        intro h
        exact z.2 (Option.some.inj h)⟩
  left_inv c := by
    rcases c with ⟨c, h⟩
    cases c <;> rfl
  right_inv c := by
    cases c <;> rfl

/-- The nonroot step has exactly b-1 old choices and one fresh choice. -/
theorem parent_extension_cardinality [Fintype V] (P : Partition V) (parent : V) :
    Fintype.card (ParentExtension P parent) = (Fintype.card (Block P) - 1) + 1 := by
  classical
  calc
    _ = Fintype.card (AllowedChoice P parent) :=
      Fintype.card_congr (parentExtensionEquiv P parent)
    _ = Fintype.card (Option {b : Block P // b ≠ blockOf P parent}) :=
      Fintype.card_congr (optionExceptEquiv (blockOf P parent))
    _ = _ := by
      simp only [Fintype.card_option, Fintype.card_subtype_compl, Fintype.card_subtype_eq]


/-- Number of actual equivalence classes. -/
noncomputable def blockCount [Fintype V] (P : Partition V) : ℕ :=
  Fintype.card (Block P)

/-- Root vertices have no forbidden class; nonroots cannot join their parent. -/
def allowedOld (P : Partition V) (parent : Option V) (b : Block P) : Prop :=
  match parent with
  | none => True
  | some v => b ≠ blockOf P v

abbrev AdmissibleOld (P : Partition V) (parent : Option V) :=
  {b : Block P // allowedOld P parent b}

def allowedChoice (P : Partition V) (parent : Option V) : Option (Block P) → Prop
  | none => True
  | some b => allowedOld P parent b

def admissible (P : Partition V) (parent : Option V) (Q : Extension P) : Prop :=
  match parent with
  | none => True
  | some v => Q.1.1 none (some v) = false

abbrev AdmissibleExtension (P : Partition V) (parent : Option V) :=
  {Q : Extension P // admissible P parent Q}

abbrev AdmissibleChoice (P : Partition V) (parent : Option V) :=
  {c : Option (Block P) // allowedChoice P parent c}

noncomputable instance admissibleOldFintype [Fintype V]
    (P : Partition V) (parent : Option V) : Fintype (AdmissibleOld P parent) := by
  classical
  infer_instance

noncomputable instance admissibleExtensionFintype [Fintype V]
    (P : Partition V) (parent : Option V) :
    Fintype (AdmissibleExtension P parent) := by
  classical
  infer_instance

noncomputable instance admissibleChoiceFintype [Fintype V]
    (P : Partition V) (parent : Option V) : Fintype (AdmissibleChoice P parent) := by
  classical
  infer_instance

theorem allowedChoice_parent (P : Partition V) (v : V) (c : Option (Block P)) :
    allowedChoice P (some v) c ↔ c ≠ some (blockOf P v) := by
  cases c <;> simp [allowedChoice, allowedOld]

theorem admissible_choice_iff (P : Partition V) (parent : Option V) (Q : Extension P) :
    allowedChoice P parent (extensionChoice P Q) ↔ admissible P parent Q := by
  cases parent with
  | none =>
      cases extensionChoice P Q <;> simp [allowedChoice, allowedOld, admissible]
  | some v =>
      rw [allowedChoice_parent, admissible, bool_false_iff, ne_eq, choice_eq_some_iff]

noncomputable def admissibleToChoiceEquiv (P : Partition V) (parent : Option V) :
    AdmissibleExtension P parent ≃ AdmissibleChoice P parent where
  toFun Q := ⟨extensionChoice P Q.1, (admissible_choice_iff P parent Q.1).mpr Q.2⟩
  invFun c := ⟨extensionOf P c.1, by
    apply (admissible_choice_iff P parent (extensionOf P c.1)).mp
    rw [choice_of_extend]
    exact c.2⟩
  left_inv Q := by
    apply Subtype.ext
    exact (extensionEquiv P).left_inv Q.1
  right_inv c := by
    apply Subtype.ext
    exact choice_of_extend P c.1

def admissibleChoiceOptionEquiv (P : Partition V) (parent : Option V) :
    AdmissibleChoice P parent ≃ Option (AdmissibleOld P parent) where
  toFun c := match c with
    | ⟨none, _⟩ => none
    | ⟨some b, h⟩ => some ⟨b, h⟩
  invFun c := match c with
    | none => ⟨none, True.intro⟩
    | some b => ⟨some b.1, b.2⟩
  left_inv c := by
    rcases c with ⟨c, h⟩
    cases c <;> rfl
  right_inv c := by
    cases c <;> rfl

/-- A complete old/new bijection on actual constrained partition extensions. -/
noncomputable def admissibleExtensionEquiv (P : Partition V) (parent : Option V) :
    AdmissibleExtension P parent ≃ Option (AdmissibleOld P parent) :=
  (admissibleToChoiceEquiv P parent).trans (admissibleChoiceOptionEquiv P parent)

@[simp] theorem admissibleExtensionEquiv_new (P : Partition V) (parent : Option V) :
    ((admissibleExtensionEquiv P parent).symm none).1.1 = extend P none := rfl

@[simp] theorem admissibleExtensionEquiv_join (P : Partition V) (parent : Option V)
    (b : AdmissibleOld P parent) :
    ((admissibleExtensionEquiv P parent).symm (some b)).1.1 = extend P (some b.1) := rfl

theorem admissibleOld_cardinality [Fintype V] (P : Partition V) (parent : Option V) :
    Fintype.card (AdmissibleOld P parent) = oldChoices parent.isNone (blockCount P) := by
  classical
  cases parent with
  | none =>
      exact Fintype.card_congr (show AdmissibleOld P none ≃ Block P from
        ⟨Subtype.val, fun x => ⟨x, trivial⟩, fun _ => rfl, fun _ => rfl⟩)
  | some v =>
      let e : AdmissibleOld P (some v) ≃ { b // ¬ b = blockOf P v } :=
        ⟨fun x => ⟨x.val, x.property⟩, fun x => ⟨x.val, x.property⟩, fun _ => rfl, fun _ => rfl⟩
      rw [Fintype.card_congr e]
      simp only [oldChoices, blockCount, Option.isNone_some, Bool.false_eq_true, ite_false]
      exact (Fintype.card_subtype_compl (fun b => b = blockOf P v)).trans (by rw [Fintype.card_subtype_eq])

/-- The exact weighted old/new recurrence over partition extensions.
It is valid for every continuation value depending only on the block count. -/
theorem weighted_extension_sum [Fintype V] (P : Partition V) (parent : Option V)
    (F : ℕ → ℕ) :
    (∑ Q : AdmissibleExtension P parent, F (blockCount Q.1.1)) =
      oldChoices parent.isNone (blockCount P) * F (blockCount P) +
        F (blockCount P + 1) := by
  classical
  let e := admissibleExtensionEquiv P parent
  calc
    _ = ∑ c : Option (AdmissibleOld P parent), F (blockCount (e.symm c).1.1) :=
      (e.symm.sum_comp (fun Q : AdmissibleExtension P parent =>
        F (blockCount Q.1.1))).symm
    _ = F (blockCount P + 1) +
        Fintype.card (AdmissibleOld P parent) * F (blockCount P) := by
      rw [Fintype.sum_option]
      simp only [e, admissibleExtensionEquiv_new, admissibleExtensionEquiv_join]
      unfold blockCount
      simp only [blockCount_new, blockCount_join, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, Nat.cast_id]
    _ = _ := by rw [admissibleOld_cardinality, Nat.add_comm]

end ForestPrior
