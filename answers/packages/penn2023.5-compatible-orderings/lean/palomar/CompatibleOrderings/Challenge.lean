module

public import Mathlib.Data.Fin.Embedding
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Lean.Elab.Tactic.Omega

set_option autoImplicit false

/-!
# Compatible leaf-birth orderings

Tips are distinguishable positions in a fixed rooted binary tree. A birth code
specifies which side retains the old tip label, which later birth times belong to
the left subtree, and the two child codes. `labeling` executes this description
as a bijection from tips to their arrival ranks. `Compatible` is a property of
these actual tip permutations, not of decorated histories. The injectivity
theorem is what makes counting the birth codes legitimate.
-/

-- BEGIN SHARED DEFINITIONS
@[expose] public section
noncomputable section
namespace CompatibleOrderings

inductive Tree where
  | tip
  | fork (left right : Tree)
  deriving DecidableEq, Repr

def Tree.internal : Tree → ℕ
  | .tip => 0
  | .fork l r => l.internal + r.internal + 1

def Tip : Tree → Type
  | .tip => Unit
  | .fork l r => Tip l ⊕ Tip r

instance tipFintype : (t : Tree) → Fintype (Tip t)
  | .tip => inferInstanceAs (Fintype Unit)
  | .fork l r => by
      letI := tipFintype l
      letI := tipFintype r
      exact inferInstanceAs (Fintype (Tip l ⊕ Tip r))

instance tipDecidableEq : (t : Tree) → DecidableEq (Tip t)
  | .tip => inferInstanceAs (DecidableEq Unit)
  | .fork l r => by
      letI := tipDecidableEq l
      letI := tipDecidableEq r
      exact inferInstanceAs (DecidableEq (Tip l ⊕ Tip r))

@[simp] theorem card_tips (t : Tree) : Fintype.card (Tip t) = t.internal + 1 := by
  induction t with
  | tip => exact Fintype.card_unit
  | fork l r hl hr =>
    change Fintype.card (Tip l ⊕ Tip r) = l.internal + r.internal + 1 + 1
    rw [Fintype.card_sum, hl, hr]
    omega

/-- The left subtree receives `a` of the `a+b` births after the root split. -/
def Slots (a b : ℕ) := {s : Finset (Fin (a + b)) // s.card = a}

instance (a b : ℕ) : Fintype (Slots a b) :=
  inferInstanceAs (Fintype {s : Finset (Fin (a + b)) // s.card = a})

def Code : Tree → Type
  | .tip => Unit
  | .fork l r => Bool × Slots l.internal r.internal × Code l × Code r

instance codeFintype : (t : Tree) → Fintype (Code t)
  | .tip => inferInstanceAs (Fintype Unit)
  | .fork l r => by
      letI := codeFintype l
      letI := codeFintype r
      exact inferInstanceAs
        (Fintype (Bool × Slots l.internal r.internal × Code l × Code r))

def tailEmbedding (a b : ℕ) : Fin (a + b) ↪ Fin (a + b + 2) :=
  Fin.addNatEmb 2

def firstRank (a b : ℕ) (leftFirst : Bool) : Fin (a + b + 2) :=
  ⟨if leftFirst then 0 else 1, by cases leftFirst <;> simp⟩

def leftRanks (a b : ℕ) (leftFirst : Bool) (s : Slots a b) :
    Finset (Fin (a + b + 2)) :=
  insert (firstRank a b leftFirst) (s.val.map (tailEmbedding a b))

theorem first_not_tail (a b : ℕ) (leftFirst : Bool) (s : Slots a b) :
    firstRank a b leftFirst ∉ s.val.map (tailEmbedding a b) := by
  intro h
  obtain ⟨i, _, hi⟩ := Finset.mem_map.mp h
  have hv := congrArg Fin.val hi
  change i.val + 2 = (if leftFirst then 0 else 1) at hv
  cases leftFirst <;> simp at hv <;> omega

theorem leftRanks_card (a b : ℕ) (leftFirst : Bool) (s : Slots a b) :
    (leftRanks a b leftFirst s).card = a + 1 := by
  rw [leftRanks, Finset.card_insert_of_notMem (first_not_tail a b leftFirst s),
    Finset.card_map, s.property]

theorem rightRanks_card (a b : ℕ) (leftFirst : Bool) (s : Slots a b) :
    ((leftRanks a b leftFirst s)ᶜ).card = b + 1 :=
  calc
    _ = Fintype.card (Fin (a + b + 2)) - (leftRanks a b leftFirst s).card :=
      Finset.card_compl _
    _ = (a + b + 2) - (a + 1) :=
      congrArg₂ Nat.sub (Fintype.card_fin _) (leftRanks_card a b leftFirst s)
    _ = (a + 1 + (b + 1)) - (a + 1) :=
      congrArg (· - (a + 1)) (Nat.add_add_add_comm a b 1 1)
    _ = b + 1 := Nat.add_sub_cancel_left _ _

def allocation (a b : ℕ) (leftFirst : Bool) (s : Slots a b) :
    (Fin (a + 1) ⊕ Fin (b + 1)) ≃ Fin (a + b + 2) := by
  let L := leftRanks a b leftFirst s
  let eL : Fin (a + 1) ≃ ↥L :=
    (L.orderIsoOfFin (leftRanks_card a b leftFirst s)).toEquiv
  let eR₀ : Fin (b + 1) ≃ ↥(Lᶜ) :=
    ((Lᶜ).orderIsoOfFin (rightRanks_card a b leftFirst s)).toEquiv
  let eR : Fin (b + 1) ≃ {x : Fin (a + b + 2) // x ∉ L} :=
    eR₀.trans (Equiv.subtypeEquivRight (fun _ => Finset.mem_compl))
  exact (Equiv.sumCongr eL eR).trans (Equiv.sumCompl (· ∈ L))

@[simp] theorem allocation_inl (a b : ℕ) (c : Bool) (s : Slots a b)
    (i : Fin (a + 1)) :
    allocation a b c s (.inl i) =
      (leftRanks a b c s).orderEmbOfFin (leftRanks_card a b c s) i := rfl

@[simp] theorem allocation_inr (a b : ℕ) (c : Bool) (s : Slots a b)
    (i : Fin (b + 1)) :
    allocation a b c s (.inr i) =
      ((leftRanks a b c s)ᶜ).orderEmbOfFin (rightRanks_card a b c s) i := rfl

def labeling : (t : Tree) → Code t → (Tip t ≃ Fin (t.internal + 1))
  | .tip, _ => Equiv.ofUnique Unit (Fin 1)
  | .fork l r, ⟨c, s, x, y⟩ =>
      (Equiv.sumCongr (labeling l x) (labeling r y)).trans
        (allocation l.internal r.internal c s)

/-- A compatible ordering is a permutation of the actual tips obtained by the
terminal-birth labeling procedure. The root receives ranks 0 and 1; the two
recursively compatible child orders retain their internal order when interleaved. -/
def Compatible (t : Tree) (p : Tip t ≃ Fin (t.internal + 1)) : Prop :=
  ∃ c : Code t, labeling t c = p

def count (t : Tree) : ℕ :=
  by
    classical
    exact Fintype.card {p : Tip t ≃ Fin (t.internal + 1) // Compatible t p}

/-- Product of the internal-vertex subtree sizes (the classical hook product). -/
def hooks : Tree → ℕ
  | .tip => 1
  | .fork l r => (l.internal + r.internal + 1) * hooks l * hooks r

def perfect : ℕ → Tree
  | 0 => .tip
  | h + 1 => .fork (perfect h) (perfect h)

end CompatibleOrderings
-- END SHARED DEFINITIONS

namespace CompatibleOrderingsChallenge

open CompatibleOrderings

theorem labeling_injective (t : Tree) : Function.Injective (labeling t) := by
  sorry

theorem compatible_iff_unique_code (t : Tree) (p : Tip t ≃ Fin (t.internal + 1)) :
    Compatible t p ↔ ∃! c : Code t, labeling t c = p := by
  sorry

theorem count_tip : count .tip = 1 := by
  sorry

theorem count_fork (l r : Tree) :
    count (.fork l r) =
      2 * (l.internal + r.internal).choose l.internal * count l * count r := by
  sorry

theorem count_mul_hooks (t : Tree) :
    count t * hooks t = 2 ^ t.internal * t.internal.factorial := by
  sorry

theorem count_formula (t : Tree) :
    count t = (2 ^ t.internal * t.internal.factorial) / hooks t := by
  sorry

theorem perfect_tips (h : ℕ) : (perfect h).internal + 1 = 2 ^ h := by
  sorry

theorem perfect_hook_bound (h : ℕ) :
    hooks (perfect h) * ((perfect h).internal + 1) ≤ 4 ^ (perfect h).internal := by
  sorry

theorem perfect_factorial_lower_bound (h : ℕ) :
    ((perfect h).internal + 1).factorial ≤
      2 ^ (perfect h).internal * count (perfect h) := by
  sorry

theorem count_le_factorial (t : Tree) : count t ≤ (t.internal + 1).factorial := by
  sorry

end CompatibleOrderingsChallenge
