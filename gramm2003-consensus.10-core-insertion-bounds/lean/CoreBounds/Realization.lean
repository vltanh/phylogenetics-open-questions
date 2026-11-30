module
public import CoreBounds.Insertion

/-! # Concrete placement of distinct outside labels

Each outside label is assigned to one actual core edge. The buckets are
constructed by filtering a duplicate-free list; they are not supplied by a
compatibility oracle. The resulting literal binary tree has precisely the
required distinct labels and realizes all the requested one-leaf restrictions.
-/
@[expose] public section

-- BEGIN SHARED DEFINITIONS
namespace CoreBounds

def placementBucket {α : Type*} [DecidableEq α]
    (outside : List α) (loc : α → List Bool) (p : List Bool) : List α :=
  outside.filter (fun x => decide (loc x = p))

def singleBucket {α : Type*} (x : α) (p q : List Bool) : List α :=
  if q = p then [x] else []

def insertAt {α : Type*} (x : α) : List Bool → BTree α → BTree α
  | [], t => .fork (.leaf x) t
  | false :: p, .fork a b => .fork (insertAt x p a) b
  | true :: p, .fork a b => .fork a (insertAt x p b)
  | _ :: _, .leaf a => .leaf a

/-- Literal uniqueness and exact coverage: retaining any one label leaves
exactly that leaf if it belongs to C, and leaves nothing otherwise. -/
def UniqueOn {α : Type*} [DecidableEq α] (t : BTree α) (C : Finset α) : Prop :=
  ∀ x, prune (fun y => decide (y = x)) t =
    if x ∈ C then some (.leaf x) else none

end CoreBounds
-- END SHARED DEFINITIONS

namespace CoreBounds
open scoped BigOperators

theorem eq_filter_of_not_mem {α : Type*} [DecidableEq α]
    (x : α) (xs : List α) (hx : x ∉ xs) :
    xs.filter (fun y => decide (y = x)) = [] := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      have hax : a ≠ x := by
        intro h
        exact hx (by simp [h])
      have hxs : x ∉ xs := fun h => hx (by simp [h])
      simp [List.filter_cons, hax, ih hxs]

theorem eq_filter_of_nodup {α : Type*} [DecidableEq α]
    (x : α) (xs : List α) (hnd : xs.Nodup) (hx : x ∈ xs) :
    xs.filter (fun y => decide (y = x)) = [x] := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
      rcases List.nodup_cons.mp hnd with ⟨ha, hrest⟩
      by_cases hax : a = x
      · subst a
        simp [List.filter_cons, eq_filter_of_not_mem x xs ha]
      · have hmem : x ∈ xs := by
          rcases List.mem_cons.mp hx with heq | hmem
          · exact False.elim (hax heq.symm)
          · exact hmem
        simp [List.filter_cons, hax, ih hrest hmem]

theorem double_filter_eq {α : Type*} [DecidableEq α]
    (x : α) (xs : List α) (p : α → Bool) :
    (xs.filter p).filter (fun y => decide (y = x)) =
      if p x then xs.filter (fun y => decide (y = x)) else [] := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
      by_cases hax : a = x
      · subst a
        cases hp : p x <;> simp [List.filter_cons, hp, ih]
      · cases ha : p a <;> cases hp : p x <;>
          simp [List.filter_cons, hax, ha, hp, ih]

theorem placement_bucket_filter {α : Type*} [DecidableEq α]
    (outside : List α) (loc : α → List Bool) (x : α)
    (hnd : outside.Nodup) (hx : x ∈ outside) (p : List Bool) :
    (placementBucket outside loc p).filter (fun y => decide (y = x)) =
      singleBucket x (loc x) p := by
  rw [placementBucket, double_filter_eq,
    eq_filter_of_nodup x outside hnd hx]
  simp [singleBucket, eq_comm]

theorem decorate_empty {α : Type*} (t : BTree α) :
    decorate (fun _ => []) t = t := by
  induction t with
  | leaf a => rfl
  | fork a b iha ihb => simpa [decorate, graft] using congrArg₂ BTree.fork iha ihb

theorem decorate_single {α : Type*} (x : α) (p : List Bool) (t : BTree α) :
    decorate (singleBucket x p) t = insertAt x p t := by
  induction t generalizing p with
  | leaf a =>
      cases p with
      | nil => simp [decorate, singleBucket, graft, insertAt]
      | cons b p => simp [decorate, singleBucket, graft, insertAt]
  | fork a b iha ihb =>
      cases p with
      | nil =>
          have hf : (fun q => singleBucket x [] (false :: q)) = (fun _ => []) := by
            funext q
            simp [singleBucket]
          have ht : (fun q => singleBucket x [] (true :: q)) = (fun _ => []) := by
            funext q
            simp [singleBucket]
          simp [decorate, singleBucket, graft, insertAt, hf, ht, decorate_empty]
      | cons c p =>
          cases c with
          | false =>
              have hf : (fun q => singleBucket x (false :: p) (false :: q)) =
                  singleBucket x p := by funext q; simp [singleBucket]
              have ht : (fun q => singleBucket x (false :: p) (true :: q)) =
                  (fun _ => []) := by funext q; simp [singleBucket]
              simp only [decorate, hf, ht]
              simp [singleBucket, graft, insertAt, decorate_empty, iha]
          | true =>
              have hf : (fun q => singleBucket x (true :: p) (false :: q)) =
                  (fun _ => []) := by funext q; simp [singleBucket]
              have ht : (fun q => singleBucket x (true :: p) (true :: q)) =
                  singleBucket x p := by funext q; simp [singleBucket]
              simp only [decorate, hf, ht]
              simp [singleBucket, graft, insertAt, decorate_empty, ihb]

/-- Fully explicit simultaneous restriction, with no bucket-filter hypothesis. -/
theorem placement_restriction {α : Type*} [DecidableEq α]
    (core : α → Bool) (t : BTree α) (outside : List α)
    (loc : α → List Bool) (x : α)
    (ht : allLeaves core t) (hout : ∀ y ∈ outside, core y = false)
    (hnd : outside.Nodup) (hx : x ∈ outside) :
    prune (fun y => core y || decide (y = x))
      (decorate (placementBucket outside loc) t) = some (insertAt x (loc x) t) := by
  have hb : ∀ p y, y ∈ placementBucket outside loc p → core y = false := by
    intro p y hy
    exact hout y (List.mem_filter.mp hy).1
  rw [one_outside_restriction core t (placementBucket outside loc) x ht hb]
  have hfilter : (fun p => (placementBucket outside loc p).filter
      (fun y => decide (y = x))) = singleBucket x (loc x) := by
    funext p
    exact placement_bucket_filter outside loc x hnd hx p
  rw [hfilter, decorate_single]

theorem prune_graft_forbidden {α : Type*} (keep : α → Bool)
    (xs : List α) (t : BTree α) (h : ∀ x ∈ xs, keep x = false) :
    prune keep (graft xs t) = prune keep t := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      have ha := h a (by simp)
      have hr : ∀ x ∈ xs, keep x = false := fun x hx => h x (by simp [hx])
      simp [graft, prune, mergeOpt, ha, ih hr]

theorem prune_decorate_forbidden {α : Type*} (keep : α → Bool)
    (t : BTree α) (bucket : List Bool → List α)
    (h : ∀ p x, x ∈ bucket p → keep x = false) :
    prune keep (decorate bucket t) = prune keep t := by
  induction t generalizing bucket with
  | leaf a => exact prune_graft_forbidden keep (bucket []) (.leaf a) (h [])
  | fork a b iha ihb =>
      rw [decorate, prune_graft_forbidden keep (bucket []) _ (h [])]
      simp only [prune]
      rw [iha (fun p => bucket (false :: p)) (fun p => h (false :: p)),
          ihb (fun p => bucket (true :: p)) (fun p => h (true :: p))]

theorem prune_eq_none {α : Type*} [DecidableEq α] (x : α) (t : BTree α)
    (ht : allLeaves (fun y => decide (y ≠ x)) t) :
    prune (fun y => decide (y = x)) t = none := by
  induction t with
  | leaf a =>
      have hax : a ≠ x := by simpa [allLeaves] using ht
      simp [prune, hax]
  | fork a b iha ihb => simp [prune, iha ht.1, ihb ht.2, mergeOpt]

theorem inserted_label_unique {α : Type*} [DecidableEq α]
    (x : α) (t : BTree α) (p : List Bool)
    (ht : allLeaves (fun y => decide (y ≠ x)) t) (hp : p ∈ nodePaths t) :
    prune (fun y => decide (y = x)) (insertAt x p t) = some (.leaf x) := by
  induction t generalizing p with
  | leaf a =>
      cases p with
      | nil =>
          change mergeOpt (prune (fun y => decide (y = x)) (.leaf x))
            (prune (fun y => decide (y = x)) (.leaf a)) = some (.leaf x)
          rw [prune_eq_none x (.leaf a) ht]
          simp [prune, mergeOpt]
      | cons b p => simp [nodePaths] at hp
  | fork a b iha ihb =>
      cases p with
      | nil =>
          change mergeOpt (prune (fun y => decide (y = x)) (.leaf x))
            (prune (fun y => decide (y = x)) (.fork a b)) = some (.leaf x)
          rw [prune_eq_none x (.fork a b) ht]
          simp [prune, mergeOpt]
      | cons c p =>
          cases c with
          | false =>
              have hpa : p ∈ nodePaths a := by simpa [nodePaths] using hp
              change mergeOpt (prune (fun y => decide (y = x)) (insertAt x p a))
                (prune (fun y => decide (y = x)) b) = some (.leaf x)
              rw [iha p ht.1 hpa, prune_eq_none x b ht.2]
              rfl
          | true =>
              have hpb : p ∈ nodePaths b := by simpa [nodePaths] using hp
              change mergeOpt (prune (fun y => decide (y = x)) a)
                (prune (fun y => decide (y = x)) (insertAt x p b)) = some (.leaf x)
              rw [prune_eq_none x a ht.1, ihb p ht.2 hpb]
              rfl

theorem placement_outside_unique {α : Type*} [DecidableEq α]
    (core : α → Bool) (t : BTree α) (outside : List α)
    (loc : α → List Bool) (x : α)
    (ht : allLeaves core t) (hout : ∀ y ∈ outside, core y = false)
    (hnd : outside.Nodup) (hx : x ∈ outside) (hp : loc x ∈ nodePaths t) :
    prune (fun y => decide (y = x)) (decorate (placementBucket outside loc) t) =
      some (.leaf x) := by
  have hxcore := hout x hx
  have havoid : allLeaves (fun y => decide (y ≠ x)) t := by
    apply allLeaves_mono core _ t _ ht
    intro y hy
    have hne : y ≠ x := by
      intro heq
      subst y
      rw [hxcore] at hy
      contradiction
    simp [hne]
  have hcomp := prune_composes (fun y => core y || decide (y = x))
    (fun y => decide (y = x)) (decorate (placementBucket outside loc) t)
  rw [placement_restriction core t outside loc x ht hout hnd hx] at hcomp
  simp only [Option.bind_some] at hcomp
  have hkeep : (fun y => (core y || decide (y = x)) && decide (y = x)) =
      (fun y => decide (y = x)) := by
    funext y
    cases h : decide (y = x) <;> simp [h]
  rw [hkeep, inserted_label_unique x t (loc x) havoid hp] at hcomp
  exact hcomp.symm

/-- The literal realizing tree uses every core and outside label exactly once. -/
theorem placement_unique {α : Type*} [DecidableEq α]
    (C : Finset α) (t : BTree α) (outside : List α) (loc : α → List Bool)
    (ht : allLeaves (fun y => decide (y ∈ C)) t) (hu : UniqueOn t C)
    (hout : ∀ y ∈ outside, y ∉ C) (hnd : outside.Nodup)
    (hp : ∀ y ∈ outside, loc y ∈ nodePaths t) :
    UniqueOn (decorate (placementBucket outside loc) t) (C ∪ outside.toFinset) := by
  intro x
  by_cases hx : x ∈ outside
  · have hout' : ∀ y ∈ outside, decide (y ∈ C) = false := by
      intro y hy
      simp [hout y hy]
    rw [placement_outside_unique _ t outside loc x ht hout' hnd hx (hp x hx)]
    simp [hx]
  · have hb : ∀ p y, y ∈ placementBucket outside loc p → decide (y = x) = false := by
      intro p y hy
      have hymem : y ∈ outside := (List.mem_filter.mp hy).1
      have hne : y ≠ x := by intro heq; exact hx (heq ▸ hymem)
      simp [hne]
    rw [prune_decorate_forbidden _ t (placementBucket outside loc) hb, hu x]
    simp [hx]

/-- Any additive objective of the one-leaf restrictions attains the independently
specified local values in the actual simultaneous tree. -/
theorem placement_objective {α : Type*} [DecidableEq α]
    (core : α → Bool) (t : BTree α) (outside : List α) (loc : α → List Bool)
    (cost : α → Option (BTree α) → ℚ)
    (ht : allLeaves core t) (hout : ∀ y ∈ outside, core y = false)
    (hnd : outside.Nodup) :
    (∑ x ∈ outside.toFinset, cost x (prune (fun y => core y || decide (y = x))
      (decorate (placementBucket outside loc) t))) =
    ∑ x ∈ outside.toFinset, cost x (some (insertAt x (loc x) t)) := by
  apply Finset.sum_congr rfl
  intro x hx
  rw [placement_restriction core t outside loc x ht hout hnd (by simpa using hx)]

end CoreBounds
