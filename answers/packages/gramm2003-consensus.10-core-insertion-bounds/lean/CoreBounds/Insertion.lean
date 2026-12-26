module
public import CoreBounds.Defs

/-! # Constructive simultaneous leaf insertion

No compatibility oracle is assumed. Binary syntax, deletion, unary suppression,
and a ladder of new leaves on each actual edge give the realizing tree.
-/
@[expose] public section
namespace CoreBounds

 theorem prune_graft {α : Type*} (keep : α → Bool) (xs : List α)
    (t u : BTree α) (ht : prune keep t = some u) :
    prune keep (graft xs t) = some (graft (xs.filter keep) u) := by
  induction xs with
  | nil => simpa [graft] using ht
  | cons a xs ih =>
      cases ha : keep a <;> simp [graft, prune, mergeOpt, ha, ih]

 theorem prune_decorate {α : Type*} (keep : α → Bool)
    (t : BTree α) (bucket : List Bool → List α) (ht : allLeaves keep t) :
    prune keep (decorate bucket t) =
      some (decorate (fun p => (bucket p).filter keep) t) := by
  induction t generalizing bucket with
  | leaf a =>
      exact prune_graft keep (bucket []) (.leaf a) (.leaf a)
        (by change keep a = true at ht; simp [prune, ht])
  | fork a b iha ihb =>
      rcases ht with ⟨ha, hb⟩
      have hleft := iha (fun p => bucket (false :: p)) ha
      have hright := ihb (fun p => bucket (true :: p)) hb
      exact prune_graft keep (bucket [])
        (.fork (decorate (fun p => bucket (false :: p)) a)
          (decorate (fun p => bucket (true :: p)) b))
        (.fork (decorate (fun p => (bucket (false :: p)).filter keep) a)
          (decorate (fun p => (bucket (true :: p)).filter keep) b))
        (by simp only [prune, hleft, hright, mergeOpt])

/-- The simultaneous tree restricts to the independently specified one-leaf
insertion whenever every edge bucket filters to that insertion's bucket. -/
 theorem simultaneous_restriction {α : Type*} (keep : α → Bool)
    (t : BTree α) (bucket single : List Bool → List α)
    (ht : allLeaves keep t)
    (hfilter : ∀ p, (bucket p).filter keep = single p) :
    prune keep (decorate bucket t) = some (decorate single t) := by
  rw [prune_decorate keep t bucket ht]
  have heq : (fun p => (bucket p).filter keep) = single := funext hfilter
  rw [heq]

/-- There are 2r-3 insertion edges for an unrooted binary r-core: the rooted
syntax obtained by deleting one anchor has r-1 leaves. -/
 theorem node_paths_count {α : Type*} (t : BTree α) :
    (nodePaths t).length + 1 = 2 * leafCount t := by
  induction t with
  | leaf a => simp [nodePaths, leafCount]
  | fork a b iha ihb =>
      simp only [nodePaths, List.length_cons, List.length_append, List.length_map,
        leafCount]
      omega

/-- Filtering by two keep predicates is literal intersection of retained leaves,
with exactly the same unary suppression, so induced restrictions compose. -/
 theorem prune_composes {α : Type*} (keep₁ keep₂ : α → Bool) (t : BTree α) :
    (prune keep₁ t).bind (prune keep₂) =
      prune (fun a => keep₁ a && keep₂ a) t := by
  induction t with
  | leaf a => cases h₁ : keep₁ a <;> cases h₂ : keep₂ a <;>
      simp [prune, h₁, h₂]
  | fork a b iha ihb =>
      rw [prune, prune, ← iha, ← ihb]
      cases prune keep₁ a <;> cases prune keep₁ b <;>
        simp only [mergeOpt, Option.bind_none, Option.bind_some, prune]
      all_goals first | rfl | (split <;> first | rfl | assumption | contradiction)

end CoreBounds

namespace CoreBounds

 theorem allLeaves_mono {α : Type*} (p q : α → Bool) (t : BTree α)
    (h : ∀ a, p a = true → q a = true) (ht : allLeaves p t) : allLeaves q t := by
  induction t with
  | leaf a => exact h a ht
  | fork a b iha ihb => exact ⟨iha ht.1, ihb ht.2⟩

 theorem filter_core_or_eq {α : Type*} [DecidableEq α] (core : α → Bool)
    (x : α) (xs : List α) (h : ∀ y ∈ xs, core y = false) :
    xs.filter (fun y => core y || decide (y = x)) =
      xs.filter (fun y => decide (y = x)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      have ha : core a = false := h a (by simp)
      have hr : ∀ y ∈ xs, core y = false := fun y hy => h y (by simp [hy])
      simp only [List.filter_cons, ha, Bool.false_or, ih hr]

/-- All original labels survive, and retaining one outside label filters only
that label into the edge buckets. This is the constructive all-core-size bridge. -/
 theorem one_outside_restriction {α : Type*} [DecidableEq α]
    (core : α → Bool) (t : BTree α) (bucket : List Bool → List α) (x : α)
    (ht : allLeaves core t) (hb : ∀ p y, y ∈ bucket p → core y = false) :
    prune (fun y => core y || decide (y = x)) (decorate bucket t) =
      some (decorate (fun p => (bucket p).filter (fun y => decide (y = x))) t) := by
  apply simultaneous_restriction
  · exact allLeaves_mono core _ t (by intro a ha; simp [ha]) ht
  · intro p
    exact filter_core_or_eq core x (bucket p) (hb p)

/-- Every entry of the displayed 15-profile table is evaluated directly from an
actual leaf insertion and its edge-induced split sets. -/
 theorem literal_quintet_table : ∀ t : Fin 3, ∀ e : Fin 5, ∀ a : Fin 4,
    observedCode (localSyntax t e)
      (armLabels a 0) (armLabels a 1) (armLabels a 2) (armLabels a 3) =
        quintetCode t e a := by decide

 theorem literal_center_preserved : ∀ t : Fin 3, ∀ e : Fin 5,
    observedCode (localSyntax t e) 0 1 2 3 = t := by decide

end CoreBounds
