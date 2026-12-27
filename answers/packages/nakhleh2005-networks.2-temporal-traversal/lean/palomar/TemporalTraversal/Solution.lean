module

public import TemporalTraversal

set_option autoImplicit false

@[expose] public section

namespace TemporalTraversalChallenge
open TemporalTraversal

theorem step_private {X : Type} [DecidableEq X] (A B : Family X) (e : Event)
    (hA : Private A) (h : Step e A B) :
    Private B ∧ A.card = B.card + 1 := by
  exact Proof.step_private A B e hA h

theorem quadratic_route {X : Type} [DecidableEq X]
    (A : Family X) (k : ℕ) (c d : List (Family X)) (hA : Private A)
    (hc : InTier A k c) (hd : InTier A k d) :
    Path A k (22 * (A.card * (A.card + 1))) c d := by
  exact Proof.quadratic_route A k c d hA hc hd

theorem fixed_tier_connected {X : Type} [DecidableEq X]
    (A : Family X) (k : ℕ) (c d : List (Family X)) (hA : Private A)
    (hc : InTier A k c) (hd : InTier A k d) :
    Relation.ReflTransGen (TierMove A k) c d := by
  exact Proof.fixed_tier_connected A k c d hA hc hd

theorem first_step_connected {X : Type} [DecidableEq X]
    (A B C : Family X) (k : ℕ) (hA : Private A)
    (hB : FirstChoice A k B) (hC : FirstChoice A k C) :
    Relation.ReflTransGen (FirstLink A k) B C := by
  exact Proof.first_step_connected A B C k hA hB hC

theorem monotone_route {X : Type} [DecidableEq X]
    (A : Family X) (k j : ℕ) (c d : List (Family X)) (hA : Private A)
    (hc : InTier A k c) (hd : InTier A j d) (le : k ≤ j) :
    Route (Rising A) (22 * (A.card * (A.card + 1)) + (j-k)) c d := by
  exact Proof.monotone_route A k j c d hA hc hd le

theorem block_lower {X : Type} [DecidableEq X] (a b : Cluster X)
    (w z : List (Cluster X)) (k : ℕ)
    (p : Private (a :: b :: (w ++ z)).toFinset) (d : (a :: b :: (w ++ z)).Nodup)
    (ok : k ≤ w.length + z.length) :
    InTier (a :: b :: (w ++ z)).toFinset k (spine k (a :: b :: (w ++ z))) ∧
    InTier (a :: b :: (w ++ z)).toFinset k (spine k (a :: b :: (z ++ w))) ∧
    ∀ n, Route (Free (a :: b :: (w ++ z)).toFinset) n
        (spine k (a :: b :: (w ++ z))) (spine k (a :: b :: (z ++ w))) →
      z.length * w.length ≤ 3*n := by
  exact Proof.block_lower a b w z k p d ok

theorem bounded_parent {X : Type} [DecidableEq X]
    (A : Family X) (k : ℕ) (target : List (Family X))
    (hA : Private A) (ht : InTier A k target) :
    ∃ parent : List (Family X) → Option (List (Family X)),
      parent target = none ∧
      (∀ c, InTier A k c → c ≠ target →
        ∃ d, parent c = some d ∧ TierMove A k c d) ∧
      (∀ c, InTier A k c → ∃ m ≤ 22 * (A.card * (A.card + 1)),
        (fun x => (parent x).getD x)^[m] c = target) := by
  exact Proof.bounded_parent A k target hA ht

theorem convergent_route {X : Type} [DecidableEq X]
    (A : Family X) (k : ℕ) (target : List (Family X))
    (hA : Private A) (ht : InTier A k target) :
    ∃ parent : List (Family X) → Option (List (Family X)),
      parent target = none ∧
      (∀ c, InTier A k c → c ≠ target →
        ∃ d, parent c = some d ∧ TierMove A k c d) ∧
      (∀ c, InTier A k c →
        ∃ m : ℕ, (fun x => (parent x).getD x)^[m] c = target) := by
  exact Proof.convergent_route A k target hA ht

theorem tree_reticulation_boundary {X : Type} [DecidableEq X] (A B B' C : Family X)
    (hA : Private A) (h₁ : Step .tree A B) (h₂ : Step .reticulation B C)
    (h₁' : Step .tree A B') (h₂' : Step .reticulation B' C) :
    B = B' := by
  exact Proof.tree_reticulation_boundary A B B' C hA h₁ h₂ h₁' h₂'

theorem profile_components {X : Type} [DecidableEq X]
    (A : Family X) (c d : List (Family X)) (p : Private A)
    (hc : Completed A [.tree, .reticulation, .tree] c)
    (hd : Completed A [.tree, .reticulation, .tree] d) :
    Relation.ReflTransGen
      (ProfileMove A [.tree, .reticulation, .tree]) c d ↔ c[1]? = d[1]? := by
  exact Proof.profile_components A c d p hc hd

theorem four_label_indexed
    (c d : List (Family (Fin 4)))
    (hc : Completed singletonFamily [.tree, .reticulation, .tree] c)
    (hd : Completed singletonFamily [.tree, .reticulation, .tree] d) :
    Relation.ReflTransGen
      (ProfileMove singletonFamily [.tree, .reticulation, .tree]) c d ↔
      c[1]? = d[1]? := by
  exact Proof.four_label_indexed c d hc hd

theorem four_label_profile_components
    (c d : List (Family (Fin 4)))
    (hc : Completed singletonFamily [.tree, .reticulation, .tree] c)
    (hd : Completed singletonFamily [.tree, .reticulation, .tree] d) :
    Relation.ReflTransGen
      (ProfileMove singletonFamily [.tree, .reticulation, .tree]) c d ↔
      c.tail.head? = d.tail.head? := by
  exact Proof.four_label_profile_components c d hc hd

theorem block_progress {X : Type} [DecidableEq X] (A S : Family X) (d : Block X)
    (p : Private A) (tr : ∀ u ∈ S, ∃ v ∈ A, u ⊆ v) (g : d.Proper) (r : d.inputs ⊆ A) :
    Private (d.fire A) ∧ A.card = (d.fire A).card + 1 ∧
    (∀ u ∈ S ∪ A, ∃ v ∈ d.fire A, u ⊆ v) ∧ ∃ v ∈ d.fire A, v ∉ S ∪ A := by
  exact Proof.block_progress A S d p tr g r

theorem unique_schedule {X : Type} [DecidableEq X]
    (allow : Block X → Prop) (key : Block X → ℕ)
    (A T B U V : Family X) (ds es : List (Block X))
    (h : Schedule allow key ∅ A ds T B)
    (g : Schedule allow key ∅ A es U V) (eq : ds.Perm es) : ds = es := by
  exact Proof.unique_schedule allow key A T B U V ds es h g eq

theorem schedule_extension {X : Type} [DecidableEq X]
    (allow : Block X → Prop) (key : Block X → ℕ)
    (limit : ℕ) (rich : Rich allow limit) (lim : ∀ d, allow d → d.weight ≤ limit)
    (A T B : Family X) (ds : List (Block X)) (k : ℕ)
    (p : Private A) (a : A.Nonempty) (h : Schedule allow key ∅ A ds T B) :
    (∃ es U V, Schedule allow key ∅ A (ds ++ es) U V ∧ V.card = 1 ∧
        (es.map Block.weight).sum = k) ↔ k ≤ capacity limit B.card := by
  exact Proof.schedule_extension allow key limit rich lim A T B ds k p a h

end TemporalTraversalChallenge
