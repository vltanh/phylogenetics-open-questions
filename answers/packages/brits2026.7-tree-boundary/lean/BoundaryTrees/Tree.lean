module

public import BoundaryTrees.Extraction

set_option autoImplicit false

@[expose] public section

namespace BoundaryTrees
noncomputable section
open Finset

variable {X : Type} [Fintype X] [DecidableEq X]
variable {r g p : X → Character} {U V : Signal X} {S T : Finset (Finset X)} {s t : Finset X}
variable {a b : Finset X → Spectrum} {f : Spectrum} {d e h k : Character}

variable {anchor : X}

lemma normalized_id : positiveNormalized identity := ⟨rfl,fun _ => zero_lt_one⟩

lemma allowed_id (model : Model) (ctmc : Bool) : allowed model ctmc identity := by
  refine ⟨normalized_id,fun _ => le_rfl,?_,?_⟩
  · cases model <;> simp [modelEqualities,identity]
  intro h j k _ _ _ _ _ _
  simp [identity]

lemma WeightedTree.trimmed (u : WeightedTree X anchor) :
    trimmed u.sides u.spectrum := by
  refine ⟨u.nonempty,u.missingIdentity,fun s => ?_⟩
  by_cases m : s ∈ u.sides
  · exact u.normalized _ m
  rw [u.missingIdentity _ m]
  exact normalized_id

omit [Fintype X] [DecidableEq X] in
lemma healthy_one : healthy (one : Signal X) := ⟨rfl,fun _ => zero_lt_one⟩

lemma WeightedTree.read (u : WeightedTree X anchor) (g : X → Character) :
    treeFourier u (Function.update g anchor (∑ x ∈ univ.erase anchor, g x)) =
    extend one u.sides u.spectrum g := by
  let d := ∑ x ∈ univ.erase anchor, g x
  let f := Function.update g anchor d
  have eq : ∑ x, f x = 0 := by
    rw [← sum_erase_add _ _ (mem_univ anchor)]
    have w : ∑ x ∈ univ.erase anchor, f x = d := by
      exact sum_congr rfl (fun x hx => Function.update_of_ne (mem_erase.mp hx).1 _ _)
    rw [w]
    change d + Function.update g anchor d anchor = 0
    rw [Function.update_self,twice]
  change treeFourier u f = _
  rw [treeFourier,ite_eq_left eq,extend,one,one_mul]
  refine prod_congr rfl fun s hs => congrArg (u.spectrum s) (sum_congr rfl ?_)
  intro x hx
  exact Function.update_of_ne (fun e : x = anchor => u.noAnchor _ hs (e ▸ hx)) _ _

lemma WeightedTree.full (u : WeightedTree X anchor) (g : X → Character) :
    treeFourier u g = if ∑ x, g x = 0 then ∏ s, factor s (u.spectrum s) g else 0 := by
  rw [treeFourier]
  split
  · apply prod_subset (subset_univ _)
    intro s _ m
    rw [u.missingIdentity _ m]
    rfl
  rfl

/-- `thm:unique` The complete Fourier table recovers every split spectrum,
including formal channels that need not be stochastic. -/
theorem Proof.tree_unique {X : Type} [Fintype X] [DecidableEq X] {anchor : X}
    (u v : WeightedTree X anchor) :
    (∀ g, treeFourier u g = treeFourier v g) ↔ u.spectrum = v.spectrum := by
  constructor
  · intro z
    have ext : extend one u.sides u.spectrum = extend one v.sides v.spectrum := by
      funext g
      rw [← u.read,← v.read,z]
    funext s
    by_cases h : s.Nonempty
    · funext k
      have w := congrArg (fun U => splitSpectrum U s k) ext
      rw [Proof.extract _ healthy_one _ _ u.trimmed _ h,
        Proof.extract _ healthy_one _ _ v.trimmed _ h] at w
      exact mul_left_cancel₀ (split_pos _ _ |>.2 k).ne' w
    rw [u.missingIdentity _ (fun m => h (u.nonempty s m)),
      v.missingIdentity _ (fun m => h (v.nonempty s m))]
  intro z g
  rw [u.full,v.full,z]

/-- `thm:tree` Admissibility and inclusion of all supported splits characterize
realizability on a fixed comparison tree. -/
theorem Proof.supported_tree_comparison {X : Type} [Fintype X] [DecidableEq X]
    {anchor : X} (_hn : 3 ≤ Fintype.card X) (u : WeightedTree X anchor)
    (t : TreeSplits X anchor) (model : Model) (ctmc : Bool) :
    (∃ v : WeightedTree X anchor, v.toTreeSplits = t ∧
      (∀ s ∈ v.sides, allowed model ctmc (v.spectrum s)) ∧
      ∀ labels : X → Character, treeFourier u labels = treeFourier v labels) ↔
    (∀ s ∈ u.sides, allowed model ctmc (u.spectrum s)) ∧
      (∀ s ∈ u.sides, u.spectrum s ≠ identity → s ∈ t.sides) := by
  constructor
  · rintro ⟨v,rfl,a,b⟩
    rw [(Proof.tree_unique _ _).mp b]
    refine ⟨fun s _ => ?_,fun s _ h => by_contra fun n => h (v.missingIdentity _ n)⟩
    by_cases m : s ∈ v.sides
    · exact a _ m
    rw [v.missingIdentity _ m]
    exact allowed_id _ _
  rintro ⟨a,b⟩
  have miss (s) (m : s ∉ t.sides) : u.spectrum s = identity := by
    by_cases q : s ∈ u.sides
    · exact by_contra fun h => m (b _ q h)
    exact u.missingIdentity _ q
  have ok (s) : allowed model ctmc (u.spectrum s) := by
    by_cases q : s ∈ u.sides
    · exact a _ q
    rw [u.missingIdentity _ q]
    exact allowed_id _ _
  let v : WeightedTree X anchor := ⟨t,u.spectrum,miss,fun s _ => (ok s).1⟩
  exact ⟨v,rfl,fun s _ => ok s,(Proof.tree_unique u v).mpr rfl⟩

end
end BoundaryTrees
