import PPMSubset.Defs
import PPMSubset.CyclicTransportDefs
import PPMSubset.ProfileDefs

open scoped BigOperators
open Classical
open PPMSubset
namespace PPMSubsetChallenge
noncomputable section
variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

theorem parent_count_eq_families (a : β → Finset α → Prop) :
    (parentCount a : ℤ) = familyCount a := by
  sorry

theorem partition_iff_cover_rank (C : Family α β) :
    Partition C ↔ Support C = Finset.univ ∧ Rank C = Fintype.card α := by
  sorry

theorem ranked_product_expansion (a : β → Finset α → Prop) (S : Finset α) :
    rankedProduct a S =
      ∑ C : Family α β,
        if Admissible a C ∧ Rank C = Fintype.card α ∧ Support C ⊆ S then 1 else 0 := by
  sorry

theorem parent_count_mobius (a : β → Finset α → Prop) :
    (parentCount a : ℤ) = mobiusCount a := by
  sorry

theorem ranked_rooted {n : ℕ} (p : Fin n → Fin (n + 1)) (h : Ranked n p) :
    Rooted n p := by
  sorry

theorem ppm_feasible_rooted {n : ℕ} {σ : Type*}
    (f : Fin (n + 1) → σ → ℚ) (p : Fin n → Fin (n + 1))
    (h : FeasibleParent (ppmLocal f) p) : Rooted n p := by
  sorry

theorem abundance_nonnegative_iff {n : ℕ} {σ : Type*}
    (f : Fin (n + 1) → σ → ℚ) (p : Fin n → Fin (n + 1)) (v : Fin (n + 1)) :
    (∀ s, 0 ≤ f v s - ∑ x ∈ children p v, f x.succ s) ↔
      sumCondition f v (children p v) := by
  sorry

theorem completion_partition {Ω γ : Type*} [Fintype Ω] [Fintype γ]
    [DecidableEq Ω] [DecidableEq γ] (P : Ω → Prop) (g : Ω → γ) :
    completions P = ∑ y : γ, completions (fun w => P w ∧ g w = y) := by
  sorry

theorem prefix_count_zero {n : ℕ} {γ : Type*} [Fintype γ]
    (P : (Fin n → γ) → Prop) (p : Fin n → γ) :
    prefixCount P p 0 = completions P := by
  sorry

theorem prefix_count_full {n : ℕ} {γ : Type*} [Fintype γ]
    (P : (Fin n → γ) → Prop) (p : Fin n → γ) (hp : P p) :
    prefixCount P p n = 1 := by
  sorry

theorem prefix_count_positive {n : ℕ} {γ : Type*} [Fintype γ]
    (P : (Fin n → γ) → Prop) (p : Fin n → γ) (hp : P p) (k : ℕ) :
    0 < prefixCount P p k := by
  sorry

theorem prefix_count_step {n : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]
    (P : (Fin n → γ) → Prop) (p : Fin n → γ) (k : Fin n) :
    prefixCount P p k.val = ∑ y : γ,
      completions (fun q => (P q ∧ ∀ i, i.val < k.val → q i = p i) ∧ q k = y) := by
  sorry

theorem prefix_count_next {n : ℕ} {γ : Type*} [Fintype γ]
    (P : (Fin n → γ) → Prop) (p : Fin n → γ) (k : Fin n) :
    prefixCount P p (k.val + 1) =
      completions (fun q => (P q ∧ ∀ i, i.val < k.val → q i = p i) ∧
        q k = p k) := by
  sorry

theorem self_reduction_uniform {n : ℕ} {γ : Type*} [Fintype γ]
    (P : (Fin n → γ) → Prop) (p : Fin n → γ) (hp : P p) :
    (∏ k ∈ Finset.range n,
      (prefixCount P p (k + 1) : ℚ) / prefixCount P p k) =
      1 / (completions P : ℚ) := by
  sorry

theorem ppm_self_reduction_uniform {n : ℕ} {σ : Type*}
    (f : Fin (n + 1) → σ → ℚ) (p : Fin n → Fin (n + 1))
    (hp : FeasibleParent (ppmLocal f) p) :
    (∏ k ∈ Finset.range n,
      (prefixCount (FeasibleParent (ppmLocal f)) p (k + 1) : ℚ) /
        prefixCount (FeasibleParent (ppmLocal f)) p k) =
      1 / (completions (FeasibleParent (ppmLocal f)) : ℚ) := by
  sorry

theorem edge_marginal {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P E : Ω → Prop) (h : completions P ≠ 0) :
    (completions (fun w => P w ∧ E w) : ℚ) / completions P +
      (completions (fun w => P w ∧ ¬E w) : ℚ) / completions P = 1 := by
  sorry

theorem separation_bounds (n : ℕ) (v : Fin (n + 1)) :
    1 / 2 < separationFreq n v () ∧ separationFreq n v () ≤ 1 := by
  sorry

theorem separation_unique {n : ℕ} (p : Fin n → Fin (n + 1))
    (h : FeasibleParent (ppmLocal (separationFreq n)) p) : p = chainParent n := by
  sorry

theorem separation_count_one (n : ℕ) :
    parentCount (ppmLocal (separationFreq n)) = 1 := by
  sorry

theorem ranked_parent_count (n : ℕ) :
    Fintype.card {p : Fin n → Fin (n + 1) // Ranked n p} = n.factorial := by
  sorry

theorem rejection_success_probability (n : ℕ) :
    (parentCount (ppmLocal (separationFreq n)) : ℚ) /
      Fintype.card {p : Fin n → Fin (n + 1) // Ranked n p} = 1 / n.factorial := by
  sorry


section CyclicTargets
open PPMSubset.Cyclic
attribute [local instance] Classical.propDecidable
variable {a : Option α → Finset α → Prop} {S : Finset α}

theorem root_component_count :
    Fintype.card (BMaps a S) =
      ∑ T : {T : Finset α // T ⊆ S},
        Fintype.card (Trees a T.val) * Fintype.card (AMaps a (S \ T.val)) := by
  sorry

theorem empty_A_count : Fintype.card (AMaps a (∅ : Finset α)) = 1 := by
  sorry

theorem tree_count_recurrence :
    TreeCount a S = BCount a S - ProperCount a S := by
  sorry

theorem BCount_parentCount :
    BCount a S = parentCount (liftedLocal a S (bEmbedding S)) := by
  sorry

theorem ACount_parentCount :
    ACount a S = parentCount (liftedLocal a S (aEmbedding S)) := by
  sorry

theorem BCount_mobius :
    (BCount a S : ℤ) = mobiusCount (liftedLocal a S (bEmbedding S)) := by
  sorry

theorem ACount_mobius :
    (ACount a S : ℤ) = mobiusCount (liftedLocal a S (aEmbedding S)) := by
  sorry

theorem cyclic_self_reduction_uniform {n : ℕ}
    (a : Option (Fin n) → Finset (Fin n) → Prop)
    (p : Fin n → Option (Fin n))
    (hp : TreeValid a Finset.univ p) :
    (∏ k ∈ Finset.range n,
      (prefixCount (TreeValid a Finset.univ) p (k + 1) : ℚ) /
        prefixCount (TreeValid a Finset.univ) p k) =
      1 / (completions (TreeValid a Finset.univ) : ℚ) := by
  sorry


end CyclicTargets
section ProfileTargets
open PPMSubset.Profile
attribute [local instance] Classical.propDecidable
variable {γ σ : Type*} [Fintype γ] [DecidableEq γ]

theorem two_profile_equivalence (u v : σ → ℚ) (H : TwoProfiles u v) :
    Nonempty (Trees (α := α ⊕ β) (twoFreq u v) ≃
      Chains α × Bundles (β := β) u v) := by
  sorry

theorem assemble_parts (u v : σ → ℚ) (H : TwoProfiles u v)
    (p : α ⊕ β → Option (α ⊕ β)) (hp : Feasible (twoFreq u v) p) :
    assemble (topPart p) (bottomPart p) = p := by
  sorry

theorem root_capacity_card (u v : σ → ℚ) (g : β → Option β) :
    RootCapacity u v g ↔ ∀ s, ((Roots g).card : ℚ) * v s ≤ u s := by
  sorry

theorem two_profile_count (u v : σ → ℚ) (H : TwoProfiles u v) :
    Fintype.card (Trees (α := α ⊕ β) (twoFreq u v)) =
      Fintype.card (Chains α) * Fintype.card (Bundles (β := β) u v) := by
  sorry

theorem zero_graft_equivalence (f : Option α → σ → ℚ)
    (hn : ∀ a s, 0 ≤ f (some a) s) (hpos : ∀ a, ∃ s, 0 < f (some a) s) :
    Nonempty (Trees (α := α ⊕ β) (zeroExtension f) ≃
      Trees f × ZeroForests α β) := by
  sorry

theorem joinZero_parts (f : Option α → σ → ℚ)
    (hn : ∀ a s, 0 ≤ f (some a) s) (hpos : ∀ a, ∃ s, 0 < f (some a) s)
    (p : α ⊕ β → Option (α ⊕ β)) (hp : Feasible (zeroExtension f) p) :
    joinZero (topPart p) (fun b => p (.inr b)) = p := by
  sorry

theorem zero_graft_count (f : Option α → σ → ℚ)
    (hn : ∀ a s, 0 ≤ f (some a) s) (hpos : ∀ a, ∃ s, 0 < f (some a) s) :
    Fintype.card (Trees (α := α ⊕ β) (zeroExtension f)) =
      Fintype.card (Trees f) * Fintype.card (ZeroForests α β) := by
  sorry

theorem full_profile_equivalence (u v : σ → ℚ) (H : TwoProfiles u v) :
    Nonempty (Trees (α := (α ⊕ β) ⊕ γ) (zeroExtension (twoFreq u v)) ≃
      (Chains α × Bundles (β := β) u v) × ZeroForests (α ⊕ β) γ) := by
  sorry

theorem full_profile_count (u v : σ → ℚ) (H : TwoProfiles u v) :
    Fintype.card (Trees (α := (α ⊕ β) ⊕ γ) (zeroExtension (twoFreq u v))) =
      (Fintype.card (Chains α) * Fintype.card (Bundles (β := β) u v)) *
        Fintype.card (ZeroForests (α ⊕ β) γ) := by
  sorry

theorem full_profile_uniform_mass (u v : σ → ℚ) (H : TwoProfiles u v) :
    ((1 : ℚ) / Fintype.card (Chains α)) *
      (1 / Fintype.card (Bundles (β := β) u v)) *
      (1 / Fintype.card (ZeroForests (α ⊕ β) γ)) =
      1 / Fintype.card (Trees (α := (α ⊕ β) ⊕ γ) (zeroExtension (twoFreq u v))) := by
  sorry

end ProfileTargets
end
end PPMSubsetChallenge
