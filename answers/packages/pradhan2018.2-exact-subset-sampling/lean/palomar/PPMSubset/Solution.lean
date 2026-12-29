import PPMSubset.Separation
import PPMSubset.CyclicTransport
import PPMSubset.ProfileZero

open scoped BigOperators
open Classical
open PPMSubset
namespace PPMSubsetChallenge
noncomputable section
variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

theorem parent_count_eq_families (a : β → Finset α → Prop) :
    (parentCount a : ℤ) = familyCount a := by
  exact PPMSubset.parent_count_eq_families a

theorem partition_iff_cover_rank (C : Family α β) :
    Partition C ↔ Support C = Finset.univ ∧ Rank C = Fintype.card α := by
  exact PPMSubset.partition_iff_cover_rank C

theorem ranked_product_expansion (a : β → Finset α → Prop) (S : Finset α) :
    rankedProduct a S =
      ∑ C : Family α β,
        if Admissible a C ∧ Rank C = Fintype.card α ∧ Support C ⊆ S then 1 else 0 := by
  exact PPMSubset.ranked_product_expansion a S

theorem parent_count_mobius (a : β → Finset α → Prop) :
    (parentCount a : ℤ) = mobiusCount a := by
  exact PPMSubset.parent_count_mobius a

theorem ranked_rooted {n : ℕ} (p : Fin n → Fin (n + 1)) (h : Ranked n p) :
    Rooted n p := by
  exact PPMSubset.ranked_rooted p h

theorem ppm_feasible_rooted {n : ℕ} {σ : Type*}
    (f : Fin (n + 1) → σ → ℚ) (p : Fin n → Fin (n + 1))
    (h : FeasibleParent (ppmLocal f) p) : Rooted n p := by
  exact PPMSubset.ppm_feasible_rooted f p h

theorem abundance_nonnegative_iff {n : ℕ} {σ : Type*}
    (f : Fin (n + 1) → σ → ℚ) (p : Fin n → Fin (n + 1)) (v : Fin (n + 1)) :
    (∀ s, 0 ≤ f v s - ∑ x ∈ children p v, f x.succ s) ↔
      sumCondition f v (children p v) := by
  exact PPMSubset.abundance_nonnegative_iff f p v

theorem completion_partition {Ω γ : Type*} [Fintype Ω] [Fintype γ]
    [DecidableEq Ω] [DecidableEq γ] (P : Ω → Prop) (g : Ω → γ) :
    completions P = ∑ y : γ, completions (fun w => P w ∧ g w = y) := by
  exact PPMSubset.completion_partition P g

theorem prefix_count_zero {n : ℕ} {γ : Type*} [Fintype γ]
    (P : (Fin n → γ) → Prop) (p : Fin n → γ) :
    prefixCount P p 0 = completions P := by
  exact PPMSubset.prefix_count_zero P p

theorem prefix_count_full {n : ℕ} {γ : Type*} [Fintype γ]
    (P : (Fin n → γ) → Prop) (p : Fin n → γ) (hp : P p) :
    prefixCount P p n = 1 := by
  exact PPMSubset.prefix_count_full P p hp

theorem prefix_count_positive {n : ℕ} {γ : Type*} [Fintype γ]
    (P : (Fin n → γ) → Prop) (p : Fin n → γ) (hp : P p) (k : ℕ) :
    0 < prefixCount P p k := by
  exact PPMSubset.prefix_count_positive P p hp k

theorem prefix_count_step {n : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]
    (P : (Fin n → γ) → Prop) (p : Fin n → γ) (k : Fin n) :
    prefixCount P p k.val = ∑ y : γ,
      completions (fun q => (P q ∧ ∀ i, i.val < k.val → q i = p i) ∧ q k = y) := by
  exact PPMSubset.prefix_count_step P p k

theorem prefix_count_next {n : ℕ} {γ : Type*} [Fintype γ]
    (P : (Fin n → γ) → Prop) (p : Fin n → γ) (k : Fin n) :
    prefixCount P p (k.val + 1) =
      completions (fun q => (P q ∧ ∀ i, i.val < k.val → q i = p i) ∧
        q k = p k) := by
  exact PPMSubset.prefix_count_next P p k

theorem self_reduction_uniform {n : ℕ} {γ : Type*} [Fintype γ]
    (P : (Fin n → γ) → Prop) (p : Fin n → γ) (hp : P p) :
    (∏ k ∈ Finset.range n,
      (prefixCount P p (k + 1) : ℚ) / prefixCount P p k) =
      1 / (completions P : ℚ) := by
  exact PPMSubset.self_reduction_uniform P p hp

theorem ppm_self_reduction_uniform {n : ℕ} {σ : Type*}
    (f : Fin (n + 1) → σ → ℚ) (p : Fin n → Fin (n + 1))
    (hp : FeasibleParent (ppmLocal f) p) :
    (∏ k ∈ Finset.range n,
      (prefixCount (FeasibleParent (ppmLocal f)) p (k + 1) : ℚ) /
        prefixCount (FeasibleParent (ppmLocal f)) p k) =
      1 / (completions (FeasibleParent (ppmLocal f)) : ℚ) := by
  exact PPMSubset.ppm_self_reduction_uniform f p hp

theorem edge_marginal {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P E : Ω → Prop) (h : completions P ≠ 0) :
    (completions (fun w => P w ∧ E w) : ℚ) / completions P +
      (completions (fun w => P w ∧ ¬E w) : ℚ) / completions P = 1 := by
  exact PPMSubset.edge_marginal P E h

theorem separation_bounds (n : ℕ) (v : Fin (n + 1)) :
    1 / 2 < separationFreq n v () ∧ separationFreq n v () ≤ 1 := by
  exact PPMSubset.separation_bounds n v

theorem separation_unique {n : ℕ} (p : Fin n → Fin (n + 1))
    (h : FeasibleParent (ppmLocal (separationFreq n)) p) : p = chainParent n := by
  exact PPMSubset.separation_unique p h

theorem separation_count_one (n : ℕ) :
    parentCount (ppmLocal (separationFreq n)) = 1 := by
  exact PPMSubset.separation_count_one n

theorem ranked_parent_count (n : ℕ) :
    Fintype.card {p : Fin n → Fin (n + 1) // Ranked n p} = n.factorial := by
  exact PPMSubset.ranked_parent_count n

theorem rejection_success_probability (n : ℕ) :
    (parentCount (ppmLocal (separationFreq n)) : ℚ) /
      Fintype.card {p : Fin n → Fin (n + 1) // Ranked n p} = 1 / n.factorial := by
  exact PPMSubset.rejection_success_probability n


section CyclicTargets
open PPMSubset.Cyclic
attribute [local instance] Classical.propDecidable
variable {a : Option α → Finset α → Prop} {S : Finset α}

theorem root_component_count :
    Fintype.card (BMaps a S) =
      ∑ T : {T : Finset α // T ⊆ S},
        Fintype.card (Trees a T.val) * Fintype.card (AMaps a (S \ T.val)) := by
  exact PPMSubset.Cyclic.root_component_count (a := a) (S := S)

theorem empty_A_count : Fintype.card (AMaps a (∅ : Finset α)) = 1 := by
  exact PPMSubset.Cyclic.empty_A_count (a := a)

theorem tree_count_recurrence :
    TreeCount a S = BCount a S - ProperCount a S := by
  exact PPMSubset.Cyclic.tree_count_recurrence (a := a) (S := S)

theorem BCount_parentCount :
    BCount a S = parentCount (liftedLocal a S (bEmbedding S)) := by
  exact PPMSubset.Cyclic.BCount_parentCount (a := a) (S := S)

theorem ACount_parentCount :
    ACount a S = parentCount (liftedLocal a S (aEmbedding S)) := by
  exact PPMSubset.Cyclic.ACount_parentCount (a := a) (S := S)

theorem BCount_mobius :
    (BCount a S : ℤ) = mobiusCount (liftedLocal a S (bEmbedding S)) := by
  exact PPMSubset.Cyclic.BCount_mobius (a := a) (S := S)

theorem ACount_mobius :
    (ACount a S : ℤ) = mobiusCount (liftedLocal a S (aEmbedding S)) := by
  exact PPMSubset.Cyclic.ACount_mobius (a := a) (S := S)

theorem cyclic_self_reduction_uniform {n : ℕ}
    (a : Option (Fin n) → Finset (Fin n) → Prop)
    (p : Fin n → Option (Fin n))
    (hp : TreeValid a Finset.univ p) :
    (∏ k ∈ Finset.range n,
      (prefixCount (TreeValid a Finset.univ) p (k + 1) : ℚ) /
        prefixCount (TreeValid a Finset.univ) p k) =
      1 / (completions (TreeValid a Finset.univ) : ℚ) := by
  exact PPMSubset.Cyclic.cyclic_self_reduction_uniform a p hp


end CyclicTargets
section ProfileTargets
open PPMSubset.Profile
attribute [local instance] Classical.propDecidable
variable {γ σ : Type*} [Fintype γ] [DecidableEq γ]

theorem two_profile_equivalence (u v : σ → ℚ) (H : TwoProfiles u v) :
    Nonempty (Trees (α := α ⊕ β) (twoFreq u v) ≃
      Chains α × Bundles (β := β) u v) := by
  exact PPMSubset.Profile.two_profile_equivalence u v H

theorem assemble_parts (u v : σ → ℚ) (H : TwoProfiles u v)
    (p : α ⊕ β → Option (α ⊕ β)) (hp : Feasible (twoFreq u v) p) :
    assemble (topPart p) (bottomPart p) = p := by
  exact PPMSubset.Profile.assemble_parts u v H p hp

theorem root_capacity_card (u v : σ → ℚ) (g : β → Option β) :
    RootCapacity u v g ↔ ∀ s, ((Roots g).card : ℚ) * v s ≤ u s := by
  exact PPMSubset.Profile.root_capacity_card u v g

theorem two_profile_count (u v : σ → ℚ) (H : TwoProfiles u v) :
    Fintype.card (Trees (α := α ⊕ β) (twoFreq u v)) =
      Fintype.card (Chains α) * Fintype.card (Bundles (β := β) u v) := by
  exact PPMSubset.Profile.two_profile_count u v H

theorem zero_graft_equivalence (f : Option α → σ → ℚ)
    (hn : ∀ a s, 0 ≤ f (some a) s) (hpos : ∀ a, ∃ s, 0 < f (some a) s) :
    Nonempty (Trees (α := α ⊕ β) (zeroExtension f) ≃
      Trees f × ZeroForests α β) := by
  exact PPMSubset.Profile.zero_graft_equivalence f hn hpos

theorem joinZero_parts (f : Option α → σ → ℚ)
    (hn : ∀ a s, 0 ≤ f (some a) s) (hpos : ∀ a, ∃ s, 0 < f (some a) s)
    (p : α ⊕ β → Option (α ⊕ β)) (hp : Feasible (zeroExtension f) p) :
    joinZero (topPart p) (fun b => p (.inr b)) = p := by
  exact PPMSubset.Profile.joinZero_parts f hn hpos p hp

theorem zero_graft_count (f : Option α → σ → ℚ)
    (hn : ∀ a s, 0 ≤ f (some a) s) (hpos : ∀ a, ∃ s, 0 < f (some a) s) :
    Fintype.card (Trees (α := α ⊕ β) (zeroExtension f)) =
      Fintype.card (Trees f) * Fintype.card (ZeroForests α β) := by
  exact PPMSubset.Profile.zero_graft_count f hn hpos

theorem full_profile_equivalence (u v : σ → ℚ) (H : TwoProfiles u v) :
    Nonempty (Trees (α := (α ⊕ β) ⊕ γ) (zeroExtension (twoFreq u v)) ≃
      (Chains α × Bundles (β := β) u v) × ZeroForests (α ⊕ β) γ) := by
  exact PPMSubset.Profile.full_profile_equivalence u v H

theorem full_profile_count (u v : σ → ℚ) (H : TwoProfiles u v) :
    Fintype.card (Trees (α := (α ⊕ β) ⊕ γ) (zeroExtension (twoFreq u v))) =
      (Fintype.card (Chains α) * Fintype.card (Bundles (β := β) u v)) *
        Fintype.card (ZeroForests (α ⊕ β) γ) := by
  exact PPMSubset.Profile.full_profile_count u v H

theorem full_profile_uniform_mass (u v : σ → ℚ) (H : TwoProfiles u v) :
    ((1 : ℚ) / Fintype.card (Chains α)) *
      (1 / Fintype.card (Bundles (β := β) u v)) *
      (1 / Fintype.card (ZeroForests (α ⊕ β) γ)) =
      1 / Fintype.card (Trees (α := (α ⊕ β) ⊕ γ) (zeroExtension (twoFreq u v))) := by
  exact PPMSubset.Profile.full_profile_uniform_mass u v H

end ProfileTargets
end
end PPMSubsetChallenge
