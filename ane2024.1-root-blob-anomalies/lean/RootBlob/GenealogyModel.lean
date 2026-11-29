module

public import RootBlob.TreePSD
public import RootBlob.Mixture
public import RootBlob.Sampling

@[expose] public section

noncomputable section

namespace RootBlob

open scoped BigOperators

/-- A finite probability distribution on concrete, bijectively labelled rooted
binary genealogies. Different outcomes may have different tree shapes. -/
structure GenealogyLaw (α : Type) where
  outcomeCount : ℕ
  weight : Fin outcomeCount → ℝ
  weight_nonneg : ∀ ω, 0 ≤ weight ω
  weight_sum : ∑ ω, weight ω = 1
  tree : Fin outcomeCount → BinaryTree
  label : ∀ ω, α ≃ (tree ω).Leaves

namespace GenealogyLaw

variable {α : Type}

/-- Quartet expectation, with the concrete tree's clone convention. -/
def kernel (G : GenealogyLaw α) (a b c d : α) : ℝ :=
  mixtureKernel G.weight
    (fun ω a b c d => (G.tree ω).quartet
      (G.label ω a) (G.label ω b) (G.label ω c) (G.label ω d)) a b c d

theorem laws [Fintype α] (G : GenealogyLaw α) : QuartetLaws G.kernel := by
  apply mixture_laws G.weight _ G.weight_sum
  intro ω
  exact quartet_laws_pullback _ (G.tree ω).quartet_laws (G.label ω)

/-- Positivity follows from the concrete finite-tree induction. -/
theorem psd [Fintype α] (G : GenealogyLaw α) : KernelPSD G.kernel := by
  apply mixture_psd G.weight _ G.weight_nonneg
  intro ω
  exact kernel_psd_equiv _ (G.tree ω).quartet_psd (G.label ω)

theorem nonneg (G : GenealogyLaw α) (a b c d : α) : 0 ≤ G.kernel a b c d := by
  unfold kernel mixtureKernel
  apply Finset.sum_nonneg
  intro ω _
  exact mul_nonneg (G.weight_nonneg ω) ((G.tree ω).quartet_nonneg _ _ _ _)

theorem clone (G : GenealogyLaw α) : CloneLaw G.kernel := by
  intro a c d hac had
  unfold kernel mixtureKernel
  calc
    _ = ∑ ω, G.weight ω := by
      apply Finset.sum_congr rfl
      intro ω _
      rw [(G.tree ω).quartet_clone _ _ _
        (fun h => hac ((G.label ω).injective h))
        (fun h => had ((G.label ω).injective h))]
      exact mul_one _
    _ = 1 := G.weight_sum

end GenealogyLaw

/-- Arbitrarily large finite samples from two source populations. -/
abbrev GenealogyFamily := (m : ℕ) → 2 ≤ m → GenealogyLaw (Sample m)

/-- The values at sample sizes below two are immaterial and are set to uniform. -/
def familyKernel (G : GenealogyFamily) (m : ℕ) :
    Sample m → Sample m → Sample m → Sample m → ℝ :=
  if hm : 2 ≤ m then (G m hm).kernel else fun _ _ _ _ => 1 / 3

/-- Concrete genealogy families with consistent mixed-pair marginals give the
matching quartet probability at least one third. No PSD hypothesis is assumed. -/
theorem two_population_matching_bound (G : GenealogyFamily) (q : ℝ)
    (hconsistent : PairConsistent (familyKernel G) q) : 1 / 3 ≤ q := by
  have hq : 0 ≤ q := by
    have h := (G 2 (by decide)).nonneg
      (Sum.inl (0 : Fin 2)) (Sum.inl (1 : Fin 2))
      (Sum.inr (0 : Fin 2)) (Sum.inr (1 : Fin 2))
    have hc := hconsistent 2 (by decide) 0 1 0 1 (by decide) (by decide)
    simp only [familyKernel, dif_pos (by decide : 2 ≤ 2)] at hc
    rwa [hc] at h
  apply extendible_pair_bound (familyKernel G) q hq
  · intro m hm
    simpa only [familyKernel, dif_pos hm] using (G m hm).laws
  · intro m hm
    simpa only [familyKernel, dif_pos hm] using (G m hm).psd
  · intro m hm
    simpa only [familyKernel, dif_pos hm] using (G m hm).clone
  · exact hconsistent

/-- Equal cross resolutions are no more probable than the matching one. -/
theorem matching_dominates_equal_alternatives (p r : ℝ)
    (hp : 1 / 3 ≤ p) (htotal : p + r + r = 1) : r ≤ p := by
  linarith

/-- The bound with probability s that both within-population pairs survive
without coalescence below the shared ancestral structure. -/
theorem genealogy_stem_bound (G : GenealogyFamily) (q s : ℝ)
    (hconsistent : PairConsistent (familyKernel G) q) (hs : 0 ≤ s) :
    1 - 2 * s / 3 ≤ (1 - s) + s * q :=
  stem_coalescence_bound q s (two_population_matching_bound G q hconsistent) hs

theorem genealogy_stem_strict (G : GenealogyFamily) (q s : ℝ)
    (hconsistent : PairConsistent (familyKernel G) q)
    (hs : 0 ≤ s) (hs1 : s < 1) : 1 / 3 < (1 - s) + s * q := by
  have h := genealogy_stem_bound G q s hconsistent hs
  linarith

end RootBlob
