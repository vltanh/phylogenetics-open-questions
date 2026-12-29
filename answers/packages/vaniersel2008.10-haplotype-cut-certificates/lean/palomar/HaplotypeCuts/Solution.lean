module

public import HaplotypeCuts.Mixed
public import HaplotypeCuts.Solve
public import HaplotypeCuts.Examples

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace HaplotypeCutsChallenge
open HaplotypeCuts
open Finset
open scoped Classical

theorem smallCutSpan_eq_top {E V : Type*} [Fintype E]
    [Fintype V] (a b : E → V) (ℓ : ℕ)
    (hsep : ∀ u v : V, u ≠ v → ∃ c : Cut V,
      cutSize a b c ≤ ℓ ∧ c u ≠ c v) :
    smallCutSpan a b ℓ = ⊤ := by
  exact HaplotypeCuts.smallCutSpan_eq_top a b ℓ hsep

theorem cutCertificate_exists {E V : Type*} [Fintype E]
    [Fintype V] [Nonempty V] (a b : E → V) (ℓ : ℕ)
    (hsep : ∀ u v : V, u ≠ v → ∃ c : Cut V,
      cutSize a b c ≤ ℓ ∧ c u ≠ c v) :
    Nonempty (CutCertificate a b ℓ) := by
  exact HaplotypeCuts.cutCertificate_exists a b ℓ hsep

theorem cut_basis_density {E V : Type*} [Fintype E] [DecidableEq V]
    (a b : E → V) {C : Finset (Cut V)} (hc : SpanningCuts C)
    (hn : ∀ e, a e ≠ b e)
    (hi : ∀ e f, (a e = a f ∧ b e = b f) ∨ (a e = b f ∧ b e = a f) → e = f) :
    2 * Fintype.card E ≤ (∑ c ∈ C, cutSize a b c) + C.card := by
  exact HaplotypeCuts.cut_basis_density a b hc hn hi

theorem certificate_density {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]
    (a b : E → V) {ℓ : ℕ} (cert : CutCertificate a b ℓ)
    (hn : ∀ e, a e ≠ b e)
    (hi : ∀ e f, (a e = a f ∧ b e = b f) ∨ (a e = b f ∧ b e = a f) → e = f) :
    2 * Fintype.card E ≤ (ℓ + 1) * (Fintype.card V - 1) := by
  exact HaplotypeCuts.certificate_density a b cert hn hi

theorem coordinate_small_separation {E V J : Type*} [Fintype E]
    {g : E → Genotype J} {h : V → Haplotype J} {a b : E → V} {ℓ : ℕ}
    (res : Resolves g h a b) (hh : Function.Injective h) (bound : ColumnBound g ℓ) :
    ∀ u v, u ≠ v → ∃ c : Cut V, cutSize a b c ≤ ℓ ∧ c u ≠ c v := by
  exact HaplotypeCuts.coordinate_small_separation res hh bound

theorem general_lbsha {E V J : Type*} [Fintype E] [Fintype V]
    [DecidableEq V] [Nonempty V]
    {g : E → Genotype J} {h : V → Haplotype J} {a b : E → V} {ℓ : ℕ}
    (res : Resolves g h a b) (nt : Nontrivial g)
    (hg : Function.Injective g) (hh : Function.Injective h)
    (bound : ColumnBound g ℓ) :
    2 * Fintype.card E ≤ (ℓ + 1) * (Fintype.card V - 1) := by
  exact HaplotypeCuts.general_lbsha res nt hg hh bound

theorem used_resolution_approximation {E V W J : Type*}
    [Fintype E] [Fintype V] [Fintype W] [DecidableEq W] [Nonempty W]
    {g : E → Genotype J} {h₁ : V → Haplotype J} {h₂ : W → Haplotype J}
    {a₁ b₁ : E → V} {a₂ b₂ : E → W} {ℓ : ℕ}
    (_res₁ : Resolves g h₁ a₁ b₁) (res₂ : Resolves g h₂ a₂ b₂)
    (nt : Nontrivial g) (hg : Function.Injective g) (hh₂ : Function.Injective h₂)
    (bound : ColumnBound g ℓ)
    (used : ∀ v, (∃ e, a₁ e = v) ∨ (∃ e, b₁ e = v)) :
    Fintype.card V < (ℓ + 1) * Fintype.card W := by
  exact HaplotypeCuts.used_resolution_approximation _res₁ res₂ nt hg hh₂ bound used

theorem example_valid : Resolves exampleG exampleH exampleA exampleB ∧
    Nontrivial exampleG ∧ Function.Injective exampleG ∧
    Function.Injective exampleH ∧ ColumnBound exampleG 2 := by
  exact HaplotypeCuts.example_valid

theorem example_optimal {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {h : V → Haplotype (Fin 4)} {a b : Fin 6 → V}
    (res : Resolves exampleG h a b) (hh : Function.Injective h) :
    5 ≤ Fintype.card V := by
  exact HaplotypeCuts.example_optimal res hh

theorem square_valid : Resolves squareG squareH squareA squareB ∧
    Nontrivial squareG ∧ Function.Injective squareG ∧
    Function.Injective squareH ∧ ColumnBound squareG 2 := by
  exact HaplotypeCuts.square_valid

theorem square_incompatible : ¬ ∃ u v w : Haplotype (Fin 2),
    blend u v = squareG 0 ∧ blend u w = squareG 1 := by
  exact HaplotypeCuts.square_incompatible

theorem square_optimal {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {h : V → Haplotype (Fin 2)} {a b : Fin 4 → V}
    (res : Resolves squareG h a b) (hh : Function.Injective h) :
    4 ≤ Fintype.card V := by
  exact HaplotypeCuts.square_optimal res hh

theorem alleleCompatible_iff {J : Type*} (g f : Genotype J) :
    AlleleCompatible g f ↔ RowCompatible g f := by
  exact HaplotypeCuts.alleleCompatible_iff g f

theorem incompatible_rows_lower_bound {E U V J : Type*} [Fintype U] [Fintype V]
    {g : E → Genotype J} {h : V → Haplotype J} {a b : E → V}
    (res : Resolves g h a b) (nt : Nontrivial g) (row : U → E)
    (incompatible : ∀ u v, u ≠ v → ¬ RowCompatible (g (row u)) (g (row v))) :
    2 * Fintype.card U ≤ Fintype.card V := by
  exact HaplotypeCuts.incompatible_rows_lower_bound res nt row incompatible

theorem matching_resolution_approximation {P U V W J : Type*}
    [Fintype P] [Fintype U] [Fintype V] [Fintype W]
    [DecidableEq W] [Nonempty W]
    {g : P ⊕ (P ⊕ U) → Genotype J}
    {h₁ : V → Haplotype J} {h₂ : W → Haplotype J}
    {a₁ b₁ : P ⊕ (P ⊕ U) → V} {a₂ b₂ : P ⊕ (P ⊕ U) → W} {ell : Nat}
    (_res₁ : Resolves g h₁ a₁ b₁) (res₂ : Resolves g h₂ a₂ b₂)
    (nt : Nontrivial g) (hg : Function.Injective g) (hh₂ : Function.Injective h₂)
    (bound : ColumnBound g ell)
    (shared : ∀ p, a₁ (Sum.inl p) = a₁ (Sum.inr (Sum.inl p)))
    (used : ∀ v, (∃ e, a₁ e = v) ∨ (∃ e, b₁ e = v))
    (unmatched : ∀ u v, u ≠ v →
      ¬ RowCompatible (g (Sum.inr (Sum.inr u))) (g (Sum.inr (Sum.inr v)))) :
    4 * Fintype.card V < (3 * ell + 4) * Fintype.card W := by
  exact HaplotypeCuts.matching_resolution_approximation _res₁ res₂ nt hg hh₂ bound shared used unmatched

theorem greedy_correct {E J : Type*} [LinearOrder E] [Fintype J]
    (g : E → Genotype J) (S : Finset E) : GreedyCorrect g S (greedy g S) := by
  exact HaplotypeCuts.greedy_correct g S

theorem greedy_resolution_approximation {E W J : Type*}
    [Fintype E] [LinearOrder E] [Fintype J] [Fintype W] [DecidableEq W] [Nonempty W]
    {g : E → Genotype J} {h : W → Haplotype J} {a b : E → W} {ell : Nat}
    (res : Resolves g h a b) (nt : Nontrivial g)
    (hg : Function.Injective g) (hh : Function.Injective h) (bound : ColumnBound g ell) :
    4 * (greedy g Finset.univ).haplotypes.card < (3 * ell + 4) * Fintype.card W := by
  exact HaplotypeCuts.greedy_resolution_approximation res nt hg hh bound

theorem mixed_resolves {J E : Type*} [Fintype J] [Fintype E] [LinearOrder E]
    (pick : Pick (Haplotype J)) (g : E → Genotype J) :
    ∀ e, ∃ a ∈ mixed pick g, ∃ b ∈ mixed pick g, blend a b = g e := by
  exact HaplotypeCuts.mixed_resolves pick g

theorem mixed_bound {J E : Type*} [Fintype J] [Fintype E] {g : E → Genotype J} {H : Vertices J} {ℓ : ℕ} [LinearOrder E]
    (pick : Pick (Haplotype J)) (hg : Function.Injective g)
    (bound : ColumnBound g ℓ) (two : 2 ≤ ℓ) (pos : H.Nonempty)
    (comp : ∀ e, ∃ a ∈ H, ∃ b ∈ H, blend a b = g e) :
    4 * (mixed pick g).card + (ℓ - 2) * (fixedRows g).card + 2 * (ℓ + 1) ≤
      (3 * ℓ + 4) * H.card := by
  exact HaplotypeCuts.mixed_bound pick hg bound two pos comp

theorem mixed_approximation {J E : Type*} [Fintype J] [Fintype E] {g : E → Genotype J} {H : Vertices J} {ℓ : ℕ} [LinearOrder E]
    (pick : Pick (Haplotype J)) (hg : Function.Injective g)
    (bound : ColumnBound g ℓ) (two : 2 ≤ ℓ) (pos : H.Nonempty)
    (comp : ∀ e, ∃ a ∈ H, ∃ b ∈ H, blend a b = g e) :
    4 * (mixed pick g).card < (3 * ℓ + 4) * H.card := by
  exact HaplotypeCuts.mixed_approximation pick hg bound two pos comp

theorem mpph_iff {J : Type*}
    (S : Finset (Genotype J)) (p : ℕ) :
    MPPH S p ↔ Affordable S (fun _ => true) p := by
  exact HaplotypeCuts.mpph_iff S p

theorem strip_iff {J : Type*} [Fintype J] [DecidableEq J] {S : Finset (Genotype J)} {g : Genotype J} {i : J} {c : Bool}
    (pend : Pendant S g i c) (d : Genotype J → Bool) (p : ℕ) :
    Affordable S d p ↔ (d g).toNat ≤ p ∧
      Affordable (strip S g i c) (relax S d g) (p - (d g).toNat) := by
  exact HaplotypeCuts.strip_iff pend d p

theorem strip_progress {J : Type*} [Fintype J] [DecidableEq J] {S : Finset (Genotype J)} {g : Genotype J} {i : J} {c : Bool}
    (pend : Pendant S g i c) {k : ℕ} (sp : Sparse S k) :
    Sparse (strip S g i c) k ∧
      (activeSites (strip S g i c)).card < (activeSites S).card := by
  exact HaplotypeCuts.strip_progress pend sp

theorem true_phase_passes {J : Type*} {S : Finset (Genotype J)} {P : Finset (Haplotype J)} {g : Genotype J} {u v : Haplotype J} {i j : J}
    (hP : Covers S P) (perf : Perfect P) (hu : u ∈ P) (hv : v ∈ P)
    (res : blend u v = g) (hi : g i = 2) (hj : g j = 2) :
    Passes S i j (u i != u j) := by
  exact HaplotypeCuts.true_phase_passes hP perf hu hv res hi hj

theorem unique_phase {J : Type*} {S : Finset (Genotype J)} {P : Finset (Haplotype J)} {g : Genotype J} {i j : J} {r s : Bool}
    (hP : Covers S P) (perf : Perfect P) (sp : Sparse S 2) (red : Reduced S)
    (hg : g ∈ S) (gi : g i = 2) (gj : g j = 2)
    (p : Passes S i j r) (q : Passes S i j s) : r = s := by
  exact HaplotypeCuts.unique_phase hP perf sp red hg gi gj p q

theorem forced_pair {J : Type*} [Fintype J] [LinearOrder J] {S : Finset (Genotype J)} {P : Finset (Haplotype J)} {g : Genotype J} {u v : Haplotype J}
    (hP : Covers S P) (perf : Perfect P) (sp : Sparse S 2)
    (red : Reduced S) (hg : g ∈ S) (hu : u ∈ P) (hv : v ∈ P) (res : blend u v = g) :
    (reference S g = u ∧ otherHaplotype g (reference S g) = v) ∨
    (reference S g = v ∧ otherHaplotype g (reference S g) = u) := by
  exact HaplotypeCuts.forced_pair hP perf sp red hg hu hv res

theorem support_covers {J : Type*} [Fintype J] [LinearOrder J]
    (S : Finset (Genotype J)) : Covers S (support S) := by
  exact HaplotypeCuts.support_covers S

theorem support_subset {J : Type*} [Fintype J] [LinearOrder J] {S : Finset (Genotype J)} {P : Finset (Haplotype J)}
    (hP : Covers S P) (perf : Perfect P) (sp : Sparse S 2)
    (red : Reduced S) : support S ⊆ P := by
  exact HaplotypeCuts.support_subset hP perf sp red

theorem fringe_nonempty {J : Type*} [Fintype J] {V : Vertices J} {E : Edges J}
    (graph : Narrow V E) (ne : V.Nonempty) :
    (fringe V E).Nonempty := by
  exact HaplotypeCuts.fringe_nonempty graph ne

theorem small_step {J : Type*} [Fintype J] {V : Vertices J} {E : Edges J} {v : Haplotype J}
    (graph : Narrow V E) (hv : v ∈ fringe V E) :
    (neighbors E v).card ≤ 2 ∧ Narrow (V.erase v) (fill E v) := by
  exact HaplotypeCuts.small_step graph hv

theorem phaseGraph_narrow {J : Type*} [Fintype J] [LinearOrder J] {S : Finset (Genotype J)}
    (sp : Sparse S 2) : Narrow (support S) (phaseGraph S) := by
  exact HaplotypeCuts.phaseGraph_narrow sp

theorem tabulate_size {J : Type*} [Fintype J]
    (N : Vertices J) (f : Vertices J → ℕ) (hn : N.card ≤ 2) :
    (tabulate N f).data.card ≤ 4 := by
  exact HaplotypeCuts.tabulate_size N f hn

theorem contract_fits {J : Type*} [Fintype J] {V : Vertices J} {E : Edges J} {W : Tables J} {v : Haplotype J}
    (graph : Narrow V E) (fits : Fits V E W)
    (hv : v ∈ fringe V E) :
    Fits (V.erase v) (fill E v) (contract E W v) := by
  exact HaplotypeCuts.contract_fits graph fits hv

theorem contract_total {J : Type*} [Fintype J] {V : Vertices J} {E : Edges J} {W : Tables J}
    (graph : Narrow V E) (fits : Fits V E W) (v : Haplotype J)
    (X : Vertices J) : total (contract E W v) X =
      min (total W (X.erase v)) (total W (insert v X)) := by
  exact HaplotypeCuts.contract_total graph fits v X

theorem minimize_correct {J : Type*} [Fintype J] {V : Vertices J} {E : Edges J} {W : Tables J}
    (pick : Pick (Haplotype J)) (graph : Narrow V E) (fits : Fits V E W) :
    minimize pick V E W ⊆ V ∧
      ∀ Y, total W (minimize pick V E W) ≤ total W Y := by
  exact HaplotypeCuts.minimize_correct pick graph fits

theorem finish_exact {J : Type*} [Fintype J] [LinearOrder J] {S : Finset (Genotype J)}
    (pick : Pick (Haplotype J)) (sp : Sparse S 2) (red : Reduced S)
    (d : Genotype J → Bool) : Exact S d (finish pick S d) := by
  exact HaplotypeCuts.finish_exact pick sp red d

theorem expand_valid {J : Type*} [Fintype J] [LinearOrder J] {S : Finset (Genotype J)} {d : Genotype J → Bool} {g : Genotype J} {i : J} {c : Bool}
    (pick : Pick (Haplotype J)) (pend : Pendant S g i c)
    {A : Plan J} (ok : Valid (strip S g i c) (relax S d g) A) :
    Valid S d (expand pick d g i c A) ∧
      (expand pick d g i c A).paid.card ≤ A.paid.card + (d g).toNat := by
  exact HaplotypeCuts.expand_valid pick pend ok

theorem solve_exact {J : Type*} [Fintype J] [LinearOrder J]
    (pick : Pick (Haplotype J)) (step : Pick (Peel J))
    (S : Finset (Genotype J)) (d : Genotype J → Bool) (sp : Sparse S 2)
    (n : ℕ) (fuel : (activeSites S).card ≤ n) :
    Exact S d (solve pick step n S d) := by
  exact HaplotypeCuts.solve_exact pick step S d sp n fuel

theorem mpph_optimal {J : Type*} [Fintype J] [LinearOrder J]
    (pick : Pick (Haplotype J)) (step : Pick (Peel J))
    (S : Finset (Genotype J)) (sp : Sparse S 2) :
    Optimal S (mpph pick step S) := by
  exact HaplotypeCuts.mpph_optimal pick step S sp

end HaplotypeCutsChallenge
