import Mathlib

namespace HaplotypeRounding

open scoped BigOperators

abbrev Genotype (m : ℕ) := Fin m → Fin 3
abbrev Haplotype (m : ℕ) := Fin m → Bool
abbrev Pair (m : ℕ) := Haplotype m × Haplotype m

variable {m : ℕ}

def het (g : Genotype m) : Finset (Fin m) :=
  Finset.univ.filter fun i => g i = 2

def nontrivial (G : Finset (Genotype m)) : Finset (Genotype m) :=
  G.filter fun g => (het g).Nonempty

def bit (b : Bool) : Fin 3 :=
  if b then 1 else 0

def explains (g : Genotype m) (u v : Haplotype m) : Prop :=
  ∀ i, if g i = 2 then u i ≠ v i else bit (u i) = g i ∧ bit (v i) = g i

noncomputable def forced (G : Finset (Genotype m)) : Finset (Haplotype m) := by
  classical
  exact Finset.univ.filter fun h => ∃ g ∈ G, explains g h h

def feasible (G : Finset (Genotype m)) (H : Finset (Haplotype m)) : Prop :=
  ∀ g ∈ G, ∃ u ∈ H, ∃ v ∈ H, explains g u v

def isOptimum (G : Finset (Genotype m)) (H : Finset (Haplotype m)) : Prop :=
  feasible G H ∧ ∀ W, feasible G W → H.card ≤ W.card

def rowBound (G : Finset (Genotype m)) (k : ℕ) : Prop :=
  ∀ g ∈ G, (het g).card ≤ k

def colBound (G : Finset (Genotype m)) (ell : ℕ) : Prop :=
  ∀ i : Fin m, (G.filter fun g => g i = 2).card ≤ ell

def oriented (g : Genotype m) (u : Haplotype m) : Prop :=
  ∃ i, g i = 2 ∧ (∀ j < i, g j ≠ 2) ∧ u i = false

noncomputable def pairs (g : Genotype m) : Finset (Pair m) := by
  classical
  exact Finset.univ.filter fun e => explains g e.1 e.2 ∧ oriented g e.1

def disjointEnds (e f : Pair m) : Prop :=
  e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2

def rowCertificate (g : Genotype m) (x : Haplotype m → ℝ) (y : Pair m → ℝ) : Prop :=
  (∑ e ∈ pairs g, y e) = 1 ∧
  ∀ e ∈ pairs g, 0 ≤ y e ∧ y e ≤ x e.1 ∧ y e ≤ x e.2

def lpCertificate (G : Finset (Genotype m)) (x : Haplotype m → ℝ)
    (y : Genotype m → Pair m → ℝ) : Prop :=
  (∀ h, 0 ≤ x h ∧ x h ≤ 1) ∧
  (∀ h ∈ forced G, x h = 1) ∧
  ∀ g ∈ nontrivial G, rowCertificate g x (y g)

noncomputable def scale (a : ℝ) (x : Haplotype m → ℝ) (h : Haplotype m) : ℝ :=
  min 1 (a * x h)

noncomputable def noPair (g : Genotype m) (p : Haplotype m → ℝ) : ℝ :=
  ∏ e ∈ pairs g, (1 - p e.1 * p e.2)

noncomputable def noEndpoint (g : Genotype m) (p : Haplotype m → ℝ) : ℝ :=
  ∏ e ∈ pairs g, ((1 - p e.1) * (1 - p e.2))

noncomputable def mass (x : Haplotype m → ℝ) : ℝ :=
  ∑ h : Haplotype m, x h

noncomputable def expectedPot (G : Finset (Genotype m)) (p : Haplotype m → ℝ) : ℝ :=
  mass p + ∑ g ∈ nontrivial G, (noPair g p + noEndpoint g p)

noncomputable def phi (M : ℕ) (a : ℝ) : ℝ :=
  if a < M then (1 - (a / (M : ℝ)) ^ 2) ^ M + (1 - a / (M : ℝ)) ^ (2 * M) else 0

noncomputable def density (ell : ℕ) : ℝ :=
  (ell : ℝ) * (ell + 3 : ℝ) / (2 * (ell + 1 : ℝ))

def compatible (C : Finset (Genotype m)) : Prop :=
  ∀ g ∈ C, ∀ h ∈ C, ∀ i, ¬ (g i = 0 ∧ h i = 1)

def side (G : Finset (Genotype m)) (i : Fin m) (b : Bool) : Finset (Genotype m) :=
  G.filter fun g => g i ≠ bit (!b)

def measure (ell : ℕ) (G : Finset (Genotype m)) : ℕ :=
  max 1 (G.card - ell)

abbrev Groups (m : ℕ) := Finset (Finset (Genotype m))

def residual (G : Finset (Genotype m)) (P : Groups m) (size : ℕ) : Finset (Genotype m) :=
  nontrivial G \ ((P.filter fun C => size ≤ C.card).biUnion id)

def descending (G : Finset (Genotype m)) (P : Groups m) (T : ℕ) : Prop :=
  (∀ C ∈ P, C.Nonempty ∧ C.card ≤ T ∧ compatible C) ∧
  P.biUnion id = nontrivial G ∧
  (∀ C ∈ P, ∀ D ∈ P, C ≠ D → Disjoint C D) ∧
  ∀ s, 1 ≤ s → s ≤ T →
    ∀ C ⊆ residual G P s, compatible C → C.card < s

noncomputable def harmonic (T : ℕ) : ℝ :=
  ∑ i ∈ Finset.range T, 1 / ((i : ℝ) + 1)

noncomputable def groupRatio (ell T : ℕ) : ℝ :=
  (1 + 1 / (T : ℝ)) * density ell + (harmonic T - 1) / 2

end HaplotypeRounding

namespace HaplotypeRoundingChallenge
open HaplotypeRounding
open scoped BigOperators

variable {m : ℕ}

theorem complement_matching (g : Genotype m) (h : (het g).Nonempty) :
    (pairs g).card = 2 ^ ((het g).card - 1) ∧
    (∀ e ∈ pairs g, e.1 ≠ e.2) ∧
    ∀ e ∈ pairs g, ∀ f ∈ pairs g, e ≠ f → disjointEnds e f := by
  sorry

theorem row_failure_bound (g : Genotype m) (x : Haplotype m → ℝ)
    (y : Pair m → ℝ) (h : (het g).Nonempty) (M : ℕ) (hM : (pairs g).card ≤ M)
    (hX : ∀ u, 0 ≤ x u ∧ x u ≤ 1) (hRow : rowCertificate g x y)
    (a : ℝ) (ha : 1 ≤ a) :
    (a ≤ M →
      noPair g (scale a x) ≤ (1 - (a / (M : ℝ))^2)^M ∧
      noEndpoint g (scale a x) ≤ (1 - a / (M : ℝ))^(2*M)) ∧
    (M ≤ a → noPair g (scale a x) = 0 ∧ noEndpoint g (scale a x) = 0) := by
  sorry

theorem conditional_repair (G : Finset (Genotype m)) (x : Haplotype m → ℝ)
    (y : Genotype m → Pair m → ℝ) (hx : lpCertificate G x y)
    (a : ℝ) (ha : 1 ≤ a) :
    ∃ H, feasible G H ∧ (H.card : ℝ) ≤ expectedPot G (scale a x) := by
  sorry

theorem combined_bound (G : Finset (Genotype m)) (k ell : ℕ)
    (hRow : rowBound G k) (hCol : colBound G ell) (hell : 1 ≤ ell)
    (x : Haplotype m → ℝ) (y : Genotype m → Pair m → ℝ)
    (hx : lpCertificate G x y)
    (hmin : ∀ x' y', lpCertificate G x' y' → mass x ≤ mass x')
    (Hstar : Finset (Haplotype m)) (hopt : isOptimum G Hstar)
    (a : ℝ) (ha : 1 ≤ a) :
    let t : ℝ := (forced G).card
    let n : ℝ := (nontrivial G).card
    let M := 2^(k-1)
    ∃ H, feasible G H ∧
      (H.card : ℝ) ≤ t + a * (mass x - t) + n * phi M a ∧
      (H.card : ℝ) ≤ (a + density ell * phi M a) * Hstar.card := by
  sorry

theorem hard_case_bound (G : Finset (Genotype m)) (hRow : rowBound G 4)
    (hCol : colBound G 3) (Hstar : Finset (Haplotype m)) (hOpt : isOptimum G Hstar) :
    ∃ H, feasible G H ∧
      (H.card : ℝ) ≤ (28906587241 : ℝ) / 8589934592 * Hstar.card := by
  sorry

theorem split_largest_group (G : Finset (Genotype m)) (ell : ℕ)
    (hCol : colBound G ell) (hn : ell + 1 < G.card) (i : Fin m)
    (has0 : ∃ g ∈ G, g i = 0) (has1 : ∃ g ∈ G, g i = 1) :
    (∀ C ⊆ G, compatible C → C ⊆ side G i false ∨ C ⊆ side G i true) ∧
    (side G i false).card < G.card ∧ (side G i true).card < G.card ∧
    measure ell (side G i false) + measure ell (side G i true) ≤ measure ell G := by
  sorry

theorem grouping_bound (G : Finset (Genotype m)) (ell T : ℕ)
    (hell : 1 ≤ ell) (hCol : colBound G ell) (hT : 1 ≤ T)
    (Hstar : Finset (Haplotype m)) (hOpt : isOptimum G Hstar) :
    (∃ P, descending G P T) ∧
    ∀ P, descending G P T → ∃ H, feasible G H ∧
      (H.card : ℝ) ≤ (forced G).card + (nontrivial G).card + P.card ∧
      (H.card : ℝ) ≤ groupRatio ell T * Hstar.card + (forced G).card := by
  sorry

end HaplotypeRoundingChallenge
