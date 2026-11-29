module

public import HaplotypeCuts.Defs
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.Tactic.Convert
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.FinCases
public import Lean.Elab.Tactic.Omega
public import Mathlib.Tactic.Ring

@[expose] public section

namespace HaplotypeCuts

open scoped BigOperators
open Submodule

variable {E V : Type*} [Fintype E] [Fintype V]

/-- Submodularity of an edge cut, written in the Boolean ring of vertex functions. -/
theorem cutSize_submodular (a b : E → V) (f g : Cut V) :
    cutSize a b (f * g) + cutSize a b (f + g + f * g) ≤
      cutSize a b f + cutSize a b g := by
  classical
  simp only [cutSize, Finset.card_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e he
  change (if f (a e) * g (a e) ≠ f (b e) * g (b e) then 1 else 0) +
      (if f (a e) + g (a e) + f (a e) * g (a e) ≠
        f (b e) + g (b e) + f (b e) * g (b e) then 1 else 0) ≤
      (if f (a e) ≠ f (b e) then 1 else 0) +
      (if g (a e) ≠ g (b e) then 1 else 0)
  generalize f (a e) = x, f (b e) = y, g (a e) = z, g (b e) = w
  fin_cases x <;> fin_cases y <;> fin_cases z <;> fin_cases w <;> decide

def smallCuts (a b : E → V) (ℓ : ℕ) : Set (Cut V) :=
  {c | cutSize a b c ≤ ℓ}

def smallCutSpan (a b : E → V) (ℓ : ℕ) : Submodule Bit (Cut V) :=
  Submodule.span Bit (smallCuts a b ℓ)

theorem one_mem_smallCutSpan (a b : E → V) (ℓ : ℕ) :
    (1 : Cut V) ∈ smallCutSpan a b ℓ := by
  apply Submodule.subset_span
  simp [smallCuts, cutSize]

theorem small_product_mem (a b : E → V) (ℓ : ℕ) (f g : Cut V)
    (hf : f ∈ smallCuts a b ℓ) (hg : g ∈ smallCuts a b ℓ) :
    f * g ∈ smallCutSpan a b ℓ := by
  have hsub := cutSize_submodular a b f g
  have hf' : cutSize a b f ≤ ℓ := hf
  have hg' : cutSize a b g ≤ ℓ := hg
  by_cases hfg : cutSize a b (f * g) ≤ ℓ
  · exact Submodule.subset_span hfg
  have hor : cutSize a b (f + g + f * g) ≤ ℓ := by omega
  have hmem : (f + g + f * g) - f - g ∈ smallCutSpan a b ℓ :=
    Submodule.sub_mem _
      (Submodule.sub_mem _ (Submodule.subset_span hor) (Submodule.subset_span hf))
      (Submodule.subset_span hg)
  convert hmem using 1 <;> ring

theorem smallCutSpan_mul_mem (a b : E → V) (ℓ : ℕ) {f g : Cut V}
    (hf : f ∈ smallCutSpan a b ℓ) (hg : g ∈ smallCutSpan a b ℓ) :
    f * g ∈ smallCutSpan a b ℓ := by
  induction hf, hg using Submodule.span_induction₂ with
  | mem_mem u v hu hv => exact small_product_mem a b ℓ u v hu hv
  | zero_left v hv => simpa using (smallCutSpan a b ℓ).zero_mem
  | zero_right u hu => simpa using (smallCutSpan a b ℓ).zero_mem
  | add_left u v w hu hv hw huw hvw =>
      simpa [add_mul] using (smallCutSpan a b ℓ).add_mem huw hvw
  | add_right u v w hu hv hw huv huw =>
      simpa [mul_add] using (smallCutSpan a b ℓ).add_mem huv huw
  | smul_left t u v hu hv huv =>
      simpa [smul_mul_assoc] using (smallCutSpan a b ℓ).smul_mem t huv
  | smul_right t u v hu hv huv =>
      simpa [mul_smul_comm] using (smallCutSpan a b ℓ).smul_mem t huv

theorem smallCutSpan_prod_mem (a b : E → V) (ℓ : ℕ) {I : Type*}
    (s : Finset I) (f : I → Cut V) (hf : ∀ i ∈ s, f i ∈ smallCutSpan a b ℓ) :
    (∏ i ∈ s, f i) ∈ smallCutSpan a b ℓ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem_smallCutSpan a b ℓ
  | @insert i s hi ih =>
      rw [Finset.prod_insert hi]
      exact smallCutSpan_mul_mem a b ℓ (hf i (by simp))
        (ih fun j hj => hf j (by simp [hj]))

/-- A separating family of low-capacity cuts generates every vertex function.
The proof uses submodularity and finite Boolean algebra, without a cut-tree existence axiom. -/
theorem smallCutSpan_eq_top (a b : E → V) (ℓ : ℕ)
    (hsep : ∀ u v : V, u ≠ v → ∃ c : Cut V,
      cutSize a b c ≤ ℓ ∧ c u ≠ c v) :
    smallCutSpan a b ℓ = ⊤ := by
  classical
  have hnorm : ∀ u v : V, u ≠ v → ∃ c : Cut V,
      c ∈ smallCutSpan a b ℓ ∧ c u = 1 ∧ c v = 0 := by
    intro u v huv
    obtain ⟨c, hc, hcv⟩ := hsep u v huv
    have hc' : c ∈ smallCutSpan a b ℓ := Submodule.subset_span hc
    have hbits (x : Bit) : x = 0 ∨ x = 1 := by
      fin_cases x
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hbits (c u) with hu | hu
    · have hv : c v = 1 := (hbits (c v)).resolve_left (by intro hv; exact hcv (by rw [hu, hv]))
      refine ⟨1 - c, (smallCutSpan a b ℓ).sub_mem (one_mem_smallCutSpan a b ℓ) hc', ?_, ?_⟩
      · simp [hu]
      · simp [hv]
    · have hv : c v = 0 := (hbits (c v)).resolve_right (by intro hv; exact hcv (by rw [hu, hv]))
      exact ⟨c, hc', hu, hv⟩
  have hsingle (u : V) : Pi.single u (1 : Bit) ∈ smallCutSpan a b ℓ := by
    have hex : ∀ v : V, ∃ c : Cut V,
        c ∈ smallCutSpan a b ℓ ∧ c u = 1 ∧ (v ≠ u → c v = 0) := by
      intro v
      by_cases hv : v = u
      · exact ⟨1, one_mem_smallCutSpan a b ℓ, rfl, fun h => (h hv).elim⟩
      · obtain ⟨c, hc, hu, hz⟩ := hnorm u v (Ne.symm hv)
        exact ⟨c, hc, hu, fun _ => hz⟩
    choose c hc hu hz using hex
    have hp := smallCutSpan_prod_mem a b ℓ Finset.univ c (fun i _ => hc i)
    convert hp using 1
    ext v
    by_cases hv : v = u
    · subst v
      simp [hu]
    · have hzero : ∏ i : V, c i v = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ v) (hz v hv)
      simpa [Pi.single_apply, hv, Function.update_of_ne, Ne.symm hv] using hzero.symm
  apply top_unique
  intro f hf
  have heq : f = ∑ v : V, f v • Pi.single v (1 : Bit) := by
    ext u
    simp [Pi.single_apply, eq_comm]
  rw [heq]
  exact Submodule.sum_mem _ fun v _ => (smallCutSpan a b ℓ).smul_mem (f v) (hsingle v)

/-- Every pairwise-separating low-capacity cut system admits a certificate with at most
`|V|-1` cuts. This is the existence step needed for the unrestricted haplotyping bound. -/
theorem cutCertificate_exists [Nonempty V] (a b : E → V) (ℓ : ℕ)
    (hsep : ∀ u v : V, u ≠ v → ∃ c : Cut V,
      cutSize a b c ≤ ℓ ∧ c u ≠ c v) :
    Nonempty (CutCertificate a b ℓ) := by
  classical
  let S := smallCuts a b ℓ
  have h1 : (1 : Cut V) ∈ S := by simp [S, smallCuts, cutSize]
  have hlin : LinearIndepOn Bit id ({1} : Set (Cut V)) :=
    (linearIndepOn_singleton_iff Bit).mpr one_ne_zero
  obtain ⟨B, hBS, h1B, hSB, hBlin⟩ :=
    exists_linearIndepOn_id_extension hlin (Set.singleton_subset_iff.mpr h1)
  let F : Finset (Cut V) := B.toFinite.toFinset
  have hF : (F : Set (Cut V)) = B := by simp [F]
  have h1F : (1 : Cut V) ∈ F := by
    rw [← Finset.mem_coe, hF]
    exact h1B (Set.mem_singleton 1)
  have hFspan : Submodule.span Bit (F : Set (Cut V)) = ⊤ := by
    rw [hF]
    apply top_unique
    have hs : Submodule.span Bit S = ⊤ := smallCutSpan_eq_top a b ℓ hsep
    rw [← hs]
    exact Submodule.span_le.mpr hSB
  have hcard : F.card ≤ Fintype.card V := by
    have hli : LinearIndependent Bit (fun x : F => (x : Cut V)) := by
      have hh : LinearIndepOn Bit id (F : Set (Cut V)) := by simpa [hF] using hBlin
      exact hh.linearIndependent_restrict
    simpa only [Module.finrank_fintype_fun_eq_card] using hli.finset_card_le_finrank
  refine ⟨⟨F.erase 1, ?_, ?_, ?_⟩⟩
  · unfold SpanningCuts
    have hs : ((F.erase 1 : Finset (Cut V)) : Set (Cut V)) ∪ {1} = F := by
      ext c
      simp only [Finset.mem_coe, Finset.mem_erase, Set.mem_union, Set.mem_singleton_iff]
      constructor
      · rintro (⟨hc, hcf⟩ | rfl)
        · exact hcf
        · exact h1F
      · intro hc
        by_cases h : c = 1
        · exact Or.inr h
        · exact Or.inl ⟨h, hc⟩
    rw [hs]
    exact hFspan
  · have he := Finset.card_erase_add_one h1F
    omega
  · intro c hc
    have hcF := (Finset.mem_erase.mp hc).2
    have hcB : c ∈ B := by simpa [← hF] using hcF
    exact hBS hcB

end HaplotypeCuts
