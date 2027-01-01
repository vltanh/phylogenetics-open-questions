module

public import CasterGTR.MultiplierTree
public import CasterGTR.MixedQuartet

/-! # Almost sure selection of the wrong quartet under a shared multiplier -/

@[expose] public noncomputable section

open MeasureTheory Phylogenetics Wastral Caster Finset Filter Topology
open CasterGTR.Calibration CasterGTR.Calibration.Mixed

namespace CasterGTR.Multiplier

variable {α : Type*} [Fintype α] [DecidableEq α] {π : α → ℝ} {Q : Matrix α α ℝ}
  {L H u g₀ g₁ : ℝ}

def rival : SpeciesTree (Fin 4) where
  clusters := {univ, {0,2}, {1,3}, {0}, {1}, {2}, {3}}
  univ_mem := by decide
  singleton_mem := by decide
  nonempty_of_mem := by decide
  laminar := by decide
  length := fun _ => 1
  length_pos _ _ _ := one_pos

theorem rival_binary : rival.IsBinary := by
  unfold SpeciesTree.IsBinary rival
  decide +kernel

theorem rival_ne : unroot rival.clusters ≠ unroot clusters := by
  unfold rival clusters
  decide +kernel

theorem rival_quartet {q : QuartetTree (Fin 4)} (hq : Displays (unroot rival.clusters) q) :
    q = quartetACBD := by
  have ht : IsBinaryTree (unroot rival.clusters) :=
    ⟨rival.clusters, by unfold rival IsHierarchy; decide +kernel, rfl, by unfold rival; decide +kernel⟩
  exact ht.isUnrootedTree.displays_unique hq (by unfold Displays rival; decide +kernel)
    (by rw [quartetACBD_taxa]; exact eq_univ_of_card _ (by simp [q.card_taxa]))

theorem rival_alternatives : quartetACBD.alternatives = {quartetABCD, quartetADBC} := by
  symm
  refine eq_of_subset_of_card_le ?_ ?_
  · intro q hq
    simp only [mem_insert, mem_singleton] at hq
    rw [QuartetTree.mem_alternatives, quartetACBD_taxa]
    rcases hq with rfl | rfl
    · exact ⟨quartetABCD_taxa, quartetACBD_ne_quartetABCD.symm⟩
    exact ⟨quartetADBC_taxa, quartetACBD_ne_quartetADBC.symm⟩
  rw [QuartetTree.card_alternatives, card_insert_of_notMem, card_singleton]
  decide

/-- The reversal is simultaneous for all choices of reference. -/
theorem limiting_reversal (hπ : ∀ i, 0 < π i) (hQ : IsRateMatrix Q) (hrev : IsReversible π Q)
    (hne : Q ≠ 0) (hLH : 0 < L ∧ L < H) (hu : 0 < u) (hg₀ : 0 < g₀) (hg : g₀ < g₁) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ (hδ : 0 < δ) (r : Fin 4),
      let M := averageMatrix (tree hδ) mix (field L H u g₀ g₁) Q
      let V := score (value M r)
      V quartetADBC < V quartetABCD ∧ V quartetABCD < V quartetACBD := by
  obtain ⟨b,f,hm⟩ := eigenbasis hπ hrev
  have hp := decay_nonneg hQ hm
  have hρ := rate_law hLH hu hg₀ hg
  filter_upwards [wrong_winner hp (exists_rate_pos hQ hne hm) hLH hu hg₀ hg] with δ hδ
  intro hd r
  let D := fun a => denominator (tree hd) mix (field L H u g₀ g₁) (f a) r
  have hw := hδ D (fun i => denominator_pos _ hρ (hp i) _)
  have e (i : α) {x y : Fin 4} (hxy : x ≠ y) :
      factorAt (tree hd) mix (field L H u g₀ g₁) (f i) x y =
        pooled (f i) u g₀ g₁ (term L H x) (term L H y) (extra δ x y) :=
    pair_factor hd (hp i) hLH hu hg₀ hg hxy
  dsimp only
  rw [quartet_ratio _ hρ hQ hm r quartetADBC_val (by decide),
    quartet_ratio _ hρ hQ hm r quartetABCD_val (by decide),
    quartet_ratio _ hρ hQ hm r quartetACBD_val (by decide)]
  simp only [e _ (show (0 : Fin 4) ≠ 3 by decide), e _ (show (1 : Fin 4) ≠ 2 by decide),
    e _ (show (0 : Fin 4) ≠ 1 by decide), e _ (show (2 : Fin 4) ≠ 3 by decide),
    e _ (show (0 : Fin 4) ≠ 2 by decide), e _ (show (1 : Fin 4) ≠ 3 by decide)]
  have he (i) : pooled (f i) u g₀ g₁ H L δ = pooled (f i) u g₀ g₁ L H δ := pooled_symm _ _ _ _ _ _ _
  norm_num [term, extra, he, ← sq]
  exact hw

variable [MeasurableSpace α] [MeasurableSingletonClass α]

/-- One equiprobable global multiplier per locus suffices for the
fitted tables to select ac|bd almost surely on data from ab|cd. Paper `ext:reverse`. -/
theorem wrong_tree (hπ : ∀ i, 0 < π i) (hn : ∑ i, π i = 1)
    (hQ : IsRateMatrix Q) (hrev : IsReversible π Q) (hne : Q ≠ 0)
    (hLH : 0 < L ∧ L < H) (hu : 0 < u) (hg₀ : 0 < g₀) (hg : g₀ < g₁) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ hδ : 0 < δ,
      (tree hδ).IsBinary ∧ unroot rival.clusters ≠ unroot (tree hδ).clusters ∧
      ∀ᵐ z ∂Measure.infinitePi (fun _ : ℕ =>
        Repeated.geneLaw (tree hδ) mix (field L H u g₀ g₁) π Q),
      ∀ᶠ n in atTop, ∀ r : Fin 4,
        IsUniqueMax (fun T => ∑ i ∈ range n,
          quartetSupport (score (site (fun k => (z k).2) n r (z i).2)) T)
          (unroot rival.clusters) := by
  have hρ := rate_law hLH hu hg₀ hg
  filter_upwards [limiting_reversal hπ hQ hrev hne hLH hu hg₀ hg] with δ hδ
  intro hd
  refine ⟨binary hd, rival_ne, ?_⟩
  simp only [eventually_all]
  intro r
  refine array_unique_of_convergence rival_binary
    (P := Measure.infinitePi (fun _ : ℕ => Repeated.geneLaw (tree hd) mix (field L H u g₀ g₁) π Q))
    (c := score (value (averageMatrix (tree hd) mix (field L H u g₀ g₁) Q) r))
    (w := fun n i z =>
    score (site (fun k => (z k).2) n r (z i).2)) ?_
      (fitted_limit (tree hd) hρ hπ hn hQ hrev r)
  intro q s hq hs
  rw [rival_quartet hq] at hs ⊢
  rw [rival_alternatives, mem_insert, mem_singleton] at hs
  rcases hs with rfl | rfl
  · exact (hδ hd r).2
  exact (hδ hd r).1.trans (hδ hd r).2

end CasterGTR.Multiplier
