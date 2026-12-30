module

public import MdcKernel.Trees

@[expose] public section

namespace MdcKernel
variable {α ι : Type*} [DecidableEq α] [Fintype ι]

 theorem mem_common (g : ι → Tree α) (i₀ : ι) (a : Finset α) :
    a ∈ common g i₀ ↔ ∀ i, a ∈ clades (g i) := by
  classical
  simp only [common, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨h i₀, h⟩⟩

 theorem consensus_cover (g : ι → Tree α) (i₀ : ι) (s : Tree α) :
    clades s ⊆ common g i₀ ∪ Finset.univ.biUnion
      (fun i => clades s \ clades (g i)) := by
  classical
  intro a ha
  by_cases hc : a ∈ common g i₀
  · exact Finset.mem_union_left _ hc
  · have hex : ∃ i, a ∉ clades (g i) := by
      by_contra h
      push Not at h
      exact hc ((mem_common g i₀ a).mpr h)
    obtain ⟨i, hi⟩ := hex
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ i, Finset.mem_sdiff.mpr ⟨ha, hi⟩⟩)

 theorem consensus_card_bound (g : ι → Tree α) (i₀ : ι) (s : Tree α) :
    (clades s).card ≤ (common g i₀).card +
      ∑ i, (clades s \ clades (g i)).card := by
  classical
  calc
    (clades s).card ≤ (common g i₀ ∪ Finset.univ.biUnion
        (fun i => clades s \ clades (g i))).card :=
      Finset.card_le_card (consensus_cover g i₀ s)
    _ ≤ (common g i₀).card +
        (Finset.univ.biUnion (fun i => clades s \ clades (g i))).card :=
      Finset.card_union_le _ _
    _ ≤ (common g i₀).card + ∑ i, (clades s \ clades (g i)).card :=
      Nat.add_le_add_left Finset.card_biUnion_le _

 theorem deficit_le_total (g : ι → Tree α) (i₀ : ι) (s : Tree α)
    (hg : ∀ i, Valid (g i)) (hs : Valid s)
    (hleaves : ∀ i, leaves (g i) = leaves s) :
    deficit g i₀ ≤ total g s := by
  have hc : (clades s).card = (clades (g i₀)).card := by
    have a := clades_card s hs
    have b := clades_card (g i₀) (hg i₀)
    rw [hleaves i₀] at b
    omega
  have hb := consensus_card_bound g i₀ s
  have hm : (∑ i, (clades s \ clades (g i)).card) ≤ total g s := by
    apply Finset.sum_le_sum
    intro i _
    exact missing_clades_le_dc (g i) s (hleaves i).symm
  unfold deficit
  omega

 theorem total_congr_clades (g : ι → Tree α) {s t : Tree α}
    (h : clades s = clades t) : total g s = total g t := by
  unfold total dc
  simp only [h]

 theorem many_genes_input (g : ι → Tree α) (s : Tree α) (k : ℕ)
    (hg : ∀ i, Valid (g i)) (hs : Valid s)
    (hleaves : ∀ i, leaves (g i) = leaves s)
    (hm : k < Fintype.card ι) (hbudget : total g s ≤ k) :
    ∃ i, clades s = clades (g i) ∧ total g (g i) = total g s := by
  classical
  have hex : ∃ i, dc (g i) s = 0 := by
    by_contra h
    push Not at h
    have hb : Fintype.card ι ≤ total g s := by
      calc
        Fintype.card ι = ∑ _i : ι, 1 := by simp
        _ ≤ total g s := by
          apply Finset.sum_le_sum
          intro i _
          have hi := h i
          omega
    omega
  obtain ⟨i, hi⟩ := hex
  have hc : clades s = clades (g i) :=
    (dc_zero_iff_clades (g i) s (hg i) hs (hleaves i).symm).mp hi
  exact ⟨i, hc, (total_congr_clades g hc).symm⟩

 theorem input_scan_iff (g : ι → Tree α) (u : Finset α) (k : ℕ)
    (hg : ∀ i, Valid (g i)) (hleaves : ∀ i, leaves (g i) = u)
    (hm : k < Fintype.card ι) :
    (∃ s, Valid s ∧ leaves s = u ∧ total g s ≤ k) ↔
      ∃ i, total g (g i) ≤ k := by
  constructor
  · rintro ⟨s, hs, hlu, hb⟩
    obtain ⟨i, _, hi⟩ := many_genes_input g s k hg hs
      (fun i => (hleaves i).trans hlu.symm) hm hb
    exact ⟨i, hi ▸ hb⟩
  · rintro ⟨i, hi⟩
    exact ⟨g i, hg i, hleaves i, hi⟩

 theorem factor_count_le_deficit {J : Type*} [Fintype J]
    (d : J → ℕ) (hd : ∀ j, 3 ≤ d j) :
    Fintype.card J ≤ ∑ j, (d j - 2) := by
  calc
    Fintype.card J = ∑ _j : J, 1 := by simp
    _ ≤ ∑ j, (d j - 2) := by
      apply Finset.sum_le_sum
      intro j _
      have h := hd j
      omega

 theorem reduced_taxa_le_three_deficit {J : Type*} [Fintype J]
    (d : J → ℕ) (hd : ∀ j, 3 ≤ d j) :
    (∑ j, d j) ≤ 3 * ∑ j, (d j - 2) := by
  calc
    (∑ j, d j) ≤ ∑ j, 3 * (d j - 2) := by
      apply Finset.sum_le_sum
      intro j _
      have h := hd j
      omega
    _ = 3 * ∑ j, (d j - 2) := by rw [Finset.mul_sum]

 theorem maximum_factor_size {J : Type*} [Fintype J]
    (d : J → ℕ) (hd : ∀ j, 3 ≤ d j) (j : J) :
    d j ≤ (∑ a, (d a - 2)) + 2 := by
  have hsum : d j - 2 ≤ ∑ a, (d a - 2) :=
    Finset.single_le_sum (f := fun i => d i - 2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have h := hd j
  omega

 theorem kernel_size_bounds {J : Type*} [Fintype J]
    (d : J → ℕ) (hd : ∀ j, 3 ≤ d j) (m k : ℕ)
    (hq : (∑ j, (d j - 2)) ≤ k) (hm : m ≤ k) :
    (∑ j, d j) ≤ 3 * k ∧ m * (∑ j, d j) ≤ 3 * k * k := by
  have hn := (reduced_taxa_le_three_deficit d hd).trans
    (Nat.mul_le_mul_left 3 hq)
  constructor
  · exact hn
  · calc
      m * (∑ j, d j) ≤ k * (3 * k) := Nat.mul_le_mul hm hn
      _ = 3 * k * k := by ring

end MdcKernel
