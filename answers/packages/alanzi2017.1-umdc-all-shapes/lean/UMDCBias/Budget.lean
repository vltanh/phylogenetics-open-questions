import UMDCBias.Grafting

namespace UMDCBias
namespace Tree
variable {α : Type*} [DecidableEq α]

lemma lineages_le_inter_card (g : Tree α) (valid : g.Valid) (C : Finset α) :
    lineages C g ≤ (g.taxa ∩ C).card := by
  induction g with
  | leaf a => by_cases ha : a ∈ C <;> simp [lineages, taxa, ha]
  | node l r il ir =>
      by_cases h : l.taxa ∪ r.taxa ⊆ C
      · have hp : 0 < ((l.taxa ∪ r.taxa) ∩ C).card := by
          apply Finset.card_pos.mpr
          obtain ⟨a, ha⟩ := (node l r).taxa_nonempty
          exact ⟨a, Finset.mem_inter.mpr ⟨ha, h ha⟩⟩
        simpa only [lineages, taxa, if_pos h] using (Nat.succ_le_of_lt hp)
      · have hd : Disjoint (l.taxa ∩ C) (r.taxa ∩ C) :=
          valid.2.2.mono Finset.inter_subset_left Finset.inter_subset_left
        have heq : (l.taxa ∪ r.taxa) ∩ C = (l.taxa ∩ C) ∪ (r.taxa ∩ C) := by
          ext a; simp only [Finset.mem_inter, Finset.mem_union]; tauto
        simp only [lineages, taxa, if_neg h, heq, Finset.card_union_of_disjoint hd]
        exact Nat.add_le_add (il valid.1) (ir valid.2.1)

lemma lineages_le_card (g : Tree α) (valid : g.Valid) (C : Finset α) :
    lineages C g ≤ C.card :=
  (lineages_le_inter_card g valid C).trans (Finset.card_le_card Finset.inter_subset_right)

lemma extra_le_bound {g : Tree α} (vg : g.Valid) {C : Finset α} {n : ℕ}
    (hn : 2 ≤ n) (hc : C.card < n) : lineages C g - 1 ≤ n - 2 := by
  have h := lineages_le_card g vg C
  omega

/-- Only the changed core clades remain after subtracting rooted scores. -/
theorem caterpillar_rooted_difference (g a b c d e : Tree α) :
    (dc g (coreC a b c d e):ℤ) - dc g (coreP a b c d e) =
      ((lineages ((a.taxa ∪ b.taxa) ∪ c.taxa) g - 1:ℕ):ℤ) +
      (lineages (((a.taxa ∪ b.taxa) ∪ c.taxa) ∪ d.taxa) g - 1:ℕ) -
      (lineages (d.taxa ∪ e.taxa) g - 1:ℕ) -
      (lineages ((a.taxa ∪ b.taxa) ∪ (d.taxa ∪ e.taxa)) g - 1:ℕ) := by
  have hu : ((a.taxa ∪ b.taxa) ∪ (d.taxa ∪ e.taxa)) ∪ c.taxa =
      (((a.taxa ∪ b.taxa) ∪ c.taxa) ∪ d.taxa) ∪ e.taxa := by ac_rfl
  simp only [coreC, coreP, dc, taxa, hu, Nat.cast_add]
  ring

theorem balanced_rooted_difference (g a b c d e : Tree α) :
    (dc g (coreB a b c d e):ℤ) - dc g (coreP a b c d e) =
      ((lineages ((a.taxa ∪ b.taxa) ∪ c.taxa) g - 1:ℕ):ℤ) -
      (lineages ((a.taxa ∪ b.taxa) ∪ (d.taxa ∪ e.taxa)) g - 1:ℕ) := by
  have hu : ((a.taxa ∪ b.taxa) ∪ (d.taxa ∪ e.taxa)) ∪ c.taxa =
      ((a.taxa ∪ b.taxa) ∪ c.taxa) ∪ (d.taxa ∪ e.taxa) := by ac_rfl
  simp only [coreB, coreP, dc, taxa, hu, Nat.cast_add]
  ring

/-- An explicit linear perturbation budget: two changed clades per side. -/
theorem caterpillar_rooted_bound (g a b c d e : Tree α) (vg : g.Valid)
    {n : ℕ} (hn : 2 ≤ n)
    (h₁ : ((a.taxa ∪ b.taxa) ∪ c.taxa).card < n)
    (h₂ : (((a.taxa ∪ b.taxa) ∪ c.taxa) ∪ d.taxa).card < n)
    (h₃ : (d.taxa ∪ e.taxa).card < n)
    (h₄ : ((a.taxa ∪ b.taxa) ∪ (d.taxa ∪ e.taxa)).card < n) :
    |(dc g (coreC a b c d e):ℤ) - dc g (coreP a b c d e)| ≤ 2*(n-2:ℕ) := by
  rw [caterpillar_rooted_difference]
  have h1 : ((lineages ((a.taxa ∪ b.taxa) ∪ c.taxa) g - 1:ℕ):ℤ) ≤ (n-2:ℕ) := by
    exact_mod_cast extra_le_bound vg hn h₁
  have h2 : ((lineages (((a.taxa ∪ b.taxa) ∪ c.taxa) ∪ d.taxa) g - 1:ℕ):ℤ) ≤ (n-2:ℕ) := by
    exact_mod_cast extra_le_bound vg hn h₂
  have h3 : ((lineages (d.taxa ∪ e.taxa) g - 1:ℕ):ℤ) ≤ (n-2:ℕ) := by
    exact_mod_cast extra_le_bound vg hn h₃
  have h4 : ((lineages ((a.taxa ∪ b.taxa) ∪ (d.taxa ∪ e.taxa)) g - 1:ℕ):ℤ) ≤ (n-2:ℕ) := by
    exact_mod_cast extra_le_bound vg hn h₄
  rw [abs_le]
  constructor <;> omega

theorem balanced_rooted_bound (g a b c d e : Tree α) (vg : g.Valid)
    {n : ℕ} (hn : 2 ≤ n)
    (h₁ : ((a.taxa ∪ b.taxa) ∪ c.taxa).card < n)
    (h₂ : ((a.taxa ∪ b.taxa) ∪ (d.taxa ∪ e.taxa)).card < n) :
    |(dc g (coreB a b c d e):ℤ) - dc g (coreP a b c d e)| ≤ (n-2:ℕ) := by
  rw [balanced_rooted_difference]
  have h1 : ((lineages ((a.taxa ∪ b.taxa) ∪ c.taxa) g - 1:ℕ):ℤ) ≤ (n-2:ℕ) := by
    exact_mod_cast extra_le_bound vg hn h₁
  have h2 : ((lineages ((a.taxa ∪ b.taxa) ∪ (d.taxa ∪ e.taxa)) g - 1:ℕ):ℤ) ≤ (n-2:ℕ) := by
    exact_mod_cast extra_le_bound vg hn h₂
  rw [abs_le]
  constructor <;> omega

/-- Minimizing the two scores over the same actual gene-root set preserves a
    uniform difference bound. -/
theorem umdc_difference_bound (g s t : Tree α) {B : ℤ}
    (h : ∀ r ∈ rootings g, |(dc r s:ℤ) - dc r t| ≤ B) :
    |(umdc g s:ℤ) - umdc g t| ≤ B := by
  obtain ⟨rs, hrs, hes⟩ := umdc_attained g s
  obtain ⟨rt, hrt, het⟩ := umdc_attained g t
  have hs : (umdc g s:ℤ) ≤ dc rt s := by exact_mod_cast umdc_le hrt
  have ht : (umdc g t:ℤ) ≤ dc rs t := by exact_mod_cast umdc_le hrs
  have h₁ := (abs_le.mp (h rs hrs)).1
  have h₂ := (abs_le.mp (h rt hrt)).2
  rw [abs_le]
  constructor
  · rw [hes] at *; omega
  · rw [het] at *; omega

/-- Complete-data bad-event bound for caterpillar-to-pseudocaterpillar rerooting. -/
theorem caterpillar_umdc_bound (g a b c d e : Tree α) (vg : g.Valid)
    {n : ℕ} (hn : 2 ≤ n)
    (h₁ : ((a.taxa ∪ b.taxa) ∪ c.taxa).card < n)
    (h₂ : (((a.taxa ∪ b.taxa) ∪ c.taxa) ∪ d.taxa).card < n)
    (h₃ : (d.taxa ∪ e.taxa).card < n)
    (h₄ : ((a.taxa ∪ b.taxa) ∪ (d.taxa ∪ e.taxa)).card < n) :
    |(umdc g (coreC a b c d e):ℤ) - umdc g (coreP a b c d e)| ≤ 2*(n-2:ℕ) := by
  apply umdc_difference_bound
  intro r hr
  exact caterpillar_rooted_bound r a b c d e (rootings_valid vg hr) hn h₁ h₂ h₃ h₄

theorem balanced_umdc_bound (g a b c d e : Tree α) (vg : g.Valid)
    {n : ℕ} (hn : 2 ≤ n)
    (h₁ : ((a.taxa ∪ b.taxa) ∪ c.taxa).card < n)
    (h₂ : ((a.taxa ∪ b.taxa) ∪ (d.taxa ∪ e.taxa)).card < n) :
    |(umdc g (coreB a b c d e):ℤ) - umdc g (coreP a b c d e)| ≤ (n-2:ℕ) := by
  apply umdc_difference_bound
  intro r hr
  exact balanced_rooted_bound r a b c d e (rootings_valid vg hr) hn h₁ h₂

end Tree
end UMDCBias
