module

public import LocusQuartets.SpeciesTree

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets.Species.Tree

open scoped NNReal

variable {α : Type*} [DecidableEq α] {t : Tree α} {M : Finset α}

/-- Weights of internal edges strictly below the top of a subtree. -/
def inner (t : Tree α) (w : Population → ℝ≥0) : Finset ℝ :=
  ((t.branches.filter fun b => 2 ≤ b.1.card).map fun b => (w b.2 : ℝ)).toFinset

theorem mem_inner {w : Population → ℝ≥0} {x : ℝ} :
    x ∈ t.inner w ↔ ∃ b ∈ t.branches, 2 ≤ b.1.card ∧ x = (w b.2 : ℝ) := by
  simp only [inner, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
  grind

/-- Distinct internal edge weights in the unrooted tree. Suppression
of the root adds the incident branch weights. If a child is a leaf the
resulting edge is pendant. -/
def internal (w : Population → ℝ≥0) : Tree α → Finset ℝ
  | leaf _ => ∅
  | fork l e r f => l.inner w ∪ r.inner w ∪
      if 2 ≤ l.tips.card ∧ 2 ≤ r.tips.card then {(w e : ℝ) + w f} else ∅

theorem internal_pos {w : Population → ℝ≥0} (h : ∀ e, 0 < w e)
    {x : ℝ} (hx : x ∈ t.internal w) : 0 < x := by
  cases t with
  | leaf => simp [internal] at hx
  | fork l e r f =>
    rw [internal,Finset.mem_union,Finset.mem_union,mem_inner,mem_inner] at hx
    rcases hx with (⟨b,_,_,rfl⟩ | ⟨b,_,_,rfl⟩) | hx
    · exact NNReal.coe_pos.mpr (h b.2)
    · exact NNReal.coe_pos.mpr (h b.2)
    · split at hx
      · rw [Finset.mem_singleton.mp hx]
        exact add_pos (NNReal.coe_pos.mpr (h e)) (NNReal.coe_pos.mpr (h f))
      · contradiction

/-- Every quartet traverses at least one complete unrooted internal
edge. In a balanced root split both incident branches contribute. -/
theorem internal_le_length (hv : t.Valid) (hm : t.count M = 4)
    (w : Population → ℝ≥0) : ∃ x ∈ t.internal w, x ≤ t.lengthFor w M := by
  cases t with
  | leaf a =>
    have h := (leaf a).count_le M
    simp [tips] at h
    omega
  | fork l e r f =>
    obtain ⟨hl,hr,hd⟩ := hv
    rw [count_fork hd] at hm
    have h₁ := l.length_nonneg w M
    have h₂ := r.length_nonneg w M
    rw [internal,lengthFor]
    by_cases ha : l.count M = 2
    · have hb : r.count M = 2 := by omega
      have hc : 2 ≤ l.tips.card ∧ 2 ≤ r.tips.card := by
        have := l.count_le M
        have := r.count_le M
        omega
      simp only [ha,hb,hc,↓reduceIte]
      exact ⟨_, Finset.mem_union_right _ (Finset.mem_singleton_self _), by linarith⟩
    have hb : r.count M ≠ 2 := by omega
    simp only [ha,hb,↓reduceIte,add_zero]
    rcases show 3 ≤ l.count M ∨ 3 ≤ r.count M by omega with h | h
    · obtain ⟨b,hb,hm⟩ := pair_branch hl h
      have hcard : 2 ≤ b.1.card := hm ▸ Finset.card_le_card Finset.inter_subset_left
      exact ⟨_, Finset.mem_union_left _ (Finset.mem_union_left _
        (mem_inner.mpr ⟨b,hb,hcard,rfl⟩)), (weight_le hb hm w).trans (le_add_of_nonneg_right h₂)⟩
    · obtain ⟨b,hb,hm⟩ := pair_branch hr h
      have hcard : 2 ≤ b.1.card := hm ▸ Finset.card_le_card Finset.inter_subset_left
      exact ⟨_, Finset.mem_union_left _ (Finset.mem_union_right _
        (mem_inner.mpr ⟨b,hb,hcard,rfl⟩)), (weight_le hb hm w).trans (le_add_of_nonneg_left h₁)⟩

theorem internal_nonempty (hv : t.Valid) (hm : t.count M = 4) (w : Population → ℝ≥0) :
    (t.internal w).Nonempty := by
  obtain ⟨x,hx,_⟩ := internal_le_length hv hm w
  exact ⟨x,hx⟩

theorem minimum_le_length (hv : t.Valid) (hm : t.count M = 4) (w : Population → ℝ≥0) :
    (t.internal w).min' (internal_nonempty hv hm w) ≤ t.lengthFor w M := by
  obtain ⟨x,hx,h⟩ := internal_le_length hv hm w
  exact (Finset.min'_le _ _ hx).trans h

/-- Relate physical duration to pair time under heterogeneous rates. -/
theorem rate_bound (ρ : ℝ) (hρ : ∀ b ∈ t.branches, ρ ≤ b.2.rate) (M : Finset α) :
    ρ * t.lengthFor Population.duration M ≤ t.span M := by
  unfold span
  induction t with
  | leaf => simp [lengthFor]
  | fork l e r f ih jh =>
    have he : ρ ≤ e.rate := hρ (l.tips,e) (by simp [branches])
    have hf : ρ ≤ f.rate := hρ (r.tips,f) (by simp [branches])
    specialize ih (fun b hb => hρ b (by simp [branches,hb]))
    specialize jh (fun b hb => hρ b (by simp [branches,hb]))
    simp only [lengthFor,mul_add]
    refine add_le_add (add_le_add ih ?_) (add_le_add jh ?_)
    · split
      · rw [mul_comm]
        exact mul_le_mul_of_nonneg_left he e.duration.coe_nonneg
      · simp
    · split
      · rw [mul_comm]
        exact mul_le_mul_of_nonneg_left hf f.duration.coe_nonneg
      · simp

theorem minimum_rate_bound (hv : t.Valid) (hm : t.count M = 4) {ρ : ℝ} (h : 0 ≤ ρ)
    (hρ : ∀ b ∈ t.branches, ρ ≤ b.2.rate) :
    ρ * (t.internal Population.duration).min' (internal_nonempty hv hm _) ≤ t.span M :=
  (mul_le_mul_of_nonneg_left (minimum_le_length hv hm Population.duration) h).trans
    (rate_bound ρ hρ M)

end LocusQuartets.Species.Tree
