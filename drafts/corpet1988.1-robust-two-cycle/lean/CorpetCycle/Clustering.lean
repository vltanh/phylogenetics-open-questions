module

public import CorpetCycle.Maximum

@[expose] public section

namespace CorpetCycle

private theorem first_choice (s : ℕ → ℕ → ℝ)
    (h : ∀ p ∈ pairs 4, p ≠ (2,3) → s p.1 p.2 < s 2 3) :
    chooseMax (clusterScore s initialClusters) (pairs initialClusters.length) = some (2,3) := by
  apply chooseMax_eq_of_strict
  · decide
  · intro p hp hne
    have hh := h p (by simpa only [initialClusters, List.length_cons, List.length_nil] using hp) hne
    change p ∈ [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simpa [clusterScore, initialClusters, leaves] using hh

/-- With two clusters the sole candidate is selected independently of scores. -/
theorem agglomerate_two (s : ℕ → ℕ → ℝ) (a b : Tree) :
    agglomerate s 1 [a,b] = .fork a b := by
  have hp : pairs ([a,b] : List Tree).length = [(0,1)] := rfl
  rw [agglomerate, hp]
  rfl

/-- Actual three agglomerative merges, with all alternatives at the first two
    steps compared. At the third step only one pair remains. -/
theorem guide_A (s : ℕ → ℕ → ℝ)
    (hfirst : ∀ p ∈ pairs 4, p ≠ (2,3) → s p.1 p.2 < s 2 3)
    (h01 : s 0 1 < (s 0 2 + s 0 3)/2)
    (h12 : (s 1 2 + s 1 3)/2 < (s 0 2 + s 0 3)/2) : guide s = treeA := by
  have hfirst' := first_choice s hfirst
  have hsecond : chooseMax (clusterScore s [.leaf 0,.leaf 1,cherry])
      (pairs ([.leaf 0,.leaf 1,cherry] : List Tree).length) = some (0,2) := by
    apply chooseMax_eq_of_strict
    · decide
    · intro p hp hne
      change p ∈ [(0,1),(0,2),(1,2)] at hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · simpa [clusterScore, cherry, leaves] using h01
      · exact False.elim (hne rfl)
      · simpa [clusterScore, cherry, leaves] using h12
  unfold guide
  rw [agglomerate, hfirst']
  change agglomerate s 2 [.leaf 0,.leaf 1,cherry] = treeA
  rw [agglomerate, hsecond]
  change agglomerate s 1 [.fork (.leaf 0) cherry,.leaf 1] = treeA
  exact agglomerate_two s _ _

theorem guide_B (s : ℕ → ℕ → ℝ)
    (hfirst : ∀ p ∈ pairs 4, p ≠ (2,3) → s p.1 p.2 < s 2 3)
    (h01 : s 0 1 < (s 1 2 + s 1 3)/2)
    (h02 : (s 0 2 + s 0 3)/2 < (s 1 2 + s 1 3)/2) : guide s = treeB := by
  have hfirst' := first_choice s hfirst
  have hsecond : chooseMax (clusterScore s [.leaf 0,.leaf 1,cherry])
      (pairs ([.leaf 0,.leaf 1,cherry] : List Tree).length) = some (1,2) := by
    apply chooseMax_eq_of_strict
    · decide
    · intro p hp hne
      change p ∈ [(0,1),(0,2),(1,2)] at hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · simpa [clusterScore, cherry, leaves] using h01
      · simpa [clusterScore, cherry, leaves] using h02
      · exact False.elim (hne rfl)
  unfold guide
  rw [agglomerate, hfirst']
  change agglomerate s 2 [.leaf 0,.leaf 1,cherry] = treeB
  rw [agglomerate, hsecond]
  change agglomerate s 1 [.leaf 0,.fork (.leaf 1) cherry] = treeB
  exact agglomerate_two s _ _

theorem guide_A_of_certificate {θ : Parameters} (hθ : InBox θ)
    {F : ℕ → ℕ → Feature} (h : GuideACertificate F) :
    guide (fun i j => eval (F i j) θ) = treeA := by
  apply guide_A
  · intro p hp hne
    exact dominance_sound hθ (h.1 p hp hne)
  · have hh := dominance_sound hθ h.2.2
    simp only [eval_add] at hh
    linarith
  · have hh := dominance_sound hθ h.2.1
    simp only [eval_add] at hh
    linarith

theorem guide_B_of_certificate {θ : Parameters} (hθ : InBox θ)
    {F : ℕ → ℕ → Feature} (h : GuideBCertificate F) :
    guide (fun i j => eval (F i j) θ) = treeB := by
  apply guide_B
  · intro p hp hne
    exact dominance_sound hθ (h.1 p hp hne)
  · have hh := dominance_sound hθ h.2.2
    simp only [eval_add] at hh
    linarith
  · have hh := dominance_sound hθ h.2.1
    simp only [eval_add] at hh
    linarith

end CorpetCycle
