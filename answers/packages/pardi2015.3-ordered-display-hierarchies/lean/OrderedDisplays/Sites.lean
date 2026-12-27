module

public import OrderedDisplays.Hidden

@[expose] public section

noncomputable section

namespace OrderedDisplays

variable {X : Type} [Fintype X]

/-- The emission vectors themselves serve as the terminal labels. -/
theorem site_reconstruction (s t : Hierarchy (X → ℝ)) (hs : Valid s) (ht : Valid t)
    (he : ∀ x ∈ labels s, Distribution x) (hf : ∀ x ∈ labels t, Distribution x)
    (hw : ∀ w : List X,
      w.length < 2^((labels s).length - 1) + 2^((labels t).length - 1) →
      siteLaw s w = siteLaw t w) : Same s t := by
  classical
  obtain ⟨ps,js⟩ := experiment_properties hs
  obtain ⟨pt,jt⟩ := experiment_properties ht
  have : Nonempty (experiment s).State := ps.nonempty
  rw [← experiment_size,← experiment_size] at hw
  have ev := ((experiment s).chain.emission_lift (experiment t).chain
    (experiment s).output (experiment t).output js jt
    (fun i => (he _ (experiment_mem _ i)).2) (fun i => (hf _ (experiment_mem _ i)).2)).mp hw
  apply two_lags s t hs ht 3 ⟨1,rfl⟩ (.inl (by decide))
  · intro i
    have eq := ev [atom i]
    rw [Chain.test_one ps,Chain.test_one pt] at eq
    rw [← marginal_experiment hs,← marginal_experiment ht]
    exact eq
  · intro k hk i j _
    obtain ⟨l,rfl⟩ : ∃ l, k = l+1 := ⟨k-1,by omega⟩
    have eq := ev (atom i :: (List.replicate l 1 ++ [atom j]))
    rw [Chain.test_pair ps, Chain.test_pair pt] at eq
    rw [← joint_experiment hs,← joint_experiment ht]
    exact eq

theorem bounded_site_reconstruction (s t : Hierarchy (X → ℝ)) (hs : Valid s) (ht : Valid t)
    (he : ∀ x ∈ labels s, Distribution x) (hf : ∀ x ∈ labels t, Distribution x)
    (m : ℕ) (h₁ : (labels s).length ≤ m) (h₂ : (labels t).length ≤ m)
    (hw : ∀ w : List X, w.length < 2^m → siteLaw s w = siteLaw t w) : Same s t := by
  refine site_reconstruction s t hs ht he hf fun w h => hw w ?_
  have a := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.sub_le_sub_right h₁ 1)
  have b := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.sub_le_sub_right h₂ 1)
  have c : 2^m = 2^(m-1) * 2 :=
    calc
      (2:ℕ)^m = 2^((m-1)+1) := congrArg (2^·) (by have := labels_pos s; omega)
      _ = _ := pow_succ _ _
  omega

end OrderedDisplays
