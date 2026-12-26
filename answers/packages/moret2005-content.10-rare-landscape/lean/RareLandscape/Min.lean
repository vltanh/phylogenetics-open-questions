module

public import RareLandscape.Coarea
public import RareLandscape.Atoms

@[expose] public noncomputable section

open RareLandscape Finset Filter Asymptotics
open scoped Topology

namespace RareLandscapeProof

variable {S X V : Type*} [Fintype S] [Fintype V] [DecidableEq V]

omit [Fintype S] in
lemma min_witness (T : Tree X V) (Q : Matrix S S ℝ) (y : Pattern X S) :
    ∃ η : V → S, LeafMatch T y η ∧ MinCount T Q y = HistCount T Q η := by
  obtain ⟨η,hη⟩ := leaf_extend T y (y (Classical.choice (tree_leaves T)))
  exact Nat.sInf_mem (s := {k | ∃ σ : V → S, LeafMatch T y σ ∧ k = HistCount T Q σ})
    ⟨_,η,hη,rfl⟩

omit [Fintype S] [Fintype V] in
lemma min_le (T : Tree X V) (Q : Matrix S S ℝ) (y : Pattern X S)
    (η : V → S) (hη : LeafMatch T y η) : MinCount T Q y ≤ HistCount T Q η :=
  Nat.sInf_le ⟨η,hη,rfl⟩

omit [Fintype S] in
lemma min_as_metric (T : Tree X V) (Q : Matrix S S ℝ) (y : Pattern X S) :
    (MinCount T Q y : ℝ) = Parsimony T (fun g h => (JumpDistance Q g h : ℝ)) y := by
  obtain ⟨η,hη,hw⟩ := min_witness T Q y
  let W := {r | ∃ σ : V → S, LeafMatch T y σ ∧
    r = ∑ e ∈ T.arcs, (JumpDistance Q (σ e.1) (σ e.2) : ℝ)}
  have hm : (MinCount T Q y : ℝ) ∈ W :=
    ⟨η,hη,by rw [hw, HistCount, Nat.cast_sum]⟩
  have hl : ∀ r ∈ W, (MinCount T Q y : ℝ) ≤ r := by
    rintro _ ⟨τ,hτ,rfl⟩
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr (min_le _ _ _ _ hτ)
  exact le_antisymm (le_csInf ⟨_,hm⟩ hl) (csInf_le ⟨_,hl⟩ hm)

lemma min_two (P : Truth S X V) (F : Fit S P.pi) (T : Tree X V) (side : X → Bool) (g h : S) :
    MinCount T F.Q (fun x => if side x then h else g) =
      JumpDistance F.Q g h * CutCost T side := by
  apply Nat.cast_injective (R := ℝ)
  rw [min_as_metric, two_state_cost T _ (jump_metric P F), Nat.cast_mul]

lemma forced_flat (P : Truth S X V) (F : Fit S P.pi) (T : Tree X V) (side : X → Bool)
    (g h : S) (e : V × V) (he : e ∈ T.arcs)
    (hk : ∀ σ : V → Bool, LeafMatch T side σ → numFlips T σ = CutCost T side → σ e.1 = σ e.2)
    (η : V → S) (hη : LeafMatch T (fun x => if side x then h else g) η)
    (hm : HistCount T F.Q η = MinCount T F.Q (fun x => if side x then h else g)) :
    η e.1 = η e.2 := by
  have hs (σ : V → Bool) (hσ : LeafMatch T side σ) :
      CutCost T side ≤ ∑ f ∈ T.arcs.erase e, if σ f.1 = σ f.2 then 0 else (1 : ℕ) := by
    have hc := cut_le T side σ hσ
    rcases hc.eq_or_lt with hc|hc
    · have heq := hk σ hσ hc.symm
      unfold numFlips at hc
      rw [← sum_erase_add _ _ he,ite_eq_left heq,add_zero] at hc
      exact hc.le
    unfold numFlips at hc
    rw [← sum_erase_add _ _ he] at hc
    split at hc <;> omega
  have hh := metric_lower T _ (jump_metric P F) side _ hs g h η hη
  rw [min_two P F, HistCount, ← sum_erase_add _ _ he] at hm
  simp only [← Nat.cast_sum, ← Nat.cast_mul,Nat.cast_le] at hh
  exact ((jump_metric P F).2.1 _ _).mp (by rw [Nat.cast_eq_zero]; omega)

end RareLandscapeProof
