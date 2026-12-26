import AffineDeletion.Main

namespace AffineDeletion

open Classical

theorem fullRow_true (i : Fin 3) : fullRow i = true := by
  fin_cases i <;> rfl

theorem tip_in_early (b : Bool) : Included (tipRow b) earlyRow := by
  intro i hi
  cases b <;> fin_cases i <;> simp_all [tipRow, leftRow, rightRow, earlyRow]

theorem early_in_full : Included earlyRow fullRow := by
  intro i _
  exact fullRow_true i

variable {K L : Type*} [Fintype K] [Fintype L]

theorem fork_tip_leaf (k : K) : NoOut (@forkSrc K L) (forkTip k) := by
  intro e
  rcases e with (u | k') | l
  · simp [forkSrc, forkRoot, forkTip]
  · simp [forkSrc, forkMiddle, forkTip]
  · simp [forkSrc, forkRoot, forkTip]

theorem fork_outside_leaf (l : L) : NoOut (@forkSrc K L) (forkOutside l) := by
  intro e
  rcases e with (u | k) | l'
  · simp [forkSrc, forkRoot, forkOutside]
  · simp [forkSrc, forkMiddle, forkOutside]
  · simp [forkSrc, forkRoot, forkOutside]

theorem fork_feasible (side : K → Bool) (middle : Row 3)
    (hlo : Included earlyRow middle) :
    Feasible (@forkSrc K L) forkDst (forkRows side middle) := by
  intro e i hi
  rcases e with (u | k) | l
  · exact fullRow_true i
  · exact hlo i (tip_in_early (side k) i hi)
  · exact fullRow_true i

theorem fork_fits [Nonempty K] (side : K → Bool) (middle : Row 3) :
    FitsLeaves (@forkSrc K L) (forkRows side earlyRow) (forkRows side middle) := by
  intro v hv
  rcases v with (b | k) | l
  · cases b
    · exact False.elim (hv (Sum.inl (Sum.inl ())) rfl)
    · obtain ⟨k⟩ := ‹Nonempty K›
      exact False.elim (hv (Sum.inl (Sum.inr k)) rfl)
  · rfl
  · rfl

/-- The fork is a real leaf-observed instance, not just a list of edge costs. -/
theorem fork_canonical [Nonempty K] [Nonempty L] (side : K → Bool)
    (ht : ∃ k, side k = true) (hf : ∃ k, side k = false) :
    canonical (@forkSrc K L) forkDst (forkRows side earlyRow) = forkRows side earlyRow := by
  have hsub := canonical_below (@forkSrc K L) forkDst (forkRows side earlyRow)
    (forkRows side earlyRow) (fork_feasible side earlyRow (fun _ h => h))
    (fork_fits side earlyRow)
  have hreverse : ∀ v, Included (forkRows side earlyRow v)
      (canonical (@forkSrc K L) forkDst (forkRows side earlyRow) v) := by
    intro v i hi
    apply (canonical_true_iff (@forkSrc K L) forkDst (forkRows side earlyRow) v i).mpr
    rcases v with (b | k) | l
    · cases b
      · obtain ⟨l⟩ := ‹Nonempty L›
        exact ⟨forkOutside l, fork_outside_leaf l,
          Reach.step (Sum.inr l) (Reach.refl _), fullRow_true i⟩
      · fin_cases i
        · obtain ⟨k, hk⟩ := ht
          refine ⟨forkTip k, fork_tip_leaf k,
            Reach.step (Sum.inl (Sum.inr k)) (Reach.refl _), ?_⟩
          simp [forkRows, forkTip, tipRow, hk, leftRow]
        · simp [forkRows, earlyRow] at hi
        · obtain ⟨k, hk⟩ := hf
          refine ⟨forkTip k, fork_tip_leaf k,
            Reach.step (Sum.inl (Sum.inr k)) (Reach.refl _), ?_⟩
          simp [forkRows, forkTip, tipRow, hk, rightRow]
    · exact ⟨forkTip k, fork_tip_leaf k, Reach.refl _, hi⟩
    · exact ⟨forkOutside l, fork_outside_leaf l, Reach.refl _, hi⟩
  funext v i
  have h1 := hsub v i
  have h2 := hreverse v i
  cases hc : canonical (@forkSrc K L) forkDst (forkRows side earlyRow) v i <;>
    cases hr : forkRows side earlyRow v i <;> simp_all

theorem full_edge_zero (a b : ℝ) : edgeCost a b fullRow fullRow = 0 := by
  simp [edgeCost, events, edgeWord, runs, nextFlag, opening, encode, size,
    fullRow, Fin.sum_univ_succ, List.ofFn_succ]

theorem fork_totalCost (a b : ℝ) (α β : K → ℝ) (γ δ : L → ℝ)
    (side : K → Bool) (middle : Row 3) :
    totalCost (@forkSrc K L) forkDst (forkWeight a α γ) (forkWeight b β δ)
      (forkRows side middle) = forkCost a b α β side middle := by
  simp [totalCost, forkSrc, forkDst, forkWeight, forkRows, forkRoot, forkMiddle,
    forkTip, forkOutside, Fintype.sum_sum_type, forkCost, full_edge_zero]

theorem realized_fork_gap [Nonempty K] [Nonempty L] (a b : ℝ) (α β : K → ℝ)
    (γ δ : L → ℝ) (side : K → Bool) (ht : ∃ k, side k = true) (hf : ∃ k, side k = false) :
    totalCost (@forkSrc K L) forkDst (forkWeight a α γ) (forkWeight b β δ)
      (canonical forkSrc forkDst (forkRows side earlyRow)) -
    totalCost (@forkSrc K L) forkDst (forkWeight a α γ) (forkWeight b β δ)
      (forkRows side fullRow) = a - ((∑ k, β k) - b) := by
  rw [fork_canonical side ht hf, fork_totalCost, fork_totalCost]
  exact fork_cost_identity a b α β side

theorem realized_fork_counterexample [Nonempty K] [Nonempty L] (a b : ℝ)
    (α β : K → ℝ) (γ δ : L → ℝ) (side : K → Bool)
    (ht : ∃ k, side k = true) (hf : ∃ k, side k = false)
    (hfail : (∑ k, β k) - b < a) :
    Feasible (@forkSrc K L) forkDst (forkRows side fullRow) ∧
    FitsLeaves (@forkSrc K L) (forkRows side earlyRow) (forkRows side fullRow) ∧
    totalCost (@forkSrc K L) forkDst (forkWeight a α γ) (forkWeight b β δ)
      (forkRows side fullRow) <
    totalCost (@forkSrc K L) forkDst (forkWeight a α γ) (forkWeight b β δ)
      (canonical forkSrc forkDst (forkRows side earlyRow)) := by
  refine ⟨fork_feasible side fullRow early_in_full, fork_fits side fullRow, ?_⟩
  have hh := realized_fork_gap a b α β γ δ side ht hf
  linarith

theorem degree_eq_sum {V E : Type*} [Fintype V] [Fintype E]
    (f : E → V) (v : V) : degree f v = ∑ e, if f e = v then 1 else 0 := by
  classical
  rw [← Finset.sum_filter]
  simp [degree]

theorem fork_root_outdegree : degree (@forkSrc K L) forkRoot = Fintype.card L + 1 := by
  rw [degree_eq_sum]
  simp [forkSrc, forkRoot, forkMiddle, Fintype.sum_sum_type, add_comm]

theorem fork_middle_outdegree : degree (@forkSrc K L) forkMiddle = Fintype.card K := by
  rw [degree_eq_sum]
  simp [forkSrc, forkRoot, forkMiddle, Fintype.sum_sum_type]

theorem fork_root_indegree : degree (@forkDst K L) forkRoot = 0 := by
  rw [degree_eq_sum]
  simp [forkDst, forkRoot, forkMiddle, forkTip, forkOutside, Fintype.sum_sum_type]

theorem fork_middle_indegree : degree (@forkDst K L) forkMiddle = 1 := by
  rw [degree_eq_sum]
  simp [forkDst, forkRoot, forkMiddle, forkTip, forkOutside, Fintype.sum_sum_type]

theorem threshold_degree (d : ℕ) (hd : 2 ≤ d) :
    ∀ v : ForkNode (Fin d) (Fin (d - 1)), ¬ NoOut forkSrc v →
      degree forkDst v ≤ 1 ∧ d ≤ degree forkSrc v := by
  intro v hv
  rcases v with (b | k) | l
  · cases b
    · change degree forkDst forkRoot ≤ 1 ∧ d ≤ degree forkSrc forkRoot
      rw [fork_root_indegree, fork_root_outdegree]
      simp only [Fintype.card_fin]
      omega
    · change degree forkDst forkMiddle ≤ 1 ∧ d ≤ degree forkSrc forkMiddle
      rw [fork_middle_indegree, fork_middle_outdegree]
      simp
  · exact False.elim (hv (fork_tip_leaf k))
  · exact False.elim (hv (fork_outside_leaf l))

theorem threshold_mixed (d : ℕ) (hd : 2 ≤ d) :
    (∃ k, thresholdSide d k = true) ∧ (∃ k, thresholdSide d k = false) := by
  constructor
  · exact ⟨⟨0, by omega⟩, by simp [thresholdSide]⟩
  · exact ⟨⟨1, by omega⟩, by simp [thresholdSide]⟩

/-- For every minimum branching degree, a three-column genuine-tree witness. -/
theorem common_threshold_failure (d : ℕ) (hd : 2 ≤ d) (α β : ℝ)
    (hfail : ((d : ℝ) - 1) * β < α) :
    Feasible (@forkSrc (Fin d) (Fin (d - 1))) forkDst (thresholdRows d fullRow) ∧
    FitsLeaves forkSrc (thresholdRows d earlyRow) (thresholdRows d fullRow) ∧
    totalCost forkSrc forkDst (fun _ => α) (fun _ => β) (thresholdRows d fullRow) <
      totalCost forkSrc forkDst (fun _ => α) (fun _ => β)
        (canonical forkSrc forkDst (thresholdRows d earlyRow)) := by
  letI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  letI : Nonempty (Fin (d - 1)) := ⟨⟨0, by omega⟩⟩
  have hmix := threshold_mixed d hd
  have hh := realized_fork_counterexample (K := Fin d) (L := Fin (d - 1))
    α β (fun _ => α) (fun _ => β) (fun _ => α) (fun _ => β)
    (thresholdSide d) hmix.1 hmix.2
  have h : (∑ _k : Fin d, β) - β < α := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith
  have hweights (a : ℝ) :
      forkWeight a (fun _ : Fin d => a) (fun _ : Fin (d - 1) => a) = (fun _ => a) := by
    funext e
    rcases e with (u | k) | l <;> rfl
  simpa [thresholdRows, hweights] using hh h

theorem common_threshold_tie (d : ℕ) (hd : 2 ≤ d) (α β : ℝ)
    (heq : ((d : ℝ) - 1) * β = α) :
    thresholdRows d fullRow ≠ canonical (@forkSrc (Fin d) (Fin (d - 1))) forkDst
      (thresholdRows d earlyRow) ∧
    totalCost forkSrc forkDst (fun _ => α) (fun _ => β) (thresholdRows d fullRow) =
      totalCost forkSrc forkDst (fun _ => α) (fun _ => β)
        (canonical forkSrc forkDst (thresholdRows d earlyRow)) := by
  letI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  letI : Nonempty (Fin (d - 1)) := ⟨⟨0, by omega⟩⟩
  have hmix := threshold_mixed d hd
  have hcanon := fork_canonical (K := Fin d) (L := Fin (d - 1))
    (thresholdSide d) hmix.1 hmix.2
  have hweights (a : ℝ) :
      forkWeight a (fun _ : Fin d => a) (fun _ : Fin (d - 1) => a) = (fun _ => a) := by
    funext e
    rcases e with (u | k) | l <;> rfl
  constructor
  · rw [show canonical forkSrc forkDst (thresholdRows d earlyRow) =
        thresholdRows d earlyRow by exact hcanon]
    intro hh
    have hx := congrArg (fun f => f forkMiddle (1 : Fin 3)) hh
    simp [thresholdRows, forkRows, forkMiddle, fullRow, earlyRow] at hx
  · have hg := realized_fork_gap (K := Fin d) (L := Fin (d - 1))
      α β (fun _ => α) (fun _ => β) (fun _ => α) (fun _ => β)
      (thresholdSide d) hmix.1 hmix.2
    simp only [hweights, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hg
    change totalCost forkSrc forkDst (fun _ => α) (fun _ => β)
        (forkRows (thresholdSide d) fullRow) =
      totalCost forkSrc forkDst (fun _ => α) (fun _ => β)
        (canonical forkSrc forkDst (forkRows (thresholdSide d) earlyRow))
    nlinarith

end AffineDeletion
