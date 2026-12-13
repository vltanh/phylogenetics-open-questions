import ClusterCuts.Defs

open Filter
open scoped Classical
open ClusterCuts

namespace ClusterCutsChallenge

theorem threshold_cut_output {V : Type*} [DecidableEq V]
    (w : V → V → ℝ) (nonneg : ∀ u v, 0 ≤ w u v) (k : ℝ)
    (S : Finset V) (output : Finset (Finset V))
    (nonempty : S.Nonempty) (run : RefinesByCut w k S output) :
    ∀ U, U ∈ output ↔ maximalRobust w k S U := by
  induction run with
  | stop S robust =>
    intro U
    rw [Finset.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨nonempty,Finset.Subset.refl _,robust,fun T h h' => (h.2 h').elim⟩
    · rintro ⟨_,sub,_,maximal⟩
      exact Finset.Subset.antisymm sub (by
        by_contra n
        exact maximal S ⟨sub,n⟩ (Finset.Subset.refl _) robust)
  | split S A L R side cheap _ _ left right =>
    have Bne : (S \ A).Nonempty := by
      obtain ⟨x,hx,hn⟩ := Finset.not_subset.mp side.2.2
      exact ⟨x,Finset.mem_sdiff.mpr ⟨hx,hn⟩⟩
    have inside (T : Finset V) (sub : T ⊆ S) (rob : Robust w k T) :
        T ⊆ A ∨ T ⊆ S \ A := by
      by_cases ha : T ⊆ A
      · exact .inl ha
      right
      intro x hx
      refine Finset.mem_sdiff.mpr ⟨sub hx,?_⟩
      intro hxa
      have cut := rob (T ∩ A) ⟨⟨x,Finset.mem_inter.mpr ⟨hx,hxa⟩⟩,
        Finset.inter_subset_left,fun bad => ha (bad.trans Finset.inter_subset_right)⟩
      refine cut.not_ge (le_trans ?_ cheap)
      unfold cutWeight
      refine le_trans (Finset.sum_le_sum (g := fun u => ∑ v ∈ S \ A, w u v) ?_) ?_
      · intro u _
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro v hv
          obtain ⟨vt,out⟩ := Finset.mem_sdiff.mp hv
          exact Finset.mem_sdiff.mpr ⟨sub vt,fun va => out (Finset.mem_inter.mpr ⟨vt,va⟩)⟩
        · exact fun v _ _ => nonneg u v
      · exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
          fun u _ _ => Finset.sum_nonneg (fun v _ => nonneg u v)
    intro U
    rw [Finset.mem_union,left side.1 U,right Bne U]
    constructor
    · rintro (⟨ne,sub,rob,maximal⟩ | ⟨ne,sub,rob,maximal⟩)
      · refine ⟨ne,sub.trans side.2.1,rob,?_⟩
        intro T ut st ht
        rcases inside T st ht with h|h
        · exact maximal T ut h ht
        obtain ⟨x,hx⟩ := ne
        exact (Finset.mem_sdiff.mp (h (ut.1 hx))).2 (sub hx)
      · refine ⟨ne,sub.trans Finset.sdiff_subset,rob,?_⟩
        intro T ut st ht
        rcases inside T st ht with h|h
        · obtain ⟨x,hx⟩ := ne
          exact (Finset.mem_sdiff.mp (sub hx)).2 (h (ut.1 hx))
        exact maximal T ut h ht
    · rintro ⟨ne,sub,rob,maximal⟩
      rcases inside U sub rob with h|h
      · exact .inl ⟨ne,h,rob,fun T ut st => maximal T ut (st.trans side.2.1)⟩
      · exact .inr ⟨ne,h,rob,fun T ut st => maximal T ut (st.trans Finset.sdiff_subset)⟩

theorem fixed_cut_output {V : Type*} [DecidableEq V]
    (w : V → V → ℝ) (symm : ∀ u v, w u v = w v u)
    (nonneg : ∀ u v, 0 ≤ w u v) (k : ℝ)
    (S : Finset V) (output : Finset (Finset V))
    (nonempty : S.Nonempty) (run : RefinesByMinCut w (fun _ => k) S output) :
    ∀ U, U ∈ output ↔ maximalRobust w k S U := by
  apply threshold_cut_output w nonneg k S output nonempty
  clear nonempty
  induction run with
  | stop S h => exact .stop S h
  | split S A L R side cheap _ _ _ left right =>
    exact .split S A L R side cheap left right

theorem er_cut_threshold (a c critical C : ℝ) (k : ℕ → ℝ)
    (a_pos : 0 < a) (c_pos : 0 < c) (above : c < critical)
    (root : degreeRate c critical = 1)
    (bounded : ∀ᶠ m in atTop, |k m - c * Real.log (m : ℝ)| ≤ C) :
    Tendsto (fun m => erProbability m a (k m)) atTop
      (nhds (if critical ≤ a then 1 else 0)) := by
  sorry

theorem er_log_window (c critical beta C : ℝ) (k : ℕ → ℝ)
    (c_pos : 0 < c) (above : c < critical) (root : degreeRate c critical = 1)
    (away : beta ≠ 1 / (2 * Real.log (critical / c)))
    (bounded : ∀ᶠ m in atTop, |k m - (c * Real.log (m : ℝ) +
      beta * Real.log (Real.log (m : ℝ)))| ≤ C) :
    Tendsto (fun m => erProbability m critical (k m)) atTop
      (nhds (if beta < 1 / (2 * Real.log (critical / c)) then 1 else 0)) := by
  sorry

theorem sbm_quotient_phase {K : ℕ} (enough : 2 ≤ K)
    (c critical C : ℝ) (c_pos : 0 < c) (above : c < critical)
    (root : degreeRate c critical = 1) (a : Fin K → ℝ) (b : Fin K → Fin K → ℝ)
    (strong : ∀ i, critical ≤ a i) (symm : ∀ i j, b i j = b j i)
    (nonneg : ∀ i j, 0 ≤ b i j)
    (away : ∀ S A : Finset (Fin K), ProperSide S A → cutWeight b S A ≠ c)
    (threshold : ℕ → ℝ)
    (bounded : ∀ᶠ m in atTop, |threshold m - c * Real.log (m : ℝ)| ≤ C) :
    Tendsto (fun m => blockProbability m a b threshold) atTop
      (nhds (if quotientEligible b c then 1 else 0)) := by
  sorry

theorem ari_refinement (N T P X A B : ℝ) (Npos : 0 < N) (Bpos : 0 < B)
    (old : 0 < ariDenominator N T P) (new : 0 < ariDenominator N T (P - B)) :
    ari N T P X < ari N T (P - B) (X - A) ↔
      A / B < T / N + ari N T P X * (1 / 2 - T / N) := by
  let s := ari N T P X
  have e : s * ariDenominator N T P = ariNumerator N T P X :=
    div_mul_cancel₀ _ old.ne'
  change s < ariNumerator N T (P-B) (X-A) / ariDenominator N T (P-B) ↔
      A / B < T / N + s * (1 / 2 - T / N)
  rw [lt_div_iff₀ new,div_lt_iff₀ Bpos]
  have eq : ariNumerator N T (P-B) (X-A) - s * ariDenominator N T (P-B) =
      (T / N + s * (1 / 2 - T / N)) * B - A := by
    unfold ariNumerator ariDenominator at *
    linear_combination -e
  rw [← sub_pos, eq, sub_pos]

theorem schedule_independent {V : Type*} [DecidableEq V]
    (w : V → V → ℝ) (nonneg : ∀ u v, 0 ≤ w u v) (k : ℝ)
    (S : Finset V) (L R : Finset (Finset V)) (nonempty : S.Nonempty)
    (left : RefinesByCut w k S L) (right : RefinesByCut w k S R) : L = R := by
  ext U
  rw [threshold_cut_output w nonneg k S L nonempty left U,
    threshold_cut_output w nonneg k S R nonempty right U]

end ClusterCutsChallenge
