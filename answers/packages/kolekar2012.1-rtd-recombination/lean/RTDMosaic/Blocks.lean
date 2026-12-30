module

public import RTDMosaic.Main
public import RTDMosaic.ScanDefs

@[expose] public section

noncomputable section
open Finset

namespace RTDMosaic

theorem skip_run (L a p k : ℕ) (as : List ℕ) (hp : L+a ≤ p) :
    window (train L (a :: as)) p k = window (train L as) (p-(L+a)) k := by
  have he : p-L-a = p-(L+a) := by omega
  simp [window,train_cons,List.drop_append,List.drop_replicate,
    show L-p=0 by omega,show a-(p-L)=0 by omega, he]

theorem take_blockU (K : ℕ) (hK : 1 ≤ K) (as : List ℕ) :
    window (train K (K :: as)) (K-1) (K+2) = blockU K := by
  have hc : (train K as).take 1 = [Base.C] := by
    simpa only [window,List.drop_zero,List.replicate_one] using window_prefix_C K 1 as hK
  rw [window,train_cons,List.drop_append_of_le_length (by simp),
    List.drop_replicate, show K-(K-1) = 1 by omega, List.replicate_one]
  simp only [List.singleton_append,List.take_succ_cons,List.take_append,
    List.length_replicate,List.take_replicate,show min (K+1) K=K by omega,
    show K+1-K=1 by omega,hc,blockU]
  rfl

theorem take_blockV (K : ℕ) (hK : 1 ≤ K) (as : List ℕ) :
    window (train K ((K+1) :: as)) (K-1) (K+2) = blockV K := by
  rw [window,train_cons,List.drop_append_of_le_length (by simp),
    List.drop_replicate,show K-(K-1)=1 by omega,List.replicate_one]
  simp only [List.singleton_append,List.take_succ_cons,List.take_append_of_le_length
    (by simp : K+1 ≤ (List.replicate (K+1) Base.A).length),List.take_replicate,
    min_self,blockV]

/-- `thm:local` Literal windows give the specified local block pairs. -/
theorem family_windows (K : ℕ) (hK : 1 ≤ K) :
    testWindows K (familyP K) 0 = blockU K ∧ testWindows K (familyP K) 1 = blockU K ∧
    testWindows K (familyQ K) 0 = blockV K ∧ testWindows K (familyQ K) 1 = blockV K ∧
    testWindows K (familyR K) 0 = blockU K ∧ testWindows K (familyR K) 1 = blockV K := by
  have first (as : List ℕ) :
      window (train K (K :: as)) (3*K-1) (K+2) = window (train K as) (K-1) (K+2) := by
    rw [skip_run K K _ _ _ (by omega),show 3*K-1-(K+K) = K-1 by omega]
  have second (a b : ℕ) (hab : a+b=2*K+1) (as : List ℕ) :
      window (train K (K :: a :: b :: as)) (7*K) (K+2) = window (train K as) (K-1) (K+2) := by
    rw [skip_run K K _ _ _ (by omega),skip_run K a _ _ _ (by omega),
      skip_run K b _ _ _ (by omega),show 7*K-(K+K)-(K+a)-(K+b)=K-1 by omega]
  simp only [testWindows,familyP,familyQ,familyR,pRuns,qRuns,rRuns,ite_true,
    Nat.one_ne_zero,ite_false,first,second K (K+1) (by omega),second (K+1) K (by omega),
    take_blockU K hK,take_blockV K hK,true_and]

theorem one_c (K : ℕ) : literalStarts (blockV K) [Base.C] = [0] := by
  have h : ∀ p ∈ (List.range (K+1)).map Nat.succ, ¬«prefix» [Base.C] ((blockV K).drop p) = true := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    rw [prefix_iff_take]
    have hi := List.mem_range.mp hq
    simp [blockV, List.drop_replicate,List.take_replicate,
      show min 1 (K+1-q) = 1 by omega]
  rw [literalStarts, show (blockV K).length=K+1+1 by simp [blockV],List.range_succ_eq_map,
    List.filter_cons,List.filter_eq_nil_iff.mpr h]
  simp [blockV,«prefix»]

/-- `prop:contrast` The local C features distinguish the blocks. -/
theorem local_contrast (K : ℕ) (hK : 1 ≤ K) :
    feature (blockU K) [Base.C] = ((K:ℝ),0) ∧ feature (blockV K) [Base.C] = (0,0) := by
  have hc : returnHistogram (blockU K) [Base.C] = ({K} : Multiset ℕ) := by
    have ht : blockU K = train 1 [K] := by simp [blockU,train]
    rw [ht,← List.replicate_one (a := Base.C),
      histogram_c 1 1 [K] (by decide) le_rfl (by simpa using hK)]
    simp [formulaC]
  have hu : literalReturns (blockU K) [Base.C] = [K] :=
    List.perm_singleton.mp (Quotient.exact hc)
  have hv : literalReturns (blockV K) [Base.C] = [] := by
    simp [-Base.C,literalReturns, one_c, greedyFrom, returnGaps]
  simp [-Base.C,feature,hu,hv,mean,variance,moments,pow_two]

/-- `prop:contrast` Any panel containing C gives the required squared separation. -/
theorem panel_gap (K : ℕ) (hK : 1 ≤ K) (panel : Finset DNA) (hc : [Base.C] ∈ panel) :
    (K:ℝ)^2 ≤ discrepancy panel (blockU K) (blockV K) := by
  have nonneg (w : DNA) (_ : w ∈ panel) : 0 ≤ component (blockU K) (blockV K) w :=
    add_nonneg (sq_nonneg _) (sq_nonneg _)
  have he : component (blockU K) (blockV K) [Base.C] = (K:ℝ)^2 := by
    obtain ⟨hu,hv⟩ := local_contrast K hK
    simp [-Base.C,component,hu,hv]
  exact he ▸ single_le_sum nonneg hc

end RTDMosaic
