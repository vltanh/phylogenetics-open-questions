module

public import RTDMosaic.Uniform
public import RTDMosaic.Fragments
public import RTDMosaic.Detector

@[expose] public section

noncomputable section
open Finset

namespace RTDMosaic

theorem shifted_block (K k : ℕ) (h : k ≤ K) (b : Bool) (as : List ℕ) :
    window (train K ((K+b.toNat) :: as)) (K-k) (K+2*k) = scaleTemplate K k b := by
  rw [window,scaleTemplate,train_cons,train_cons,train_nil,
    List.drop_append_of_le_length (by simp),List.drop_replicate,
    show K-(K-k) = k by omega]
  have hl : (train K as).take (K+2*k-k-(K+b.toNat)) =
      List.replicate (K+2*k-k-(K+b.toNat)) Base.C := by
    simpa only [window,List.drop_zero] using
      window_prefix_C K (K+2*k-k-(K+b.toNat)) as (by omega)
  simp only [List.take_append,List.length_replicate,hl]
  simp only [List.take_replicate,min_eq_left (show K+2*k-k-(K+b.toNat) ≤ k by omega)]

theorem scale_run (K k : ℕ) (h : k ≤ K) (x : List Bool) (i : ℕ) (hi : i < x.length) :
    window (train K (x.flatMap (runPair K) ++ [K])) (K-k+i*(4*K+1)) (K+2*k) =
      scaleTemplate K k x[i] := by
  induction x generalizing i with
  | nil => simp at hi
  | cons b bs ih =>
    cases i with
    | zero =>
      have h₀ (as : List ℕ) : window (train K (K :: as)) (K-k) (K+2*k) =
          scaleTemplate K k false := shifted_block K k h false as
      have h₁ (as : List ℕ) : window (train K ((K+1) :: as)) (K-k) (K+2*k) =
          scaleTemplate K k true := shifted_block K k h true as
      cases b <;> simp [runPair,h₀,h₁]
    | succ i =>
      have skip (a c : ℕ) (hac : a+c=2*K+1) (as : List ℕ) :
          window (train K (a :: c :: as)) (K-k+i.succ*(4*K+1)) (K+2*k) =
            window (train K as) (K-k+i*(4*K+1)) (K+2*k) := by
        rw [Nat.succ_mul,skip_run K a _ _ _ (by omega),skip_run K c _ _ _ (by omega)]
        congr 1
        omega
      have hi' : i < bs.length := by simpa using hi
      cases b <;> simp [runPair,skip K (K+1) (by omega),skip (K+1) K (by omega),ih i hi']

/-- `thm:scale` A shift determined by word length gives the prescribed larger template at every position. -/
theorem scale_windows (K k : ℕ) (h : k ≤ K) (n : ℕ) (z : ℕ → Bool) (i : ℕ) (hi : i ≤ n) :
    scaleWindow K k (encode K n z) i = scaleTemplate K k (z i) := by
  rw [scaleWindow,encode,code,skip_run K K _ _ _ (by omega),
    show 3*K-k+i*(4*K+1)-(K+K) = K-k+i*(4*K+1) by omega,
    scale_run K k h _ _ (by simp;omega),List.getElem_ofFn]

/-- `thm:scale` The repeated C word of length k has mean K on one template and zero on the other. -/
theorem scale_contrast (K k : ℕ) (hk : 0 < k) (h : k ≤ K) :
    feature (scaleTemplate K k false) (List.replicate k Base.C) = ((K:ℝ),0) ∧
    feature (scaleTemplate K k true) (List.replicate k Base.C) = (0,0) := by
  have he : scaleTemplate K k false = train k [K] := by
    simp only [scaleTemplate,Bool.toNat_false,Nat.add_zero]
    exact List.take_of_length_le (by simp [train];omega)
  have hc : returnHistogram (train k [K]) (List.replicate k Base.C) = ({K} : Multiset ℕ) := by
    rw [histogram_c k k [K] hk le_rfl (by simpa using h)]
    simp [formulaC,Nat.div_self hk]
  have hu : literalReturns (train k [K]) (List.replicate k Base.C) = [K] :=
    List.perm_singleton.mp (Quotient.exact hc)
  have hw : List.replicate k Base.C ≠ [] := by simpa using hk.ne'
  have hv : literalStarts (scaleTemplate K k true) (List.replicate k Base.C) = [0] := by
    rw [scaleTemplate,Bool.toNat_true,literal_starts_take _ _ hw,starts_c_cons k (K+1) k [] hk
      le_rfl (by omega),starts_c_nil k k hk le_rfl]
    simp [interval,offset,show k ≤ K+2*k by omega,show ¬k+(K+1)+k ≤ K+2*k by omega]
  have hy : literalReturns (scaleTemplate K k true) (List.replicate k Base.C) = [] := by
    rw [literalReturns,ite_eq_right hw,hv]
    simp [greedyFrom,returnGaps]
  rw [he,feature,hu,feature,hy]
  simp [mean,variance,moments,pow_two]

/-- `thm:scale` A panel containing that word gives margin K squared with no deficit. -/
theorem scale_margin (K k : ℕ) (hk : 0 < k) (h : k ≤ K) (g : ℝ → ℝ)
    (panel : Finset DNA) (hc : List.replicate k Base.C ∈ panel) (n : ℕ) (z : ℕ → Bool) :
    Advantage (scaleLoss K k g panel (encode K n z)) n z ((K:ℝ)^2) 0 := by
  refine ⟨fun _ => 0,fun _ _ => le_rfl,by simp,?_⟩
  intro i hi a ha
  have self (s : DNA) : transformed g panel s s = 0 := by simp [transformed]
  rw [scaleLoss,scaleLoss,scale_windows K k h n z i hi,self,zero_add,add_zero,transformed]
  let w := List.replicate k Base.C
  let term (u : DNA) : ℝ :=
    ((feature (scaleTemplate K k (z i)) u).1 - (feature (scaleTemplate K k a) u).1)^2 +
    (g (feature (scaleTemplate K k (z i)) u).2 - g (feature (scaleTemplate K k a) u).2)^2
  have he : term w = (K:ℝ)^2 := by
    obtain ⟨hu,hv⟩ := scale_contrast K k hk h
    unfold term w
    cases hz : z i <;> cases a <;> simp [-Base.C,hz,hu,hv] at ha ⊢
  exact he ▸ single_le_sum (f := term) (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) hc

/-- `thm:scale` The local score recovers the labels and tests for a jump for any transformed variance coordinate. -/
theorem scale_detector (K k : ℕ) (hk : 0 < k) (h : k ≤ K) (g : ℝ → ℝ)
    (panel : Finset DNA) (hc : List.replicate k Base.C ∈ panel)
    (τ : ℝ) (hτ : 0 ≤ τ) (hgap : 2*τ < (K:ℝ)^2) (n : ℕ) (z : ℕ → Bool) :
    let c := scaleLoss K k g panel (encode K n z)
    (∀ y, objective c τ n y = best (bellman c τ n) → ∀ i ≤ n, y i = z i) ∧
    (0 < gain c τ n ↔ (switches n z).Nonempty) := by
  let c := scaleLoss K k g panel (encode K n z)
  have hf (y : ℕ → Bool) (hy : objective c τ n y = best (bellman c τ n)) :
      ∀ i ≤ n, y i = z i :=
    dense_exact c τ hτ n z _ 0 0 (scale_margin K k hk h g panel hc n z) y
      (by rw [hy,add_zero]) hgap (by linarith)
  exact ⟨hf,exact_signal c τ hτ n z hf⟩

/-- `cor:scaleRank` A changing test history against constant calibration histories has upper rank one. -/
theorem scale_rank {I : Type*} [Fintype I] [DecidableEq I] (i : I)
    (K k : ℕ) (hk : 0 < k) (h : k ≤ K) (g : ℝ → ℝ)
    (panel : Finset DNA) (hc : List.replicate k Base.C ∈ panel)
    (τ : ℝ) (hτ : 0 ≤ τ) (hgap : 2*τ < (K:ℝ)^2) (n : ℕ) (z : I → ℕ → Bool)
    (hpure : ∀ j, j ≠ i → ¬(switches n (z j)).Nonempty) (htest : (switches n (z i)).Nonempty) :
    upperRank (fun j => gain (scaleLoss K k g panel (encode K n (z j))) τ n) i = 1 := by
  have sig (j : I) := (scale_detector K k hk h g panel hc τ hτ hgap n (z j)).2
  have hi := (sig i).mpr htest
  rw [rank_exceeds,exceeds,filter_eq_empty_iff.mpr,card_empty]
  intro j hj hle
  exact hpure j (mem_erase.mp hj).1 ((sig j).mp (hi.trans_le hle))

end RTDMosaic
