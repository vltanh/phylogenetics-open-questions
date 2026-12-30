module

public import InheritanceMoments.Substitution
public import InheritanceMoments.Mixture

@[expose] public section
namespace InheritanceMoments

noncomputable section

open MeasureTheory ProbabilityTheory

theorem branch_at_mode {J B S : Type*}
    [Fintype J] [DecidableEq J] [Fintype B] [DecidableEq B]
    (M : Population J B S) (s : S) (u : ℝ) (v : ArrayDNA J) (k : J → DNA) :
    transform (branch (M.index s) (M.hazard s) M.decay u v) k =
      Real.exp (-(atMode M k).loss s*u) * transform v k :=
  branch_transform _ _ _ _ _ _

theorem positive_root {J B S : Type*} [Fintype J] [Fintype B] [DecidableEq B]
    (M : Population J B S) (hd : 0 ≤ M.decay)
    (hr : ∀ s, ¬(M.jumps s).isEmpty → 0 < M.hazard s) :
    positiveRoot M := by
  intro k s hn
  exact add_pos_of_pos_of_nonneg (hr s hn) (mul_nonneg hd
    (Finset.sum_nonneg fun i _ => by unfold active; split <;> norm_num))

theorem root_transform {J B S : Type*}
    [Fintype J] [DecidableEq J] [Fintype B] [DecidableEq B]
    (M : Population J B S) (h : positiveRoot M) (n : ℕ) (s : S) (k : J → DNA) :
    transform (rootDNA M n s) k = rootMode M k n s := by
  induction n generalizing s k with
  | zero => rw [rootDNA,rootMode,ancestral_transform]
  | succ n ih =>
    rw [rootDNA,rootMode]
    split
    · exact ancestral_transform _ _
    next hn =>
      let F := fun (e : ℝ × S) (u : ℝ) =>
        branch (M.index s) (M.hazard s) M.decay u (rootDNA M n e.2)
      rw [transform_list k (M.jumps s) Prod.fst
        (fun e y => ∫ u in Set.Ioi (0:ℝ), F e u y)]
      congr 1
      apply List.map_congr_left
      intro e _
      have hi (l : J → DNA) :
          Integrable (fun u => transform (F e u) l) (volume.restrict (Set.Ioi 0)) := by
        unfold F
        simp_rw [branch_at_mode]
        exact (integrableOn_exp_mul_Ioi (neg_neg_of_pos (h l s hn)) 0).mul_const _
      rw [transform_integral (F e) _ hi]
      unfold F
      simp_rw [branch_at_mode, ih]
      rw [← integral_const_mul]
      simp_rw [mul_left_comm e.1 (Real.exp _)]
      exact root_mode (h k s hn) _ _

theorem merger_continuous {S : Type*} (E : Epoch S) (h : descending E) (n : ℕ) (s : S) :
    Continuous (firstMerger E n s) := by
  rw [← funext (spectrum_exact E h n s)]
  exact evaluate_continuous _

theorem epoch_transform {J B S : Type*}
    [Fintype J] [DecidableEq J] [Fintype B] [DecidableEq B]
    (M : Population J B S) (h : ∀ k, descending (atMode M k)) (v : S → ArrayDNA J)
    (n : ℕ) (s : S) (t : ℝ) (k : J → DNA) :
    transform (epochDNA M v n s t) k =
      firstMerger {atMode M k with boundary := fun a => transform (v a) k} n s t := by
  induction n generalizing s t k with
  | zero => rw [epochDNA,branch_at_mode,firstMerger, mul_comm]
  | succ n ih =>
    let F := fun (e : ℝ × S) (u : ℝ) =>
      branch (M.index s) (M.hazard s) M.decay u (epochDNA M v n e.2 (t-u))
    rw [epochDNA,transform_add k (branch _ _ _ _ _),branch_at_mode,
        transform_list k (M.jumps s) Prod.fst (fun e y => ∫ u in (0:ℝ)..t, F e u y),
        firstMerger]
    congr 1
    · exact mul_comm _ _
    · congr 1
      apply List.map_congr_left
      intro e _
      have hc (l : J → DNA) : Continuous (fun u => transform (F e u) l) := by
        unfold F
        simp_rw [branch_at_mode, ih]
        exact (show Continuous (fun u => Real.exp (-(atMode M l).loss s*u))
          by fun_prop).mul ((merger_continuous
            {atMode M l with boundary := fun a => transform (v a) l} (h l) n e.2).comp
            (show Continuous (fun x => t-x) by fun_prop))
      rw [transform_interval (F e) hc]
      unfold F
      simp_rw [branch_at_mode, ih]
      rfl

theorem stage_transform {I J B S : Type*}
    [Fintype I] [Fintype J] [DecidableEq J] [Fintype B] [DecidableEq B]
    (p : I → unitInterval) (g : Stage I J B S) (h : regularStage g)
    (v : S → ArrayDNA J) (s : S) (k : J → DNA) :
    transform (onDNA p g v s) k =
      act p (onMode k g) (fun a => transform (v a) k) s := by
  cases g with
  | elapsed M n t =>
    rw [onDNA,onMode,epoch_transform M h,time_action p _ (h k)]
  | pulse choices =>
    rw [onDNA,onMode,route_action]
    exact transform_list k (choices s) (fun e => monomial e.1 e.2.1 p) (fun e => v e.2.2)

theorem population_transform {I J B S : Type*}
    [Fintype I] [Fintype J] [DecidableEq J] [Fintype B] [DecidableEq B]
    (p : I → unitInterval) (ls : List (Stage I J B S)) (hl : ∀ g ∈ ls, regularStage g)
    (M : Population J B S) (hr : positiveRoot M) (n : ℕ) (s : S) (k : J → DNA) :
    transform (ls.foldr (onDNA p) (rootDNA M n) s) k =
      runLayers p (ls.map (onMode k)) (rootMode M k n) s := by
  induction ls generalizing s with
  | nil => exact root_transform M hr n s k
  | cons g ls ih =>
    have ht : ∀ a ∈ ls, regularStage a := fun a ha => hl a (List.mem_cons_of_mem g ha)
    rw [List.foldr_cons, stage_transform _ _ (hl g List.mem_cons_self)]
    simp_rw [ih ht]
    rfl

/-- The direct nucleotide recursion and its compiled exponential evaluation
give identical likelihoods and posterior numerators. -/
theorem msci_nucleotides {C I J B S : Type*}
    [Fintype C] [Fintype I] [Fintype J] [DecidableEq J] [Fintype B] [DecidableEq B]
    {w : C → ℝ} (hw : ∀ c, 0 ≤ w c) (ht : ∑ c, w c = 1) (μ : C → I → Law)
    (ls : List (Stage I J B S)) (hl : ∀ g ∈ ls, regularStage g)
    (M : Population J B S) (hr : positiveRoot M) (n : ℕ) (s : S) (y : J → DNA)
    (j : I → ℕ) :
    (∫ p, ls.foldr (onDNA p) (rootDNA M n) s y * monomial j 0 p ∂mixture w μ) =
      (∑ k, ((compileLayers (ls.map (onMode k)) (rootMode M k n) s).map
        (meanAtom w μ j)).sum * pattern k y) / 4 ^ Fintype.card J := by
  exact msci_dna hw ht μ (fun k => ls.map (onMode k)) (fun k => rootMode M k n) s
    (fun p => ls.foldr (onDNA p) (rootDNA M n) s)
    (fun p k => population_transform p ls hl M hr n s k) y j

end

end InheritanceMoments
