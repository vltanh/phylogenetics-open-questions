module

public import RateMoment.Padding
public import Mathlib.LinearAlgebra.Isomorphisms

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace RateMoment

theorem block_add {ι κ : Type} [Fintype ι] [Fintype κ]
    (w r : ι → ℝ) (q y : κ → ℝ) (c : ℝ) (h : ℝ → ℝ) :
    average (Sum.elim w (fun b => c * q b)) (Sum.elim r y) h =
      average w r h + c * average q y h := by
  simp [average,Fintype.sum_sum_type,mul_assoc,Finset.mul_sum]

theorem fixed_annihilator {d : ℕ} {h : ℝ → ℝ} (ha : annihilates d h)
    {ι : Type} [Fintype ι] (w r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (hm : ∀ k ≤ d, moment w r k = 0) (h4 : laplace w r 4 = 0) :
    average w r h = 0 := by
  let v : Fin 5 → ℝ := ![4,6,12,10,8]
  let q := contrastWeight d (1/2) v 4
  let y : (Axes d (Fin 5) → Bool) → ℝ := gridRate (1/2)
  have hδ : 0 < (1/2 : ℝ) := by norm_num
  have hy (i : Axes d (Fin 5) → Bool) : 0 < y i :=
    lt_of_lt_of_le (by norm_num) (grid_bounds hδ i).1
  have hq (k : ℕ) (hk : k ≤ d) : moment q y k = 0 := signed_moment _ _ _ hk
  have hv : ∀ i, 0 < v i := by intro i; fin_cases i <;> norm_num [v]
  have hi : Function.Injective v := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [v]
  have h8 : laplace q y 8 ≠ 0 := response_nonzero d hδ v hv hi 4
  have hz (j : Fin 4) : laplace q y (nodes 6 j) = 0 := by
    have hh : nodes 6 j = v j.castSucc := by fin_cases j <;> norm_num [nodes,v]
    rw [hh]
    exact response_off d hδ v (show j.castSucc ≠ 4 by fin_cases j <;> decide)
  have hf := ha q y 6 (by norm_num) hy hq hz
  let c := -laplace w r 8 / laplace q y 8
  let W := Sum.elim w (fun b => c * q b)
  let R := Sum.elim r y
  have hr' : ∀ i, 0 < R i := by
    rintro (i|i)
    · exact hr i
    · exact hy i
  have hm' (k : ℕ) (hk : k ≤ d) : moment W R k = 0 := by
    change average (Sum.elim w _) (Sum.elim r y) _ = 0
    rw [block_add]
    change moment w r k + c * moment q y k = 0
    rw [hm k hk,hq k hk,mul_zero,add_zero]
  have h4' : laplace W R 4 = 0 := by
    have hz4 : laplace q y 4 = 0 := hz 0
    unfold laplace W R
    rw [block_add]
    change laplace w r 4 + c * laplace q y 4 = 0
    rw [h4,hz4,mul_zero,add_zero]
  have h8' : laplace W R 8 = 0 := by
    unfold laplace W R
    rw [block_add]
    change laplace w r 8 + c * laplace q y 8 = 0
    unfold c
    rw [div_mul_cancel₀ _ h8, add_neg_cancel]
  have ht (j : Fin 4) : laplace W R (nodes 4 j) = 0 := by
    fin_cases j <;> norm_num [nodes] <;> first | exact h4' | exact h8'
  have hh := ha W R 4 (by norm_num) hr' hm' ht
  unfold W R at hh
  rwa [block_add,hf,mul_zero,add_zero] at hh

theorem factor_finite_sums {X E : Type} [AddCommGroup E] [Module ℝ E]
    (f : X → E) (g : X → ℝ)
    (h : ∀ {ι : Type} [Fintype ι] (w : ι → ℝ) (x : ι → X),
      (∑ i, w i • f (x i)) = 0 → ∑ i, w i * g (x i) = 0) :
    ∃ L : E →ₗ[ℝ] ℝ, ∀ x, g x = L (f x) := by
  let F := Finsupp.linearCombination ℝ f
  let G := Finsupp.linearCombination ℝ g
  have hker : F.ker ≤ G.ker := by
    intro z hz
    rw [LinearMap.mem_ker] at hz ⊢
    simp only [F,G,Finsupp.linearCombination_apply,Finsupp.sum,smul_eq_mul] at hz ⊢
    rw [← Finset.sum_attach] at hz ⊢
    exact h (fun i : z.support => z i.val) (fun i => i.val) hz
  let K := (F.ker.liftQ G hker).comp F.quotKerEquivRange.symm.toLinearMap
  obtain ⟨L,hL⟩ := LinearMap.exists_extend K
  have he (z : X →₀ ℝ) : L (F z) = G z := by
    have hmem : F z ∈ F.range := ⟨z,rfl⟩
    have he' := LinearMap.congr_fun hL ⟨F z,hmem⟩
    change L (F z) = F.ker.liftQ G hker (F.quotKerEquivRange.symm ⟨F z,hmem⟩) at he'
    rw [LinearMap.quotKerEquivRange_symm_apply_image] at he'
    exact he'
  refine ⟨L,fun x => ?_⟩
  simpa [F,G] using (he (Finsupp.single x 1)).symm

theorem represented_of_annihilates {d : ℕ} {h : ℝ → ℝ} (ha : annihilates d h) :
    represented d h := by
  let f (x : {x : ℝ // 0 < x}) := probes d x.val
  let g (x : {x : ℝ // 0 < x}) := h x.val
  have hz {ι : Type} [Fintype ι] (w : ι → ℝ) (x : ι → {x : ℝ // 0 < x})
      (hw : (∑ i, w i • f (x i)) = 0) : ∑ i, w i * g (x i) = 0 := by
    apply fixed_annihilator ha w (fun i => (x i).val) (fun i => (x i).property)
    · intro k hk
      have hh := congrFun (congrArg Prod.fst hw) ⟨k,by omega⟩
      simpa [moment,average,f,probes,Prod.fst_sum,Finset.sum_apply] using hh
    · simpa [laplace,average,f,probes,Prod.snd_sum] using congrArg Prod.snd hw
  obtain ⟨L,hL⟩ := factor_finite_sums f g hz
  exact ⟨L,fun x hx => hL ⟨x,hx⟩⟩

end RateMoment
