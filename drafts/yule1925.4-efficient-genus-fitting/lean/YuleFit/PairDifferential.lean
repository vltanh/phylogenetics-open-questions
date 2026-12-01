module
public import YuleFit.Defs
@[expose] public noncomputable section
namespace YuleFit

lemma fderiv_pair_axes {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : ℝ × ℝ → G) (q : ℝ × ℝ) (A B : G)
    (hf : DifferentiableAt ℝ f q) (hA : HasDerivAt (fun x => f (x,q.2)) A q.1)
    (hB : HasDerivAt (fun x => f (q.1,x)) B q.2) :
    (fderiv ℝ f q) (1,0)=A ∧ (fderiv ℝ f q) (0,1)=B := by
  have d := hf.hasFDerivAt
  constructor
  · have path := d.comp_hasDerivAt (f := fun x => (x,q.2)) q.1
      (by simpa only [id_eq] using (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))
    exact path.unique hA
  · have path := d.comp_hasDerivAt (f := fun x => (q.1,x)) q.2
      (by simpa only [id_eq] using (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))
    exact path.unique hB

lemma pair_clm_apply {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : (ℝ × ℝ) →L[ℝ] G) (v : ℝ × ℝ) : L v=v.1 • L (1,0)+v.2 • L (0,1) := by
  have decomp : v=v.1 • ((1:ℝ),0)+v.2 • ((0:ℝ),1) := by ext <;> simp
  conv_lhs => rw [decomp,map_add,map_smul,map_smul]

lemma pair_clm_norm_le {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : (ℝ × ℝ) →L[ℝ] G) : ‖L‖≤‖L (1,0)‖+‖L (0,1)‖ := by
  apply L.opNorm_le_bound (add_nonneg (norm_nonneg _) (norm_nonneg _))
  intro v
  rw [pair_clm_apply]
  calc
    _ ≤ ‖v.1 • L (1,0)‖+‖v.2 • L (0,1)‖ := norm_add_le _ _
    _ = ‖v.1‖*‖L (1,0)‖+‖v.2‖*‖L (0,1)‖ := by rw [norm_smul,norm_smul]
    _ ≤ ‖v‖*‖L (1,0)‖+‖v‖*‖L (0,1)‖ :=
      add_le_add (mul_le_mul_of_nonneg_right (norm_fst_le v) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (norm_snd_le v) (norm_nonneg _))
    _ = _ := by ring

lemma fderiv_clm_const_apply {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : (ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] G) (q v w : ℝ × ℝ)
    (hf : DifferentiableAt ℝ f q) :
    (fderiv ℝ (fun x => f x v) q) w=((fderiv ℝ f q) w) v := by
  rw [fderiv_clm_apply hf (show DifferentiableAt ℝ (fun _ : ℝ × ℝ => v) q by fun_prop)]
  simp

lemma fderiv_bilinear_const_apply {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : (ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] G) (q v w z : ℝ × ℝ)
    (hf : DifferentiableAt ℝ f q) :
    (fderiv ℝ (fun x => f x v w) q) z=(((fderiv ℝ f q) z) v) w := by
  have inner : DifferentiableAt ℝ (fun x => f x v) q := hf.clm_apply (by fun_prop)
  rw [fderiv_clm_const_apply _ q w z inner]
  exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] G => L w) (fderiv_clm_const_apply f q v z hf)

end YuleFit
