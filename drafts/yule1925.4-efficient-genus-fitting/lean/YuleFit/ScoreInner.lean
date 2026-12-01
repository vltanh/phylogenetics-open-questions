module
public import YuleFit.ScoreEnvelopes
@[expose] public noncomputable section
namespace YuleFit

/-- An explicit polynomial envelope; every use for scores and summaries is proved from the model. -/
def LinearGrowth (f : ℕ → ℝ) : Prop := ∃ C : ℝ,0≤C ∧ ∀ k : ℕ,‖f k‖≤C*(k+1:ℝ)

def modelInner (a θ : ℝ) (f g : ℕ → ℝ) := ∑' k,prob a θ k*f k*g k

lemma growth_const (c : ℝ) : LinearGrowth (fun _ : ℕ => c) := by
  refine ⟨‖c‖,norm_nonneg _,fun k => ?_⟩
  nlinarith [mul_nonneg (norm_nonneg c) (Nat.cast_nonneg (α := ℝ) k)]

lemma growth_add {f g : ℕ → ℝ} (hf : LinearGrowth f) (hg : LinearGrowth g) :
    LinearGrowth (fun k => f k+g k) := by
  obtain ⟨C,hC,bC⟩ := hf
  obtain ⟨D,hD,bD⟩ := hg
  refine ⟨C+D,add_nonneg hC hD,fun k => ?_⟩
  calc ‖f k+g k‖ ≤ ‖f k‖+‖g k‖ := norm_add_le _ _
       _ ≤ C*(k+1:ℝ)+D*(k+1:ℝ) := add_le_add (bC k) (bD k)
       _ = (C+D)*(k+1:ℝ) := by ring

lemma growth_mul_const {f : ℕ → ℝ} (hf : LinearGrowth f) (c : ℝ) :
    LinearGrowth (fun k => c*f k) := by
  obtain ⟨C,hC,bC⟩ := hf
  refine ⟨‖c‖*C,mul_nonneg (norm_nonneg _) hC,fun k => ?_⟩
  rw [norm_mul]
  calc ‖c‖*‖f k‖ ≤ ‖c‖*(C*(k+1:ℝ)) := mul_le_mul_of_nonneg_left (bC k) (norm_nonneg _)
       _ = (‖c‖*C)*(k+1:ℝ) := by ring

lemma growth_sub {f g : ℕ → ℝ} (hf : LinearGrowth f) (hg : LinearGrowth g) :
    LinearGrowth (fun k => f k-g k) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using growth_add hf (growth_mul_const hg (-1))

lemma model_product_summable (a θ : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ)
    {f g : ℕ → ℝ} (hf : LinearGrowth f) (hg : LinearGrowth g) :
    Summable (fun k => prob a θ k*f k*g k) := by
  obtain ⟨P,hP,bP⟩ := prob_envelope a θ ha hb hθ
  obtain ⟨C,hC,bC⟩ := hf
  obtain ⟨D,hD,bD⟩ := hg
  apply Summable.of_norm_bounded ((geometric_polynomial_summable a ha hb).mul_left (P*C*D))
  intro k
  calc ‖prob a θ k*f k*g k‖ = ‖prob a θ k‖*‖f k‖*‖g k‖ := by simp only [norm_mul]
       _ ≤ (P*(1-a)^k)*(C*(k+1:ℝ))*(D*(k+1:ℝ)) := by
         gcongr
         · exact bP k
         · exact bC k
         · exact bD k
       _ = (P*C*D)*((k+1:ℝ)^2*(1-a)^k) := by ring

lemma model_inner_symm (a θ : ℝ) (f g : ℕ → ℝ) : modelInner a θ f g=modelInner a θ g f := by
  apply tsum_congr
  intro k
  ring

lemma model_inner_add_left (a θ : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ)
    {f g h : ℕ → ℝ} (hf : LinearGrowth f) (hg : LinearGrowth g) (hh : LinearGrowth h) :
    modelInner a θ (fun k => f k+g k) h=modelInner a θ f h+modelInner a θ g h := by
  unfold modelInner
  simp_rw [mul_add,add_mul]
  exact (model_product_summable a θ ha hb hθ hf hh).tsum_add
    (model_product_summable a θ ha hb hθ hg hh)

lemma model_inner_mul_left (a θ c : ℝ) (f g : ℕ → ℝ) :
    modelInner a θ (fun k => c*f k) g=c*modelInner a θ f g := by
  unfold modelInner
  calc (∑' k,prob a θ k*(c*f k)*g k) = ∑' k,c*(prob a θ k*f k*g k) := by
         apply tsum_congr
         intro k
         ring
       _ = c*(∑' k,prob a θ k*f k*g k) := tsum_mul_left


lemma model_inner_add_right (a θ : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ)
    {f g h : ℕ → ℝ} (hf : LinearGrowth f) (hg : LinearGrowth g) (hh : LinearGrowth h) :
    modelInner a θ f (fun k => g k+h k)=modelInner a θ f g+modelInner a θ f h := by
  rw [model_inner_symm,model_inner_add_left a θ ha hb hθ hg hh hf,
    model_inner_symm a θ g f,model_inner_symm a θ h f]

lemma model_inner_mul_right (a θ c : ℝ) (f g : ℕ → ℝ) :
    modelInner a θ f (fun k => c*g k)=c*modelInner a θ f g := by
  rw [model_inner_symm,model_inner_mul_left,model_inner_symm a θ g f]

lemma model_inner_two_left (a θ : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ)
    {f g h : ℕ → ℝ} (hf : LinearGrowth f) (hg : LinearGrowth g) (hh : LinearGrowth h) (c d : ℝ) :
    modelInner a θ (fun k => c*f k+d*g k) h=c*modelInner a θ f h+d*modelInner a θ g h := by
  rw [model_inner_add_left a θ ha hb hθ (growth_mul_const hf c) (growth_mul_const hg d) hh,
    model_inner_mul_left,model_inner_mul_left]

lemma model_inner_two_right (a θ : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ)
    {f g h : ℕ → ℝ} (hf : LinearGrowth f) (hg : LinearGrowth g) (hh : LinearGrowth h) (c d : ℝ) :
    modelInner a θ f (fun k => c*g k+d*h k)=c*modelInner a θ f g+d*modelInner a θ f h := by
  rw [model_inner_symm,model_inner_two_left a θ ha hb hθ hg hh hf c d,
    model_inner_symm a θ g f,model_inner_symm a θ h f]

lemma model_inner_self_positive (a θ : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ)
    {f : ℕ → ℝ} (hf : LinearGrowth f) (witness : ∃ j,f j≠0) : 0 < modelInner a θ f f := by
  obtain ⟨j,hj⟩ := witness
  have term : 0<prob a θ j*f j*f j := by
    nlinarith [mul_pos (prob_positive_core a θ ha hb hθ j) (sq_pos_of_ne_zero hj)]
  exact term.trans_le ((model_product_summable a θ ha hb hθ hf hf).le_tsum j fun k _ =>
    by nlinarith [mul_nonneg (prob_positive_core a θ ha hb hθ k).le (sq_nonneg (f k))])


lemma model_inner_sub_left (a θ : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ)
    {f g h : ℕ → ℝ} (hf : LinearGrowth f) (hg : LinearGrowth g) (hh : LinearGrowth h) :
    modelInner a θ (fun k => f k-g k) h=modelInner a θ f h-modelInner a θ g h := by
  simpa only [one_mul,neg_one_mul,sub_eq_add_neg] using
    model_inner_two_left a θ ha hb hθ hf hg hh 1 (-1)

lemma model_inner_sub_right (a θ : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ)
    {f g h : ℕ → ℝ} (hf : LinearGrowth f) (hg : LinearGrowth g) (hh : LinearGrowth h) :
    modelInner a θ f (fun k => g k-h k)=modelInner a θ f g-modelInner a θ f h := by
  rw [model_inner_symm,model_inner_sub_left a θ ha hb hθ hg hh hf,
    model_inner_symm a θ g f,model_inner_symm a θ h f]

end YuleFit
