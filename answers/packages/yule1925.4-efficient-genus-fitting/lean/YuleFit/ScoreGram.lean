module
public import YuleFit.ScoreInner
@[expose] public noncomputable section
namespace YuleFit
open scoped BigOperators
open Matrix

def rowLinear (f : ℕ → Vec) (v : Vec) (k : ℕ) := v 0*f k 0+v 1*f k 1

def modelGram (a θ : ℝ) (f : ℕ → Vec) : Mat := fun i j =>
  modelInner a θ (fun k => f k i) (fun k => f k j)

lemma row_linear_growth (f : ℕ → Vec) (hf : ∀ i,LinearGrowth (fun k => f k i)) (v : Vec) :
    LinearGrowth (rowLinear f v) :=
  growth_add (growth_mul_const (hf 0) (v 0)) (growth_mul_const (hf 1) (v 1))

lemma model_gram_hermitian (a θ : ℝ) (f : ℕ → Vec) : (modelGram a θ f).IsHermitian := by
  ext i j
  simpa only [Matrix.conjTranspose_apply,star_trivial,modelGram] using
    model_inner_symm a θ (fun k => f k j) (fun k => f k i)

lemma model_gram_quadratic (a θ : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ)
    (f : ℕ → Vec) (hf : ∀ i,LinearGrowth (fun k => f k i)) (v : Vec) :
    star v ⬝ᵥ ((modelGram a θ f) *ᵥ v)=modelInner a θ (rowLinear f v) (rowLinear f v) := by
  rw [show rowLinear f v=(fun k => v 0*f k 0+v 1*f k 1) from rfl,
    model_inner_two_left a θ ha hb hθ (hf 0) (hf 1) (show LinearGrowth (fun k => v 0*f k 0+v 1*f k 1) from row_linear_growth f hf v) (v 0) (v 1),
    model_inner_two_right a θ ha hb hθ (hf 0) (hf 0) (hf 1),
    model_inner_two_right a θ ha hb hθ (hf 1) (hf 0) (hf 1)]
  simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two,star_trivial,modelGram]
  ring

lemma model_gram_posDef (a θ : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ)
    (f : ℕ → Vec) (hf : ∀ i,LinearGrowth (fun k => f k i))
    (positive : ∀ v : Vec,v≠0 → 0 < modelInner a θ (rowLinear f v) (rowLinear f v)) :
    (modelGram a θ f).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos (model_gram_hermitian a θ f)
  intro v hv
  rw [model_gram_quadratic a θ ha hb hθ f hf v]
  exact positive v hv

end YuleFit
