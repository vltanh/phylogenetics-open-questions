module
public import YuleFit.ScoreGram
@[expose] public noncomputable section
namespace YuleFit
open scoped BigOperators
open Matrix

def modelCross (a θ : ℝ) (f g : ℕ → Vec) : Mat := fun i j =>
  modelInner a θ (fun k => f k i) (fun k => g k j)

def rowMap (L : Mat) (f : ℕ → Vec) (k : ℕ) : Vec := L *ᵥ (f k)
def rowSubtract (f g : ℕ → Vec) (k : ℕ) : Vec := f k-g k

lemma row_map_growth (L : Mat) (f : ℕ → Vec) (hf : ∀ i,LinearGrowth (fun k => f k i)) (i : Fin 2) :
    LinearGrowth (fun k => rowMap L f k i) := by
  change LinearGrowth (fun k => ∑ j : Fin 2,L i j*f k j)
  simp only [Fin.sum_univ_two]
  exact growth_add (growth_mul_const (hf 0) (L i 0)) (growth_mul_const (hf 1) (L i 1))

lemma row_subtract_growth (f g : ℕ → Vec) (hf : ∀ i,LinearGrowth (fun k => f k i))
    (hg : ∀ i,LinearGrowth (fun k => g k i)) (i : Fin 2) :
    LinearGrowth (fun k => rowSubtract f g k i) := growth_sub (hf i) (hg i)

lemma model_cross_transpose (a θ : ℝ) (f g : ℕ → Vec) :
    (modelCross a θ f g).transpose=modelCross a θ g f := by
  ext i j
  exact model_inner_symm a θ (fun k => f k j) (fun k => g k i)

lemma model_cross_sub_left (a θ : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ)
    (f g h : ℕ → Vec) (hf : ∀ i,LinearGrowth (fun k => f k i))
    (hg : ∀ i,LinearGrowth (fun k => g k i)) (hh : ∀ i,LinearGrowth (fun k => h k i)) :
    modelCross a θ (rowSubtract f g) h=modelCross a θ f h-modelCross a θ g h := by
  ext i j
  exact model_inner_sub_left a θ ha hb hθ (hf i) (hg i) (hh j)

lemma model_cross_sub_right (a θ : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ)
    (f g h : ℕ → Vec) (hf : ∀ i,LinearGrowth (fun k => f k i))
    (hg : ∀ i,LinearGrowth (fun k => g k i)) (hh : ∀ i,LinearGrowth (fun k => h k i)) :
    modelCross a θ f (rowSubtract g h)=modelCross a θ f g-modelCross a θ f h := by
  ext i j
  exact model_inner_sub_right a θ ha hb hθ (hf i) (hg j) (hh j)

lemma model_cross_map_left (a θ : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ)
    (f g : ℕ → Vec) (hf : ∀ i,LinearGrowth (fun k => f k i))
    (hg : ∀ i,LinearGrowth (fun k => g k i)) (L : Mat) :
    modelCross a θ (rowMap L f) g=L*modelCross a θ f g := by
  ext i j
  change modelInner a θ (fun k => ∑ l : Fin 2,L i l*f k l) (fun k => g k j)=
    ∑ l : Fin 2,L i l*modelInner a θ (fun k => f k l) (fun k => g k j)
  simp only [Fin.sum_univ_two]
  exact model_inner_two_left a θ ha hb hθ (hf 0) (hf 1) (hg j) (L i 0) (L i 1)

lemma model_cross_map_right (a θ : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ)
    (f g : ℕ → Vec) (hf : ∀ i,LinearGrowth (fun k => f k i))
    (hg : ∀ i,LinearGrowth (fun k => g k i)) (L : Mat) :
    modelCross a θ f (rowMap L g)=modelCross a θ f g*L.transpose := by
  ext i j
  change modelInner a θ (fun k => f k i) (fun k => ∑ l : Fin 2,L j l*g k l)=
    ∑ l : Fin 2,modelInner a θ (fun k => f k i) (fun k => g k l)*L j l
  simp only [Fin.sum_univ_two]
  rw [model_inner_two_right a θ ha hb hθ (hf i) (hg 0) (hg 1)]
  ring

lemma model_gram_residual (a θ : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ)
    (f h : ℕ → Vec) (hf : ∀ i,LinearGrowth (fun k => f k i))
    (hh : ∀ i,LinearGrowth (fun k => h k i)) (L : Mat) :
    modelGram a θ (rowSubtract f (rowMap L h))=modelGram a θ f-
      L*modelCross a θ h f-modelCross a θ f h*L.transpose+
        L*modelGram a θ h*L.transpose := by
  change modelCross a θ (rowSubtract f (rowMap L h)) (rowSubtract f (rowMap L h))=_
  rw [model_cross_sub_left a θ ha hb hθ _ _ _ hf (row_map_growth L h hh)
      (row_subtract_growth f _ hf (row_map_growth L h hh)),
    model_cross_sub_right a θ ha hb hθ _ _ _ hf hf (row_map_growth L h hh),
    model_cross_sub_right a θ ha hb hθ _ _ _ (row_map_growth L h hh) hf (row_map_growth L h hh),
    model_cross_map_right a θ ha hb hθ _ _ hf hh,
    model_cross_map_left a θ ha hb hθ _ _ hh hf,
    model_cross_map_left a θ ha hb hθ _ _ hh (row_map_growth L h hh),
    model_cross_map_right a θ ha hb hθ _ _ hh hh]
  change modelGram a θ f-modelCross a θ f h*L.transpose-
      (L*modelCross a θ h f-L*(modelGram a θ h*L.transpose))=_
  noncomm_ring

end YuleFit
