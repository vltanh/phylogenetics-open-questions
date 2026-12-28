module

public import RareLandscape.Error

@[expose] public noncomputable section

open RareLandscape Finset Filter Asymptotics
open scoped Topology

namespace RareLandscapeProof

variable {I : Type*} {l : Filter I} {ε f g a b : I → ℝ} {r s : ℝ}

structure Lin (l : Filter I) (ε : I → ℝ) (f : I → ℝ) (r : ℝ) (a : I → ℝ) : Prop where
  bounded : Bnd l a
  rem : Err l ε 2 (fun i => f i - r - ε i * a i)

lemma lin_const (l : Filter I) (ε : I → ℝ) (r : ℝ) :
    Lin l ε (fun _ => r) r (fun _ => 0) :=
  ⟨bnd_const l 0, (isBigO_zero _ _).congr_left fun i => by simp⟩

lemma Lin.shift (hf : Lin l ε f r a) (he : Tendsto ε l (𝓝 0)) :
    Err l ε 1 (fun i => f i - r) := by
  have h₁ : Err l ε 1 ε := by simpa [Err] using isBigO_refl ε l
  have h₂ := err_bnd_mul h₁ hf.bounded
  exact ((err_mono he (show 1 ≤ 2 by decide) hf.rem).add h₂).congr_left fun i => by ring

lemma Lin.mul (hf : Lin l ε f r a) (hg : Lin l ε g s b) (he : Tendsto ε l (𝓝 0)) :
    Lin l ε (fun i => f i * g i) (r*s) (fun i => a i*s + r*b i) := by
  refine ⟨(bnd_mul hf.bounded (bnd_const l s)).add (hg.bounded.const_mul_left r), ?_⟩
  have h₁ := err_mul (hf.shift he) (hg.shift he)
  have h₂ := (err_bnd_mul hf.rem (bnd_const l s)).add (hg.rem.const_mul_left r)
  exact (h₁.add h₂).congr_left fun i => by ring

lemma Lin.scale (hf : Lin l ε f r a) (c : ℝ) :
    Lin l ε (fun i => c * f i) (c*r) (fun i => c*a i) :=
  ⟨hf.bounded.const_mul_left c, (hf.rem.const_mul_left c).congr_left fun i => by ring⟩

lemma lin_sum {α : Type*} (s : Finset α) (f : α → I → ℝ) (r : α → ℝ)
    (a : α → I → ℝ) (h : ∀ j ∈ s, Lin l ε (f j) (r j) (a j)) :
    Lin l ε (fun i => ∑ j ∈ s, f j i) (∑ j ∈ s, r j) (fun i => ∑ j ∈ s, a j i) := by
  refine ⟨(IsBigO.sum (A := a) (fun j hj => (h j hj).bounded)).congr_left
    (fun i => Finset.sum_apply _ _ _), ?_⟩
  have hh := err_sum s (fun j i => f j i - r j - ε i * a j i) fun j hj => (h j hj).rem
  exact hh.congr_left fun i => by simp only [sum_sub_distrib, mul_sum]

lemma lin_prod {α : Type*} [DecidableEq α] (s : Finset α) (f : α → I → ℝ)
    (r : α → ℝ) (a : α → I → ℝ) (he : Tendsto ε l (𝓝 0))
    (h : ∀ j ∈ s, Lin l ε (f j) (r j) (a j)) :
    Lin l ε (fun i => ∏ j ∈ s, f j i) (∏ j ∈ s, r j)
      (fun i => ∑ j ∈ s, a j i * ∏ k ∈ s.erase j, r k) := by
  induction s using Finset.induction_on with
  | empty => simpa using lin_const l ε 1
  | @insert j s hj ih =>
    simp only [sum_insert hj, prod_insert hj, erase_insert hj]
    have hh := (h j (mem_insert_self ..)).mul (ih fun k hk => h k (mem_insert_of_mem hk)) he
    convert hh using 1
    funext i
    rw [mul_sum]
    refine congrArg _ (sum_congr rfl fun k hk => ?_)
    rw [erase_insert_of_ne (Ne.symm (ne_of_mem_of_not_mem hk hj)),
      prod_insert (notMem_mono (erase_subset _ _) hj)]
    ring

lemma transition_lin {S : Type*} [Fintype S] [DecidableEq S] (Q : Matrix S S ℝ)
    (g h : S) (he : Tendsto ε l (𝓝 0)) (hb : Bnd l b) :
    Lin l ε (fun i => Transition Q (ε i*b i) g h) (if g = h then 1 else 0)
      (fun i => b i * Q g h) := by
  refine ⟨bnd_mul hb (bnd_const l _), (transition_err Q g h 2 he hb).congr_left fun i => ?_⟩
  simp [sum_range_succ, Matrix.one_apply]
  ring

end RareLandscapeProof
