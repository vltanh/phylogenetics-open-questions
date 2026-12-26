module
public import HomologyChoice.Candidates
public import HomologyChoice.Support
import Mathlib.Tactic
@[expose] public noncomputable section
namespace HomologyChoice
open Finset
open scoped Classical

variable {I X : Type} [Fintype I] [Fintype X]

theorem envelope (c h : I → ℝ) (b : ℝ) (feasible : ∃ i, c i ≤ b) :
    ∃ v r, pair c h b v ∧ ceilingAt c h b v ∧ 0 ≤ r ∧ ∀ i, h i ≤ v + r * (c i-b) := by
  obtain ⟨v,w,bd⟩ := candidates c h b feasible
  obtain ⟨r,hr,line⟩ := supporting c h b v bd
  exact ⟨v,r,w,upper c h b v r hr line,hr,line⟩

theorem compare_all (c h : I → ℝ) (d k : X → ℝ) (ε : ℝ)
    (free : ∃ i, c i = 0) (nn : ∀ x, 0 ≤ d x) :
    dominates c h d k ε ↔ ∀ r : ℝ, 0 ≤ r → ∀ x, ∃ i,
      k x - r*d x ≤ h i - r*c i + ε := by
  obtain ⟨i,hi⟩ := free
  constructor
  · intro dom r hr x
    have single : pair d k (d x) (k x) :=
      ⟨x,x,0,⟨le_rfl,zero_le_one⟩,by simp,by simp⟩
    obtain ⟨w,hw,bc,val⟩ := attainable d k _ _ single
    obtain ⟨z,hz,bd,gain⟩ := dom w hw
    obtain ⟨j,_,best⟩ := exists_max_image univ (fun j => h j-r*c j) ⟨i,mem_univ _⟩
    refine ⟨j,?_⟩
    have line : ∀ a, h a ≤ (h j-r*c j+r*d x) + r * (c a - d x) :=
      fun a => by linarith only [best a (mem_univ a)]
    have win := upper c h (d x) _ r hr line z hz (bd.trans bc)
    linarith only [gain,win,val]
  · intro cover w hw
    have bc : 0 ≤ mean w d := sum_nonneg fun x _ => mul_nonneg (hw.1 x) (nn x)
    obtain ⟨v,r,att,_,hr,line⟩ := envelope c h (mean w d) ⟨i,hi.le.trans bc⟩
    obtain ⟨z,hz,bd,val⟩ := attainable c h _ _ att
    refine ⟨z,hz,bd,?_⟩
    rw [val]
    apply upper d k (mean w d) (v+ε) r hr _ w hw le_rfl
    intro x
    obtain ⟨j,hj⟩ := cover r hr x
    linarith only [hj,line j]

theorem compare_pure (c h : I → ℝ) (d k : X → ℝ) (ε : ℝ)
    (free : ∃ i, c i = 0) (nn : ∀ x, 0 ≤ d x) :
    dominates c h d k ε ↔ ∀ x, ∃ v, pair c h (d x) v ∧ k x ≤ v+ε := by
  constructor
  · intro dom x
    obtain ⟨i,hi⟩ := free
    obtain ⟨v,_,hp,top,_⟩ := envelope c h (d x) ⟨i,hi.le.trans (nn x)⟩
    have single : pair d k (d x) (k x) :=
      ⟨x,x,0,⟨le_rfl,zero_le_one⟩,by simp,by simp⟩
    obtain ⟨w,hw,bc,val⟩ := attainable d k _ _ single
    obtain ⟨z,hz,bd,gain⟩ := dom w hw
    exact ⟨v,hp,by linarith only [val,gain,top z hz (bd.trans bc)]⟩
  · intro test
    apply (compare_all c h d k ε free nn).mpr
    intro r hr x
    obtain ⟨v,⟨i,j,t,ht,cost,gain⟩,high⟩ := test x
    have e : k x - r*d x ≤ (1-t)*(h i-r*c i) + t*(h j-r*c j) + ε := by
      linarith only [gain,high,mul_le_mul_of_nonneg_left cost hr]
    rcases le_total (h i-r*c i) (h j-r*c j) with a|a
    · exact ⟨j,by linarith only [e,mul_le_mul_of_nonneg_left a (sub_nonneg.mpr ht.2)]⟩
    · exact ⟨i,by linarith only [e,mul_le_mul_of_nonneg_left a ht.1]⟩

end HomologyChoice
