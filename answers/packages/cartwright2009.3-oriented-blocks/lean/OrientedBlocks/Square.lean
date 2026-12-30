module

public import OrientedBlocks.SquareDefs

set_option autoImplicit false

@[expose] public section

noncomputable section
namespace OrientedBlocks
open Finset
open scoped Classical
open Filter Topology

variable {σ : Type} {m : ℕ} {em : Emissions σ}
  {f g f' g' : WordPair σ → ℝ} {s t : ℝ}

theorem convolve_empty (f g : WordPair σ → ℝ) :
    convolve f g ([],[]) = f ([],[]) * g ([],[]) := by simp [convolve]

theorem convolve_left_add (f f' g : WordPair σ → ℝ) :
    convolve (f+f') g = convolve f g + convolve f' g := by
  funext p
  simp [convolve,add_mul,sum_add_distrib]

theorem convolve_right_add (f g g' : WordPair σ → ℝ) :
    convolve f (g+g') = convolve f g + convolve f g' := by
  funext p
  simp [convolve,mul_add,sum_add_distrib]

theorem convolve_local (hf : onSquare m f f') (hg : onSquare m g g') :
    onSquare m (convolve f g) (convolve f' g') := by
  intro p hx hy
  unfold convolve
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [hf _ (by simpa using (min_le_right i p.1.length).trans hx)
    (by simpa using (min_le_right j p.2.length).trans hy),
    hg _ (by simpa using (Nat.sub_le p.1.length i).trans hx)
    (by simpa using (Nat.sub_le p.2.length j).trans hy)]

theorem convolve_residual (em : Emissions σ) (a b : ℕ → ℕ → ℝ) (p : WordPair σ) :
    convolve (residual em a) (residual em b) p = residual em (lengthProduct a b) p := by
  rw [convolve,residual,lengthProduct,sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_mul]
  refine sum_congr rfl fun j hj => ?_
  have cut (x : List σ) (k : ℕ) :
      wordWeight em (x.take k) * wordWeight em (x.drop k) = wordWeight em x := by
    simp [wordWeight,←List.prod_append]
  simp only [residual,independentWord,List.length_drop,
    List.length_take_of_le (Nat.le_of_lt_succ (mem_range.mp hi)),
    List.length_take_of_le (Nat.le_of_lt_succ (mem_range.mp hj))]
  rw [←cut p.1 i,←cut p.2 j]
  ring

theorem diagonal_left (em : Emissions σ) (s : ℝ) (g : WordPair σ → ℝ)
    (p : WordPair σ) (hx : p.1.length ≤ m) (hy : p.2.length ≤ m) :
    convolve (diagonal em m s) g p = diagonal em m s p * g ([],[]) := by
  unfold convolve
  rw [sum_eq_single_of_mem p.1.length (by simp)]
  · rw [sum_eq_single_of_mem p.2.length (by simp)]
    · simp
    · intro j hj hn
      have lt : j < m := lt_of_lt_of_le
        (lt_of_le_of_ne (Nat.le_of_lt_succ (mem_range.mp hj)) hn) hy
      have ne : (p.2.take j).length ≠ m := by
        rw [List.length_take_of_le (Nat.le_of_lt_succ (mem_range.mp hj))]
        exact lt.ne
      simp only [diagonal,ne,and_false,ite_false,zero_mul]
  · intro i hi hn
    have lt : i < m := lt_of_lt_of_le
      (lt_of_le_of_ne (Nat.le_of_lt_succ (mem_range.mp hi)) hn) hx
    have ne : (p.1.take i).length ≠ m := by
      rw [List.length_take_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]
      exact lt.ne
    simp only [diagonal,ne,false_and,ite_false,zero_mul,sum_const_zero]

theorem diagonal_right (em : Emissions σ) (s : ℝ) (f : WordPair σ → ℝ)
    (p : WordPair σ) (hx : p.1.length ≤ m) (hy : p.2.length ≤ m) :
    convolve f (diagonal em m s) p = f ([],[]) * diagonal em m s p := by
  unfold convolve
  rw [sum_eq_single_of_mem 0 (by simp)]
  · rw [sum_eq_single_of_mem 0 (by simp)]
    · simp
    · intro j hj hn
      have ne : (p.2.drop j).length ≠ m := by
        have := mem_range.mp hj
        rw [List.length_drop]
        omega
      simp only [diagonal,ne,and_false,ite_false,mul_zero]
  · intro i hi hn
    have ne : (p.1.drop i).length ≠ m := by
      have := mem_range.mp hi
      rw [List.length_drop]
      omega
    simp only [diagonal,ne,false_and,ite_false,mul_zero,sum_const_zero]

theorem convolve_decomp (hm : 0 < m)
    (hf : decomposes em m s f) (hg : decomposes em m t g) :
    decomposes em m (f ([],[])*t + s*g ([],[])) (convolve f g) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨lengthProduct a b,fun p hx hy => ?_⟩
  have h₀ := ha ([],[]) (by simp) (by simp)
  have h₁ := hb ([],[]) (by simp) (by simp)
  simp [diagonal,Ne.symm hm.ne'] at h₀ h₁
  rw [convolve_local ha hb p hx hy,convolve_left_add,convolve_right_add,
    Pi.add_apply,Pi.add_apply,convolve_residual,diagonal_right _ _ _ p hx hy,
    diagonal_left _ _ _ p hx hy,Pi.add_apply,h₀,h₁,Pi.add_apply]
  simp only [diagonal,List.length_nil,Ne.symm hm.ne',false_and,ite_false]
  split <;> ring
end OrientedBlocks
