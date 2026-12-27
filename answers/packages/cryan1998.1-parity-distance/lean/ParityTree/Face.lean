module
public import ParityTree.Sum
@[expose] public noncomputable section
namespace ParityTree

theorem sign_choice (u v : Bool → ℝ) : ∃ i, 0 ≤ delta u v i := by
  by_cases h : 0 ≤ delta u v true
  · exact ⟨true,h⟩
  refine ⟨false,?_⟩
  simp [delta] at *
  linarith

theorem orient (p q : Factor) :
    ∃ i j k : Bool, oddAt (i,j,k) = true ∧
      0 ≤ delta p.x q.x i * delta p.y q.y j ∧
      0 ≤ delta p.x q.x i * delta p.z q.z k ∧
      0 ≤ delta p.y q.y j * delta p.z q.z k := by
  obtain ⟨i,a⟩ := sign_choice p.x q.x
  obtain ⟨j,b⟩ := sign_choice p.y q.y
  obtain ⟨k,c⟩ := sign_choice p.z q.z
  by_cases h : oddAt (i,j,k) = true
  · exact ⟨i,j,k,h,mul_nonneg a b,mul_nonneg a c,mul_nonneg b c⟩
  have t (x y : Bool → ℝ) (r : Bool) : delta x y (!r) = - delta x y r := by
    simp [delta]
  refine ⟨!i,!j,!k,?_,?_⟩
  · cases i <;> cases j <;> cases k <;> simp [oddAt] at h ⊢
  simp only [t,neg_mul_neg]
  exact ⟨mul_nonneg a b,mul_nonneg a c,mul_nonneg b c⟩

theorem pos (p : Factor) (s : Cube) : 0 ≤ term p s :=
  mul_nonneg (mul_nonneg (p.hx _) (p.hy _)) (p.hz _)

theorem face_test (q : Table) (h : Three q) : ∃ s, oddAt s = true ∧ Face q s := by
  obtain ⟨u,v,w,e⟩ := h
  obtain ⟨i,j,k,o,a,b,c⟩ := orient u v
  refine ⟨(i,j,k),o,?_⟩
  rw [funext e]
  refine sum_face (fun t => term u t + term v t) (term w) _
    (fun s => add_nonneg (pos u s) (pos v s)) (pos w) ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [Good,term,flipX,flipY]
    unfold delta at a
    have t := mul_nonneg (mul_nonneg (u.hz k) (v.hz k)) a
    linear_combination t
  · simp only [Good,term,flipX,flipZ]
    unfold delta at b
    have t := mul_nonneg (mul_nonneg (u.hy j) (v.hy j)) b
    linear_combination t
  · simp only [Good,term,flipY,flipZ]
    unfold delta at c
    have t := mul_nonneg (mul_nonneg (u.hx i) (v.hx i)) c
    linear_combination t
  all_goals simp only [Good,term,flipX,flipY,flipZ]; apply le_of_eq; ring

end ParityTree
