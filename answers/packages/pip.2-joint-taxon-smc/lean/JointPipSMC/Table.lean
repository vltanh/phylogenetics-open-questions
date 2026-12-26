module
public import JointPipSMC.Paths

public section

namespace JointPipSMC

private theorem append_weight_sum (w : Weights) (i j r : ℕ) (s : Step) :
    ((pathsWithPairs i j r).map (fun p => pathProduct w (p ++ [s]) 0 0)).sum =
      ((pathsWithPairs i j r).map (fun p => pathProduct w p 0 0)).sum *
        pathProduct w [s] i j := by
  rw [← List.sum_map_mul_right]
  congr 1
  apply List.map_congr_left
  intro p hp
  have h := (mem_pathsWithPairs i j r p).mp hp
  simp [pathProduct_append,h]

theorem table_is_path_sum (w : Weights) (i j r : ℕ) :
    table w i j r =
      ((pathsWithPairs i j r).map (fun path => pathProduct w path 0 0)).sum := by
  fun_induction table w i j r <;>
    simp_all [pathsWithPairs, List.map_map, Function.comp_def, List.sum_append,
      append_weight_sum, pathProduct, add_assoc]

private theorem group_weight (w : Weights) (lambda : ℝ) (m l r : ℕ) :
    ((pathsWithPairs m l r).map (extensionScore w lambda)).sum =
      Real.exp (-lambda) * endpoint w m l r := by
  have he :
      (pathsWithPairs m l r).map (extensionScore w lambda) =
        (pathsWithPairs m l r).map
          (fun p => (Real.exp (-lambda) / ((m+l-r).factorial : ℝ)) * pathProduct w p 0 0) := by
    apply List.map_congr_left
    intro p hp
    have h := (mem_pathsWithPairs m l r p).mp hp
    have hl : p.length = m+l-r := by simpa [h] using (path_counts p).2
    rw [extensionScore, hl]
    ring
  rw [he, List.sum_map_mul_left, ← table_is_path_sum, endpoint]
  ring

private theorem sum_flatten_map (l : List ℕ) (f : ℕ → List ℝ) :
    (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.sum_append, ih]

theorem extension_mass_is_likelihood_sum (w : Weights) (lambda : ℝ) (m l : ℕ) :
    extensionMass w lambda m l =
      ((paths m l).map (extensionScore w lambda)).sum := by
  simp only [paths, List.map_flatMap, sum_flatten_map, group_weight, List.sum_map_mul_left, extensionMass]
  rw [← List.sum_toFinset _ List.nodup_range]
  have hr : (List.range (min m l + 1)).toFinset = Finset.range (min m l + 1) := by
    ext r
    simp
  rw [hr]

private theorem product_positive (w : Weights) (hw : w.Positive) (p : List Step) (i j : ℕ) :
    0 < pathProduct w p i j := by
  induction p generalizing i j with
  | nil => simp [pathProduct]
  | cons s p ih =>
      cases s
      · exact mul_pos (hw.1 i) (ih _ _)
      · exact mul_pos (hw.2.1 j) (ih _ _)
      · exact mul_pos (hw.2.2 i j) (ih _ _)

theorem extension_mass_positive (w : Weights) (hw : w.Positive) (lambda : ℝ) (m l : ℕ) :
    0 < extensionMass w lambda m l := by
  rw [extension_mass_is_likelihood_sum]
  apply List.sum_pos
  · intro x hx
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
    unfold extensionScore
    exact div_pos (mul_pos (Real.exp_pos _) (product_positive w hw p 0 0)) (by positivity)
  · have h₁ : pathSize (List.replicate m Step.oldOnly) = (m,0,0) := by
      induction m with
      | zero => rfl
      | succ n ih => simp [List.replicate_succ, pathSize, ih]
    have h₂ : pathSize (List.replicate l Step.newOnly) = (0,l,0) := by
      induction l with
      | zero => rfl
      | succ n ih => simp [List.replicate_succ, pathSize, ih]
    have h := (mem_paths m l (List.replicate m .oldOnly ++ List.replicate l .newOnly)).mpr
      (by simp [pathSize_append,h₁,h₂])
    exact List.ne_nil_of_mem (List.mem_map_of_mem h)

private theorem table_positive (w : Weights) (hw : w.Positive) (p : List Step) (i j r : ℕ)
    (hp : pathSize p = (i,j,r)) : 0 < table w i j r := by
  rw [table_is_path_sum]
  apply List.sum_pos
  · intro x hx
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
    exact product_positive w hw u 0 0
  · have hm := List.mem_map_of_mem (f := fun p => pathProduct w p 0 0) ((mem_pathsWithPairs i j r p).mpr hp)
    exact List.ne_nil_of_mem hm

private theorem mul_backward_step {a b c d : ℝ} (ha : a ≠ 0) :
    a * (b * c / a * d) = (b * d) * c := by
  field_simp

private theorem table_times_backward (w : Weights) (hw : w.Positive)
    (p : List Step) (i j r : ℕ) (hp : pathSize p = (i,j,r)) :
    table w i j r * backward w p.reverse i j r = pathProduct w p 0 0 := by
  induction p using List.reverseRecOn generalizing i j r with
  | nil =>
      have ⟨hi, hj, hr⟩ : (0 : ℕ) = i ∧ (0 : ℕ) = j ∧ (0 : ℕ) = r := by
        simpa [pathSize] using hp
      subst i j r
      simp [table, backward, pathProduct]
  | append_singleton p s ih =>
      have hn := (table_positive w hw (p ++ [s]) i j r hp).ne'
      rcases hpre : pathSize p with ⟨a,b,c⟩
      have hh := ih a b c hpre
      rw [pathSize_append,hpre] at hp
      rw [List.reverse_append, List.reverse_singleton, List.singleton_append, pathProduct_append, hpre]
      cases s
      · have ⟨hi,hj,hr⟩ : a+1=i ∧ b=j ∧ c=r := by simpa [pathSize] using hp
        subst i j r
        rw [backward, mul_backward_step hn, hh]
        simp [pathProduct]
      · have ⟨hi,hj,hr⟩ : a=i ∧ b+1=j ∧ c=r := by simpa [pathSize] using hp
        subst i j r
        rw [backward, mul_backward_step hn, hh]
        simp [pathProduct]
      · have ⟨hi,hj,hr⟩ : a+1=i ∧ b+1=j ∧ c+1=r := by simpa [pathSize] using hp
        subst i j r
        rw [backward, mul_backward_step hn, hh]
        simp [pathProduct]

theorem traceback_probability (w : Weights) (hw : w.Positive) (lambda : ℝ)
    (m l r : ℕ) (path : List Step) (hp : pathSize path = (m, l, r)) :
    (Real.exp (-lambda) * endpoint w m l r / extensionMass w lambda m l) *
      backward w path.reverse m l r =
        extensionScore w lambda path / extensionMass w lambda m l := by
  have hl : path.length = m+l-r := by simpa [hp] using (path_counts path).2
  rw [endpoint, extensionScore, hl, ← table_times_backward w hw path m l r hp]
  ring

end JointPipSMC
