module

public import SequenceML.Variation

set_option autoImplicit false

@[expose] public section

namespace SequenceML
noncomputable section
open Finset
open scoped Classical

variable {n s v : ℕ} {P : Type}


/-- Shared age intervals give each edge its transformed duration. `lem:clock` -/
theorem Proof.ranked_clock {P : Type} (D C : ℕ) (hd : 0 < D) (hc : 0 < C)
    (divides : D ∣ C) (δ : P → ℝ) (h : ∀ i, 0 ≤ δ i) (l : List P) :
    let y := fun i => Real.exp (-δ i / C)
    (∀ i, y i ∈ Set.Ioc (0:ℝ) 1) ∧
    Parameter.read ⟨1, by decide, l.flatMap (fun i => List.replicate (C / D) i)⟩ y =
      Real.exp (-(l.map δ).sum / D) := by
  have e : (D : ℝ) * ↑(C / D) = C := by exact_mod_cast Nat.mul_div_cancel' divides
  dsimp only
  refine ⟨fun i => ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (h i)) (by positivity))⟩, ?_⟩
  simp only [Parameter.read, Rat.cast_one, one_mul]
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.flatMap_cons, List.map_append, List.prod_append, List.map_replicate,
      List.prod_replicate, ih, List.map_cons, List.sum_cons]
    rw [← Real.exp_natCast_mul, ← Real.exp_add]
    congr 1
    have t : (↑(C / D) : ℝ) * (-δ i / C) = -δ i / D := by
      apply (eq_div_iff (by positivity : (D:ℝ) ≠ 0)).mpr
      rw [mul_right_comm, mul_comm _ (D:ℝ), e, mul_div_cancel₀ _ (by positivity)]
    rw [t]
    ring

lemma grid_line (m : ℕ) (x : ℝ) (h : x ∈ Set.Icc (0:ℝ) 1) :
    ∃ j : Fin (m+1), (j.val:ℝ) / (m+1) ≤ x ∧ x ≤ (j.val+1:ℝ) / (m+1) := by
  have t : 0 < (m:ℝ)+1 := by positivity
  let z := x * ((m:ℝ)+1)
  have a : 0 ≤ z := mul_nonneg h.1 t.le
  have b : z ≤ (m:ℝ)+1 := (mul_le_mul_of_nonneg_right h.2 t.le).trans_eq (one_mul _)
  refine ⟨⟨min m ⌊z⌋₊,by omega⟩,?_⟩
  rw [div_le_iff₀ t,le_div_iff₀ t]
  change (↑(min m ⌊z⌋₊):ℝ) ≤ z ∧ z ≤ (↑(min m ⌊z⌋₊):ℝ) + 1
  rw [Nat.cast_min]
  exact ⟨min_le_of_right_le (Nat.floor_le a),by rw [←min_add_add_right];exact le_min b (Nat.lt_floor_add_one z).le⟩

lemma grid_box (m : ℕ) (j : P → Fin (m+1)) :
    cube (lo m j) ∧ cube (hi m j) ∧ (∀ i, 0 < hi m j i) ∧
      ∀ i, hi m j i - lo m j i ≤ 1 / ((m:ℝ)+1) := by
  have a (i) : ((j i).val:ℝ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ (j i).isLt
  have h : 0 < (m:ℝ)+1 := by positivity
  constructor
  · intro i
    rw [Set.mem_Icc,lo,div_le_iff₀ h]
    exact ⟨by positivity,by linarith [a i]⟩
  constructor
  · intro i
    rw [Set.mem_Icc,hi,div_le_iff₀ h]
    exact ⟨by positivity,by linarith [a i]⟩
  exact ⟨fun i => by unfold hi;positivity,fun i => by unfold hi lo;rw [← sub_div];simp⟩

lemma grid_valid (m : ℕ) (j : P → Fin (m+1)) (c : Candidate P) : c.valid (hi m j) := by
  obtain ⟨_,g,h,_⟩ := grid_box m j
  exact (Proof.substitution c _).2 (fun i => ⟨h i,(g i).2⟩)

/-- `thm:grid` A rational grid maximizer is admissible and controls the likelihood over every topology and closed parameter cube. -/
theorem Proof.global_fit {I P : Type} [Fintype I] [Nonempty I] [Fintype P]
    (C : I → Candidate P) (m : ℕ) :
    ∃ (i : I) (j : P → Fin (m+1)), (C i).valid (hi m j) ∧
    (∀ (k : I) (q : P → Fin (m+1)), (C k).trueScore (hi m q) ≤ (C i).trueScore (hi m j)) ∧
    ∀ k x, cube x →
      evaluate x (C k).program ≤ (C i).trueScore (hi m j) + variation (C k).program / (m+1:ℝ) ∧
      ((C k).valid x →
        (C k).trueScore x ≤ (C i).trueScore (hi m j) + variation (C k).program / (m+1:ℝ)) := by
  let f (z : I × (P → Fin (m+1))) := evaluate (hi m z.2) (C z.1).program
  obtain ⟨⟨i,j⟩,_,g⟩ := univ.exists_max_image f univ_nonempty
  have a (k q) : (C k).trueScore (hi m q) ≤ (C i).trueScore (hi m j) := by
    rw [Proof.program_score _ _ (grid_valid _ _ _),Proof.program_score _ _ (grid_valid _ _ _)]
    exact g (k,q) (mem_univ _)
  refine ⟨i,j,grid_valid _ _ _,a,?_⟩
  intro k x h
  choose q b d using fun t => grid_line m (x t) (h t)
  obtain ⟨l,u,_,w⟩ := grid_box m q
  obtain ⟨r,t⟩ := Proof.box_bound (C k).program _ x _ _ l u b d w
  have p := a k q
  rw [Proof.program_score _ _ (grid_valid _ _ _)] at p
  have z : evaluate x (C k).program ≤ (C i).trueScore (hi m j) +
      variation (C k).program / ((m:ℝ)+1) := by
    rw [mul_one_div] at t
    exact (r.trans t).trans (add_le_add_left p _)
  exact ⟨z,fun e => (Proof.program_score _ _ e).trans_le z⟩

/-- `cor:fit` For every tolerance there is an admissible parameterized network within that tolerance of the global supremum. -/
theorem Proof.fit_to_tolerance {I P : Type} [Fintype I] [Nonempty I] [Fintype P]
    (C : I → Candidate P) (ε : ℝ) (h : 0 < ε) :
    ∃ (m : ℕ) (i : I) (j : P → Fin (m+1)), (C i).valid (hi m j) ∧
    ∀ k x, cube x → (C k).valid x → (C k).trueScore x < (C i).trueScore (hi m j) + ε := by
  obtain ⟨a,_,r⟩ := univ.exists_max_image (fun i => variation (C i).program) univ_nonempty
  obtain ⟨m,y⟩ := exists_nat_gt (variation (C a).program / ε)
  obtain ⟨i,j,c,_,g⟩ := Proof.global_fit C m
  refine ⟨m,i,j,c,fun k x b e => ((g _ _ b).2 e).trans_lt (add_lt_add_right ?_ _)⟩
  apply (div_lt_iff₀ (by positivity : 0 < (m:ℝ)+1)).mpr
  linarith [r k (mem_univ _),(div_lt_iff₀ h).mp y]

end
end SequenceML
