module

public import WholeGeneML.Search
public import WholeGeneML.Depth

set_option autoImplicit false

@[expose] public section

namespace WholeGeneML
noncomputable section
open Finset
open scoped Classical

variable {n v : ℕ} {P : Type}

/-- `lem:budget` Within-locus averaging takes a maximum depth and independent loci add their depths. -/
theorem Proof.joint_depth {P : Type} (c : Candidate P) :
    c.program.depth ≤ c.budget := by
  rw [Candidate.program,Candidate.budget]
  induction c.loci with
  | nil => simp [multiply,Circuit.depth]
  | cons l L ih =>
    simp only [List.map_cons,multiply,Circuit.depth,List.sum_cons]
    refine Nat.add_le_add ?_ ih
    rw [Locus.code,Circuit.depth]
    exact add_depth _ _ _ fun _ _ => Proof.topology_depth _ _ _ _

lemma nonneg (C : Circuit P) (x : P → ℝ) (h : cube x) : 0 ≤ C.value x := by
  induction C with
  | num k => exact Nat.cast_nonneg _
  | plus _ _ a b => exact add_nonneg a b
  | times _ _ a b => exact mul_nonneg a b
  | div _ d a => exact div_nonneg a (Nat.cast_nonneg _)
  | draw i _ _ a b =>
    exact add_nonneg (mul_nonneg (h i).1 a) (mul_nonneg (sub_nonneg.mpr (h i).2) b)

/-- `lem:positive` Coordinatewise retention of both draw probabilities propagates multiplicatively through a circuit. -/
theorem Proof.retention {P : Type} (C : Circuit P) (x y : P → ℝ) (h : cube x)
    (ρ : ℝ) (a : 0 ≤ ρ) (b : ρ ≤ 1) (e : tracks ρ x y) :
    ρ^C.depth * C.value x ≤ C.value y := by
  induction C with
  | num k => simp [Circuit.depth,Circuit.value]
  | plus A B f g =>
    rw [Circuit.depth,Circuit.value,Circuit.value,mul_add]
    exact add_le_add
      ((mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one a b (le_max_left _ _))
        (nonneg A x h)).trans f)
      ((mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one a b (le_max_right _ _))
        (nonneg B x h)).trans g)
  | times A B f g =>
    rw [Circuit.depth,Circuit.value,Circuit.value,pow_add,mul_mul_mul_comm]
    exact mul_le_mul f g (mul_nonneg (pow_nonneg a _) (nonneg B x h))
      ((mul_nonneg (pow_nonneg a _) (nonneg A x h)).trans f)
  | div A d f =>
    rw [Circuit.depth,Circuit.value,Circuit.value,← mul_div_assoc]
    exact div_le_div_of_nonneg_right f (Nat.cast_nonneg _)
  | draw i A B f g =>
    rw [Circuit.depth,Circuit.value,Circuit.value,pow_succ',mul_add]
    have s := (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one a b (le_max_left A.depth B.depth)) (nonneg A x h)).trans f
    have t := (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one a b (le_max_right A.depth B.depth)) (nonneg B x h)).trans g
    have m := e i
    rw [mul_mul_mul_comm ρ _ (x i),mul_mul_mul_comm ρ _ (1-x i)]
    exact add_le_add
      (mul_le_mul m.1 s (mul_nonneg (pow_nonneg a _) (nonneg A x h))
        ((mul_nonneg a (h i).1).trans m.1))
      (mul_le_mul m.2 t (mul_nonneg (pow_nonneg a _) (nonneg B x h))
        ((mul_nonneg a (sub_nonneg.mpr (h i).2)).trans m.2))

lemma rho_range (k : ℕ) : 0 < fraction k ∧ fraction k ≤ 1 := by
  unfold fraction
  refine ⟨by positivity,?_⟩
  rw [div_le_one (by positivity)]
  linarith

lemma grid_valid (k : ℕ) (j : P → Fin (k+1)) : interior (point k j) := by
  intro i
  have e : ((j i).val:ℝ) < k+1 := by exact_mod_cast (j i).isLt
  unfold point
  refine ⟨by positivity,?_⟩
  rw [div_lt_one (by positivity)]
  linarith

lemma positive_valid (c : Candidate P) (x : P → ℝ) (e : interior x) : c.validAt x := by
  intro l _
  exact ⟨fun i => ⟨(e i).1.le,(e i).2.le⟩,fun _ _ => (e _).1⟩

/-- `lem:round` The interior grid simultaneously retains a common fraction of each success and failure probability. -/
theorem Proof.rounding {P : Type} (k : ℕ) (x : P → ℝ) (h : cube x) :
    ∃ j : P → Fin (k+1), interior (point k j) ∧ tracks (fraction k) x (point k j) := by
  have u (i) : ∃ j : Fin (k+1), j.val ≤ (k+1:ℝ)*x i ∧ (k+1:ℝ)*x i ≤ j.val+1 := by
    by_cases e : x i = 1
    · refine ⟨Fin.last k,?_⟩;simp [e]
    have p : 0 ≤ (k+1:ℝ)*x i := mul_nonneg (by positivity) (h i).1
    have b : ⌊(k+1:ℝ)*x i⌋₊ < k+1 := by
      rw [Nat.floor_lt p,Nat.cast_add_one]
      exact mul_lt_of_lt_one_right (by positivity) (lt_of_le_of_ne (h i).2 e)
    exact ⟨⟨_,b⟩,Nat.floor_le p,(Nat.lt_floor_add_one _).le⟩
  choose j a b using u
  refine ⟨j,grid_valid _ _,fun i => ?_⟩
  unfold point fraction
  constructor <;> field_simp <;> linarith [a i,b i]

/-- `thm:global` A valid finite grid maximizer retains a known fraction of every candidate's exact likelihood. -/
theorem Proof.global_grid {P I : Type} [Fintype P] [Fintype I] [Nonempty I]
    (C : I → Candidate P) (k : ℕ) :
    ∃ (i : I) (j : P → Fin (k+1)), interior (point k j) ∧ (C i).validAt (point k j) ∧
      (∀ a b, (C a).score (point k b) ≤ (C i).score (point k j)) ∧
      ∀ a x, cube x → (C a).validAt x →
        fraction k ^ (C a).budget * (C a).score x ≤ (C i).score (point k j) := by
  let g (p : I × (P → Fin (k+1))) := (C p.1).score (point k p.2)
  obtain ⟨⟨i,j⟩,_,w⟩ := exists_max_image (univ : Finset (I × (P → Fin (k+1)))) g univ_nonempty
  refine ⟨i,j,grid_valid _ _,positive_valid _ _ (grid_valid _ _),
    fun a b => w (a,b) (mem_univ _),fun a x h e => ?_⟩
  obtain ⟨q,o,t⟩ := Proof.rounding k x h
  apply le_trans _ (w (a,q) (mem_univ _))
  change _ ≤ (C a).score (point k q)
  rw [Proof.whole_value _ _ e,Proof.whole_value _ _ (positive_valid _ _ o)]
  obtain ⟨r,b⟩ := rho_range k
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one r.le b (Proof.joint_depth (C a)))
    (nonneg _ _ h)).trans (Proof.retention _ x _ h _ r.le b t)

lemma log_fraction (k : ℕ) : -Real.log (fraction k) ≤ 1/(k+1:ℝ) := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr (rho_range k).1)
  rw [Real.log_inv] at h
  apply h.trans
  unfold fraction
  rw [inv_div]
  field_simp
  linarith

/-- `cor:log` The log-likelihood loss is at most the candidate's depth allowance divided by the grid parameter. -/
theorem Proof.log_grid {P I : Type} [Fintype P] [Fintype I] [Nonempty I]
    (C : I → Candidate P) (k : ℕ) :
    ∃ (i : I) (j : P → Fin (k+1)), interior (point k j) ∧ (C i).validAt (point k j) ∧
      ∀ a x, cube x → (C a).validAt x → 0 < (C a).score x →
        0 < (C i).score (point k j) ∧ Real.log ((C a).score x) ≤
          Real.log ((C i).score (point k j)) + (C a).budget / (k+1:ℝ) := by
  obtain ⟨i,j,t,f,_,h⟩ := Proof.global_grid C k
  refine ⟨i,j,t,f,fun a x b e p => ?_⟩
  have u := h a x b e
  have q := pow_pos (rho_range k).1 (C a).budget
  have z := Real.log_le_log (mul_pos q p) u
  refine ⟨(mul_pos q p).trans_le u,?_⟩
  rw [Real.log_mul q.ne' p.ne',Real.log_pow] at z
  have g := mul_le_mul_of_nonneg_left (log_fraction k) (Nat.cast_nonneg (α := ℝ) (C a).budget)
  rw [← mul_div_assoc,mul_one] at g
  linarith

end
end WholeGeneML
