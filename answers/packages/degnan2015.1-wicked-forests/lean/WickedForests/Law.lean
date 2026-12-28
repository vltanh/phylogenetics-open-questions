module

public import WickedForests.Grid

set_option autoImplicit false

@[expose] public noncomputable section

namespace WickedForests
open Grid

namespace Expr
variable {σ : Type}

theorem denom_pos (p : Expr σ) : 0 < p.denom := by
  induction p with
  | const q => exact q.den_pos
  | var i => exact Nat.zero_lt_succ _
  | add p q hp hq | mul p q hp hq => exact Nat.mul_pos hp hq

theorem clear_value (x : σ → ℝ) (p : Expr σ) : p.clear.value x = p.denom * p.value x := by
  induction p with
  | const q =>
    simp only [clear,Form.value,denom,value,Rat.cast_def]
    have h : (q.den:ℝ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
    field_simp
  | var i => simp [clear,Form.value,denom,value]
  | add p q hp hq | mul p q hp hq =>
    simp only [clear,Form.value,denom,value,hp,hq,Int.cast_natCast,Nat.cast_mul]
    ring

theorem power_value (x : σ → ℝ) (p : Expr σ) (n : ℕ) :
    (p.power n).value x = p.value x ^ n := by
  induction n <;> simp_all [power,value,pow_succ']

theorem total_value (x : σ → ℝ) (ps : List (Expr σ)) :
    (total ps).value x = (ps.map (value x)).sum := by
  induction ps <;> simp_all [total,value]

end Expr

theorem factor_profiles (t g : Tree) (root : Bool) :
    (factors t root g).map Prod.fst = profiles root g := by
  induction g generalizing root with
  | tip _ => rfl
  | fork l r hl hr =>
    rw [factors,profiles,← hl false,← hr false]
    simp [List.map_flatMap,List.flatMap_map,Function.comp_def]

theorem signs (t : Tree) (gs : List Tree) (x : Edge t → ℝ) :
    Positive (inequalities t gs) x ↔ ∀ g ∈ gs, (law t t).value x < (law t g).value x := by
  have each (g : Tree) : 0 < Form.value x (difference t g).clear ↔
      (law t t).value x < (law t g).value x := by
    have pos : (0:ℝ) < (difference t g).denom := by
      exact_mod_cast (difference t g).denom_pos
    rw [Expr.clear_value,mul_pos_iff_of_pos_left pos]
    simp [difference,Expr.value]
  simp [Positive,inequalities,each]

theorem lengths_iff (t : Tree) (gs : List Tree) :
    Beats t gs ↔ Feasible (inequalities t gs) := by
  constructor
  · rintro ⟨length,pos,beat⟩
    exact ⟨fun s => Real.exp (-length s),
      fun s => ⟨Real.exp_pos _,Real.exp_lt_one_iff.mpr (neg_neg_of_pos (pos s))⟩,
      (signs t gs _).mpr beat⟩
  · rintro ⟨x,hx,strong⟩
    refine ⟨fun s => -Real.log (x s),fun s =>
      neg_pos.mpr (Real.log_neg (hx s).1 (hx s).2),?_⟩
    have eq : (fun s => Real.exp (- -Real.log (x s))) = x := by
      funext s
      rw [neg_neg,Real.exp_log (hx s).1]
    simpa only [probability,eq] using (signs t gs x).mp strong

/-- The test takes just the topologies and one source row. -/
theorem Proofs.joint_criterion (t : Tree) (gs : List Tree) :
    Beats t gs ↔ Test (inequalities t gs) :=
  (lengths_iff t gs).trans (WickedForests.Grid.Proofs.finite_criterion _)

theorem Proofs.anomalous_criterion (t g : Tree) :
    (∃ length : Edge t → ℝ, (∀ s, 0 < length s) ∧
      probability t t length < probability t g length) ↔ Test (inequalities t [g]) := by
  simpa [Beats] using Proofs.joint_criterion t [g]

end WickedForests
