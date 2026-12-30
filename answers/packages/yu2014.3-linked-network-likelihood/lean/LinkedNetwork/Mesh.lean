module

public import LinkedNetwork.Interpolation

set_option autoImplicit false

@[expose] public section

namespace LinkedNetwork
noncomputable section
open Finset
open scoped Classical

open Filter Topology

variable {n b v r : ℕ} {R : Rectangle n b v}

lemma mesh_drift (R : Rectangle n b v) (j : Index b v r) :
    drift (R.left j) (R.right j) ≤ mesh r * excess R := by
  rw [drift, one_sub_div (clock_pos _).ne',delta_clock,excess,mul_div_assoc']
  have h := (clock_order (bounds R (nextNode ∘ j))).1
  exact (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sub_le_self _ (clock_pos _).le) (mesh_pos _).le)
    (clock_pos _).le).trans (div_le_div_of_nonneg_left
      (mul_nonneg (mesh_pos _).le (clock_pos _).le) (clock_pos _ ) h)

lemma mesh_mean (R : Rectangle n b v) (j : Index b v r) (i : Fin v) (p : Vertex v) :
    mean (R.right j) i p - mean (R.left j) i p ≤ mesh r * (2 * mean R.u i p) := by
  let l := R.left j
  let u := R.right j
  have a : clock u.dna - clock l.dna ≤ mesh r * clock R.u.dna :=
    (delta_clock R j).trans_le (mul_le_mul_of_nonneg_left
      (sub_le_self _ (clock_pos _).le) (mesh_pos _).le)
  have t : u.time i p - l.time i p ≤ mesh r * R.u.time i p := by
    exact (blend_gap (R.l.time i p) (R.u.time i p) (j (.inr (.inr (.inl (i,p)))))).trans_le
      (mul_le_mul_of_nonneg_left (sub_le_self _ (R.l.nonneg i p)) (mesh_pos _).le)
  have g := (bounds R (nextNode ∘ j)).2.2.1 i p |>.2
  have h := (clock_order (bounds R (node ∘ j))).2
  have z := mul_le_mul a g (u.nonneg i p) (mul_nonneg (mesh_pos _).le (clock_pos _).le)
  have y := mul_le_mul t h (clock_pos l.dna).le (mul_nonneg (mesh_pos _).le (R.u.nonneg _ _))
  change (clock u.dna - clock l.dna) * u.time i p ≤ _ at z
  change (u.time i p - l.time i p) * clock l.dna ≤ _ at y
  change clock u.dna * u.time i p - clock l.dna * l.time i p ≤ mesh r * (2 * (clock R.u.dna * R.u.time i p))
  linarith

lemma mesh_variation (R : Rectangle n b v) (j : Index b v r) (m : ℕ) (a : Action n v) :
    variation (R.left j) (R.right j) m a ≤ mesh r * weight R m a := by
  cases a with
  | shift _ _ => simp [variation,weight]
  | route i _ _ _ =>
    have h : R.u.gamma i - R.l.gamma i ≤ 1 := by linarith [(R.u.valid i).2, (R.l.valid i).1]
    exact (blend_gap _ _ (j (.inr (.inr (.inr i))))).trans_le
      (mul_le_mul_of_nonneg_left h (mesh_pos _).le)
  | travel i p =>
    have h := mul_le_mul_of_nonneg_left (mesh_drift R j) (Nat.cast_nonneg m)
    simp only [variation,weight]
    linarith [mesh_mean R j i p]

lemma mesh_effect (N : Network n v) (R : Rectangle n b v) (j : Index b v r) (m k : ℕ) :
    effect N (R.left j) (R.right j) m k ≤ mesh r * cost N R m k := by
  unfold effect cost
  rw [mul_add]
  apply add_le_add
  · induction schedule N with
    | nil => simp
    | cons a A ih =>
      simp only [List.map_cons,List.sum_cons,mul_add]
      exact add_le_add (mesh_variation R j m a) ih
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (mesh_drift R j) (Nat.cast_nonneg _)

lemma mesh_residual (R : Rectangle n b v) (j : Index b v r) :
    1-(R.left j).dna.refresh / clock (R.right j).dna ≤ 1-R.l.dna.refresh / clock R.u.dna ∧
    0 ≤ 1-(R.left j).dna.refresh / clock (R.right j).dna := by
  have h : R.l.dna.refresh ≤ (R.left j).dna.refresh :=
    (bounds R (node ∘ j)).2.1 (.inl ()) |>.1
  have c := (clock_order (bounds R (nextNode ∘ j))).2
  constructor
  · exact sub_le_sub_left ((div_le_div_of_nonneg_left R.l.dna.positive.le (clock_pos _) c).trans
      (div_le_div_of_nonneg_right h (clock_pos _).le)) _
  · exact sub_nonneg.mpr ((div_le_one (clock_pos _)).mpr
      ((clock_ge _).trans (clock_order (right_order R j)).2))

/-- `thm:mesh` A common tolerance controls the error on every cell of every resolution. -/
theorem Proof.mesh_bound {n b v r : ℕ} (N : Network n v) (R : Rectangle n b v)
    (j : Index b v r) (m k : ℕ) :
    allowance N (R.left j) (R.right j) m k ≤ tolerance N R m k r := by
  obtain ⟨a,h⟩ := mesh_residual R j
  exact add_le_add (add_le_add (budget_le (bounds R (nextNode ∘ j)) m (schedule N))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h a _) (Nat.cast_nonneg _)))
      (mesh_effect N R j m k)

end
end LinkedNetwork
