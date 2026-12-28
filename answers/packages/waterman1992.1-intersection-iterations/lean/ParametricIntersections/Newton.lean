module
public import ParametricIntersections.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace ParametricIntersections
open Finset
open scoped Classical

theorem contraction (f g : Form) (x : ℚ) (hb : 0 < f.b) (hc : 0 < g.b)
    (pos : 0 < f.eval x) (win : g.eval x ≤ f.eval x) :
    4 * g.potential f.root ≤ f.potential x := by
  have a : (0:ℚ) < f.b := by exact_mod_cast hb
  have b : (0:ℚ) < g.b := by exact_mod_cast hc
  have e : (f.b:ℚ) * g.eval f.root =
      (f.b:ℚ) * g.eval x - g.b * f.eval x := by
    unfold Form.eval Form.root
    field_simp
    ring
  apply le_of_mul_le_mul_left _ a
  unfold Form.potential
  have h := mul_le_mul_of_nonneg_left win (show (0:ℚ) ≤ 4*g.b*f.b by positivity)
  have p := mul_nonneg (sq_nonneg ((f.b:ℚ)-2*g.b)) pos.le
  linear_combination h + 4 * (g.b:ℚ) * e + p

lemma positive_units (f g : Form) (hb : 0 < f.b) (hc : 0 < g.b)
    (pos : 0 < g.eval f.root) : 1 ≤ (f.b:ℚ) * g.potential f.root := by
  have a : (0:ℚ) < f.b := by exact_mod_cast hb
  have e : (f.b:ℚ) * g.eval f.root = ((g.b * f.a - g.a*f.b : ℤ) : ℚ) := by
    unfold Form.eval Form.root
    push_cast
    field_simp
  have q : 0 < g.b * f.a - g.a * f.b := by
    exact_mod_cast (e ▸ mul_pos a pos : (0:ℚ) < ((g.b * f.a - g.a * f.b : ℤ) : ℚ))
  have h : (1:ℚ) ≤ ((g.b * f.a - g.a * f.b : ℤ) : ℚ) := by exact_mod_cast (show (1 : ℤ) ≤ g.b * f.a - g.a * f.b by omega)
  unfold Form.potential
  rw [mul_left_comm, e]
  exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast (show 1 ≤ g.b from hc)) h

lemma descent {s : Set Form} {q : ℕ} (r : PositiveRun s q) (j : ℕ) (hj : j ≤ q) :
    4^j * (r.selected j).potential (r.point j) ≤
      (r.selected 0).potential (r.point 0) := by
  induction j with
  | zero => simp
  | succ k ih =>
    have hk : k < q := hj
    obtain ⟨_,b,p,win⟩ := r.wins k hk.le
    obtain ⟨mem,c,_⟩ := r.wins (k+1) hj
    rw [r.next k hk,pow_succ,mul_assoc]
    exact (mul_le_mul_of_nonneg_left
      (contraction _ _ _ b c p (win _ mem)) (by positivity)).trans (ih hk.le)

lemma small {a : ℤ} {A : ℕ} (h : a.natAbs ≤ A) : |(a:ℚ)| ≤ A := by
  rw [← Int.cast_abs,← Int.natCast_natAbs]
  exact_mod_cast h

theorem general_bound {s : Set Form} {A B q : ℕ}
    (hsize : ∀ f ∈ s, f.a.natAbs ≤ A ∧ f.b.natAbs ≤ B)
    (run : PositiveRun s q) :
    4 ^ q ≤ A * B ^ 2 * (B + 1) := by
  have hfinal : 1 ≤ (B:ℚ) * (run.selected q).potential (run.point q) := by
    obtain ⟨_,b,pos,_⟩ := run.wins q le_rfl
    obtain ⟨f,hf,fp,e⟩ : ∃ f ∈ s, 0 < f.b ∧ run.point q = f.root := by
      cases q with
      | zero => exact run.first
      | succ j =>
        have h := run.wins j (by omega)
        exact ⟨_,h.1,h.2.1,run.next j (by omega)⟩
    rw [e] at pos ⊢
    have h := (le_abs_self _).trans (small (hsize f hf).2)
    have bp : (0:ℚ) < (run.selected q).b := by exact_mod_cast b
    exact (positive_units _ _ fp b pos).trans
      (mul_le_mul_of_nonneg_right h (mul_nonneg bp.le pos.le))
  obtain ⟨f,hf,fp,e⟩ := run.first
  have hstart : |run.point 0| ≤ (A:ℚ) := by
    have b : (1:ℚ) ≤ f.b := by exact_mod_cast (show 1 ≤ f.b from fp)
    rw [e,Form.root,abs_div,abs_of_pos (by linarith : (0:ℚ)< f.b),div_le_iff₀ (by linarith)]
    exact (small (hsize f hf).1).trans (le_mul_of_one_le_right (by positivity) b)
  obtain ⟨h0,b0,pos0,_⟩ := run.wins 0 (Nat.zero_le _)
  obtain ⟨a,c⟩ := hsize _ h0
  have hupper : (run.selected 0).potential (run.point 0) ≤ B * ((B:ℚ)*A + A) := by
    refine mul_le_mul ((le_abs_self _).trans (small c)) ?_ pos0.le (by positivity)
    apply sub_le_iff_le_add.mpr
    have l := (le_abs_self _).trans ((abs_mul _ _).le.trans
      (mul_le_mul (small c) hstart (abs_nonneg _) (by positivity)))
    linarith [abs_le.mp (small a)]
  have h : (4:ℚ)^q ≤ A*(B:ℚ)^2*(B+1) := by
    calc
      _ ≤ 4^q * (B * (run.selected q).potential (run.point q)) :=
        le_mul_of_one_le_right (by positivity) hfinal
      _ ≤ B * (B * ((B:ℚ)*A + A)) := by
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left ((descent run q le_rfl).trans hupper) (by positivity)
      _ = _ := by ring
  exact_mod_cast h

theorem integer_run_bound (s : Set Form) (A B q : ℕ)
    (_hA : 1 ≤ A) (_hB : 1 ≤ B) (_hs : s.Finite) (_hzero : Form.mk 0 0 ∈ s)
    (hsize : ∀ f ∈ s, f.a.natAbs ≤ A ∧ f.b.natAbs ≤ B)
    (run : PositiveRun s q) :
    4 ^ q ≤ A * B ^ 2 * (B + 1) := by
  exact general_bound hsize run

lemma cross_eval (f g : Form) (hb : 0 < f.b) :
    (f.b:ℚ) * g.eval f.root = f.cross g := by
  have a : (0:ℚ) < f.b := by exact_mod_cast hb
  unfold Form.eval Form.root Form.cross
  push_cast
  field_simp

theorem spaced_run {s : Set Form} {δ D q : ℕ} (h : Spacing s δ D)
    (r : PositiveRun s (q+1)) (far : Far r) : 4^q ≤ D := by
  have space (f g : Form) (hf : f ∈ s) (hg : g ∈ s) (hb : 0 < f.b)
      (he : 0 < g.eval f.root) :
      (δ:ℚ) ≤ f.b*g.eval f.root ∧ (f.b:ℚ)*g.eval f.root ≤ δ * (D:ℚ) := by
    have hc : 0 < f.cross g := by
      have e : (0:ℚ) < f.b * g.eval f.root := mul_pos (by exact_mod_cast hb) he
      rw [cross_eval _ _ hb] at e
      exact_mod_cast e
    rw [cross_eval _ _ hb]
    exact_mod_cast h.2 f hf g hg hc
  have start : (r.selected 0).potential (r.point 0) ≤ (δ:ℚ)*D := by
    obtain ⟨f,hf,b,e,win⟩ := far
    obtain ⟨hg,_,p,_⟩ := r.wins 0 (by omega)
    rw [e] at p ⊢
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast win _ hg :
      ((r.selected 0).b:ℚ) ≤ f.b) p.le).trans (space _ _ hf hg b p).2
  have last : (δ:ℚ) ≤ (r.selected q).potential (r.point q) := by
    obtain ⟨hf,b,p,win⟩ := r.wins q (by omega)
    obtain ⟨hg,c,hp,_⟩ := r.wins (q+1) le_rfl
    rw [r.next _ (lt_add_one q)] at hp
    apply (space _ _ hf hg b hp).1.trans
    apply mul_le_mul_of_nonneg_left _ (by exact_mod_cast b.le)
    have lp : (0:ℚ) < (r.selected q).b := by exact_mod_cast b
    have step : (r.selected q).root < r.point q := by
      unfold Form.root
      rw [div_lt_iff₀ lp]
      unfold Form.eval at p
      nlinarith
    apply le_trans _ (win _ hg)
    unfold Form.eval
    exact sub_le_sub (mul_le_mul_of_nonneg_left step.le (by exact_mod_cast c.le)) le_rfl
  have compare := (mul_le_mul_of_nonneg_left last (show 0 ≤ (4:ℚ)^q by positivity)).trans
    ((descent r q (by omega)).trans start)
  rw [mul_comm (4^q:ℚ)] at compare
  have hd : (0:ℚ) < δ := by exact_mod_cast h.1
  exact_mod_cast le_of_mul_le_mul_left compare hd

end ParametricIntersections
