module
public import BrownianSearch.Rectangle
import Mathlib.Tactic
@[expose] public noncomputable section
namespace BrownianSearch
open Finset
open scoped Classical

theorem stationaryShape (d t m n u : ℝ) (M N D : ℝ → ℝ)
    (hm : 0 < M t) (hn : 0 < N t) (hd : 0 < D t)
    (dm : HasDerivAt M m t) (dn : HasDerivAt N n t) (du : HasDerivAt D u t)
    (least : IsLocalMin (fun x => Real.log (D x) +
      d * (Real.log (N x) - Real.log (M x))) t) :
    u * N t * M t + d * D t * (M t * n - N t * m) = 0 := by
  have eq := least.hasDerivAt_eq_zero
    ((du.log hd.ne').add (((dn.log hn.ne').sub (dm.log hm.ne')).const_mul d))
  field_simp at eq
  linarith

theorem globalFit {X : Type*} [TopologicalSpace X] (A K C : Set X)
    (D Q : X → ℝ) (p : ℝ) (d : ℕ) (pp : 0 < p) (dp : 0 < (d : ℝ))
    (pos : ∀ x ∈ A, 0 < D x ∧ 0 < Q x)
    (rescale : ∀ x ∈ A, ∀ a : ℝ, 0 < a →
      ∃ y ∈ A, D y = a^d * D x ∧ Q y = Q x / a)
    (s : X) (hs : s ∈ A) (fit : Q s = p*d)
    (compact : IsCompact K) (cont : ContinuousOn D K)
    (sub : K ⊆ {x ∈ A | Q x = p*d})
    (cover : ∀ x ∈ A, Q x = p*d → D x ≤ D s → x ∈ K)
    (critical : ∀ x ∈ A, Q x = p*d →
      (∀ y ∈ A, objective p (D x) (Q x) ≤ objective p (D y) (Q y)) → x ∈ C)
    (stop : ¬ ∃ y ∈ C, D y < D s) :
    ∀ y ∈ A, objective p (D s) (Q s) ≤ objective p (D y) (Q y) := by
  have ex := attained {x ∈ A | Q x = p*d} K D s ⟨hs,fit⟩ compact sub
    (fun y h => cover y h.1 h.2) cont
  obtain ⟨x, ⟨hx, fx⟩, least⟩ := ex
  have whole (y : X) (hy : y ∈ A) :
      objective p (D x) (Q x) ≤ objective p (D y) (Q y) := by
    let a := Q y / (p*d)
    have hq := (pos y hy).2
    have pa : 0 < a := by unfold a; positivity
    have id : Q y = p*d*a := (mul_div_cancel₀ _ (mul_pos pp dp).ne').symm
    obtain ⟨z, hz, dz, qz⟩ := rescale y hy a pa
    have fz : Q z = p*d := by rw [qz, id, mul_div_cancel_right₀ _ pa.ne']
    have first := (compareScores p _ _ (p*d) pp (pos x hx).1 (pos z hz).1).mpr
      (least z (show z ∈ {x ∈ A | Q x = p*d} from ⟨hz, fz⟩))
    rw [fx]
    refine first.trans ?_
    rw [← fz, dz, qz]
    by_cases ne : a = 1
    · simp [ne]
    simpa [unitCost] using
      (scaleFit p (D y) (Q y) a 1 d pp dp (pos y hy).1 pa one_pos id ne).le
  have e : D s ≤ D x := le_of_not_gt fun h => stop ⟨x, critical x hx fx whole, h⟩
  intro y hy
  refine le_trans ?_ (whole y hy)
  rw [fit, fx]
  exact (compareScores _ _ _ _ pp (pos s hs).1 (pos x hx).1).mpr e

theorem family (u : ℝ) (lo : 0 ≤ u) (hi : u ≤ 1) :
    0 < 2-u*(1-u) ∧
    (2-u*(1-u)) + (1/2)*(u*(1-u)) + (1/2)*(u*(1-u)) = 2 ∧
    (1:ℝ)/(1/2)+1/(1/2)+(4+(u-u)^2)/2 = 6 ∧
    (1:ℝ)/2 * (1/2) * 2 = 1/2 ∧ 0 ≤ u/2 ∧ 0 ≤ (1-u)/2 := by
  refine ⟨by nlinarith [sq_nonneg (u-1/2)], by ring, by ring, by norm_num, by linarith,
    by linarith⟩

theorem onlyCherry (a b c : ℝ)
    (triangle : c ≤ 2*(a+b)) (hit : 2*a < (b+c-a)/2) : (a+c-b)/2 ≤ 2*b := by
  linarith

end BrownianSearch
