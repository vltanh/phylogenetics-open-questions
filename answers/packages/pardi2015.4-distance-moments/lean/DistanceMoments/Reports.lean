module

public import DistanceMoments.Inference
public import DistanceMoments.Matching
public import DistanceMoments.Topology

set_option autoImplicit false

@[expose] public section

namespace DistanceMoments
noncomputable section
open Finset

variable {X H K A : Type} [Fintype H] [Fintype K] [Fintype A] [DecidableEq A]
    {p : H → ℝ} {q : K → ℝ} {Z : Switch H → Metric X} {W : Switch K → Metric X}
    {record : Metric X → A} {decode : A → Metric X} {η : ℝ} {base : A → ℝ}

omit [Fintype K] in
lemma clean_expect (record : Metric X → A) (p : H → ℝ) (Z : Switch H → Metric X) (f : A → ℝ) :
    ∑ a, clean record p Z a * f a = expect p (fun s => f (record (Z s))) := by
  classical
  simp only [clean,expect,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  simp

/-- `prop:reports` Contaminated distance observations define a positive probability mass. -/
theorem Proof.positive_reports {X H A : Type} [Fintype H] [Fintype A] [DecidableEq A]
    (record : Metric X → A) (p : H → ℝ) (hp : Interior p)
    (Z : Switch H → Metric X) (η : ℝ) (hη : 0 < η) (u : η < 1)
    (base : A → ℝ) (hb : PositiveMass base) :
    PositiveMass (reports η base record p Z) := by
  refine ⟨fun a => ?_,?_⟩
  · have k : 0 ≤ clean record p Z a :=
      sum_nonneg (fun s _ => mul_nonneg (hp.weight_pos s).le (by dsimp only; split <;> norm_num))
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_pos.mpr u).le k) (mul_pos hη (hb.1 a))
  have t : ∑ a, clean record p Z a = 1 := by
    simpa [expect_const] using clean_expect record p Z (fun _ => 1)
  simp only [reports,sum_add_distrib,← mul_sum,t,hb.2]
  ring

omit [Fintype A] in
lemma equal_reports (u : η < 1) :
    reports η base record p Z = reports η base record q W ↔ clean record p Z = clean record q W := by
  refine ⟨fun b => funext fun a => ?_,fun e => funext fun a => by rw [reports,reports,e]⟩
  exact mul_left_cancel₀ (sub_pos.mpr u).ne' (add_right_cancel (congrFun b a))

lemma report_law (u : η < 1) (b : reports η base record p Z = reports η base record q W)
    (i : ∀ s, decode (record (Z s)) = Z s) (j : ∀ s, decode (record (W s)) = W s) :
    ∀ f : Metric X → ℝ, expect p (fun s => f (Z s)) = expect q (fun s => f (W s)) := by
  intro f
  have a := clean_expect record p Z (fun a => f (decode a))
  have t := clean_expect record q W (fun a => f (decode a))
  rw [(equal_reports u).mp b] at a
  simpa only [i,j] using a.symm.trans t

/-- `lem:code` The disjoint union of the candidate switch sets provides an exact alphabet. -/
theorem Proof.coding {X I : Type} [Nonempty I] {H : I → Type}
    (Z : ∀ i, Switch (H i) → Metric X) :
    ∃ (record : Metric X → Σ i, Switch (H i)) (decode : (Σ i, Switch (H i)) → Metric X),
      ∀ i s, decode (record (Z i s)) = Z i s := by
  classical
  let g (a : Σ i, Switch (H i)) := Z a.1 a.2
  have u (D : Metric X) : ∃ a, (∃ b, g b = D) → g a = D := by
    by_cases h : ∃ b, g b = D
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    exact ⟨⟨Classical.arbitrary I,fun _ => false⟩,fun k => False.elim (h k)⟩
  exact ⟨fun D => (u D).choose,g,fun i s => (u _).choose_spec ⟨⟨i,s⟩,rfl⟩⟩

/-- `cor:alias` Exact codes preserve the full weighted graph equivalence class. -/
theorem Proof.report_fiber {X V E H V' E' J A : Type}
    [Fintype E] [DecidableEq E] [Fintype H] [Fintype E'] [DecidableEq E'] [Fintype J]
    [Fintype A] [DecidableEq A]
    (N : Cactus X V E H) (M : Cactus X V' E' J) (n : N.valid) (m : M.valid)
    (L : E → ℝ) (R : E' → ℝ) (l : ∀ e, 0 < L e) (r : ∀ e, 0 < R e)
    (F : Switch H → X × X → List E) (G : Switch J → X × X → List E')
    (u : N.DisplayPaths F) (v : M.DisplayPaths G)
    (p : H → ℝ) (q : J → ℝ) (hp : Interior p) (hq : Interior q)
    (record : Metric X → A) (decode : A → Metric X)
    (i : ∀ s, decode (record (displayMetric L F s)) = displayMetric L F s)
    (j : ∀ s, decode (record (displayMetric R G s)) = displayMetric R G s)
    (η : ℝ) (hη : η < 1) (base : A → ℝ) :
    reports η base record p (displayMetric L F) = reports η base record q (displayMetric R G) ↔
      N.Concordant M L R p q := by
  have c := Proof.network N M n m L R l r F G u v p q hp hq
  refine ⟨fun d => c.mp (law_moments (report_law hη d i j)),fun d => ?_⟩
  exact (equal_reports hη).mpr
    (funext fun y => d.law n u v (fun D => if record D = y then 1 else 0))

/-- `thm:risk` Squared loss uniquely minimizes population risk at the reported law. -/
theorem Proof.brier {A : Type} [Fintype A] [DecidableEq A] (P Q : A → ℝ) (h : PositiveMass P) :
    risk P Q - risk P P = ∑ b, (Q b - P b)^2 ∧ (P ≠ Q → risk P P < risk P Q) := by
  have a : risk P Q - risk P P = ∑ b, (Q b - P b)^2 := by
    simp only [risk,loss,mul_sum,← sum_sub_distrib]
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    have l (a : A) :
        P a * (Q b - if a = b then 1 else 0)^2 - P a * (P b - if a = b then 1 else 0)^2 =
        P a * (Q b ^ 2 - P b ^ 2) - (if a = b then 2 * P a * (Q b - P b) else 0) := by
      split <;> ring
    simp only [l,sum_sub_distrib,← sum_mul,h.2,Fintype.sum_ite_eq']
    ring
  refine ⟨a,fun b => sub_pos.mp ?_⟩
  rw [a]
  obtain ⟨c,m⟩ := Function.ne_iff.mp b
  exact sum_pos' (fun _ _ => sq_nonneg _) ⟨c,mem_univ _,sq_pos_of_ne_zero (sub_ne_zero.mpr m.symm)⟩

end
end DistanceMoments
