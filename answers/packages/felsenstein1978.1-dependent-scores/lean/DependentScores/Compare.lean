module
public import DependentScores.Path
public import DependentScores.Limit
import Mathlib.Tactic
@[expose] public noncomputable section
namespace DependentScores
open Finset
open scoped Classical

variable {X : Type} [Fintype X]

variable {K : X → X → ℝ} {p g h : X → ℝ}

open Filter Topology

theorem bridge (po : poisson K p g h) (n : ℕ) (f : ℝ → X → ℝ) :
    path K p g n f = run K p h n (fun t => f (total p g h n t) t.last) := by
  induction n generalizing f with
  | zero => simp [path,run,initial,total]
  | succ n ih =>
    rw [path,run,ih]
    unfold push
    congr 1
    funext t
    apply sum_congr rfl
    intro y _
    dsimp only
    rw [(cumulative po n t.start t y).2]
    rfl

theorem one_rival (m : Model K p) (sol : ∀ g, ∃ h, poisson K p g h) (g : X → ℝ) :
    Tendsto (oneRisk K p g) atTop (𝓝 0) ↔ 0 < avg p g := by
  obtain ⟨h,po⟩ := sol g
  have eq : oneRisk K p g = fun n => run K p h n (event fun t => total p g h n t < 1) := by
    funext n
    exact bridge po n (fun s _ => if s < 1 then 1 else 0)
  rw [eq]
  exact criterion m g h

variable {I : Type}

theorem projection (K : X → X → ℝ) (p : X → ℝ) (G : X → I → ℝ)
    (i : I) (n : ℕ) (f : ℝ → X → ℝ) :
    path K p G n (fun s x => f (s i) x) = path K p (fun x => G x i) n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [path,path,← ih]
    rfl

theorem path_mono (m : Model K p) (G : X → I → ℝ) (n : ℕ)
    {f r : (I → ℝ) → X → ℝ} (le : ∀ s x, f s x ≤ r s x) :
    path K p G n f ≤ path K p G n r := by
  induction n generalizing f r with
  | zero => exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (le _ _) (m.prob.1 x)
  | succ n ih =>
    rw [path,path]
    apply ih
    intro s x
    exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (le _ _) ((m.rows x).1 y)

variable [Fintype I]

theorem path_sum (K : X → X → ℝ) (p : X → ℝ) (G : X → I → ℝ)
    (n : ℕ) (f : I → (I → ℝ) → X → ℝ) :
    path K p G n (fun s x => ∑ i, f i s x) = ∑ i, path K p G n (f i) := by
  induction n generalizing f with
  | zero =>
    simp only [path,mul_sum]
    rw [sum_comm]
  | succ n ih =>
    let r := fun i s x => ∑ y, K x y * f i (s + G x) y
    simp only [path]
    rw [← ih r]
    congr 1
    funext s x
    simp only [r,mul_sum]
    rw [sum_comm]

theorem sandwich (m : Model K p) (G : X → I → ℝ) (n : ℕ) :
    (∀ i, oneRisk K p (fun x => G x i) n ≤ risk K p G n) ∧
    risk K p G n ≤ ∑ i, oneRisk K p (fun x => G x i) n := by
  have eq (i) := (projection K p G i n (fun s _ => if s < 1 then 1 else 0)).symm
  unfold oneRisk risk
  simp_rw [eq]
  constructor
  · intro i
    apply path_mono m
    intro s _
    by_cases e : s i < 1
    · simp [e,show ∃ j, s j < 1 from ⟨i,e⟩]
    simp [e]
    split <;> norm_num
  rw [← path_sum K p G n (fun i s _ => if s i < 1 then 1 else 0)]
  apply path_mono m
  intro s _
  have nn (i : I) (_ : i ∈ univ) : (0:ℝ) ≤ if s i < 1 then 1 else 0 :=
    ite_nonneg zero_le_one le_rfl
  split
  next h =>
    obtain ⟨i,hi⟩ := h
    simpa only [hi,ite_true] using single_le_sum nn (mem_univ i)
  exact sum_nonneg nn

omit [Fintype I] in
theorem risk_nn (m : Model K p) (G : X → I → ℝ) (n : ℕ) :
    0 ≤ risk K p G n := by
  have zero (k : ℕ) : path K p G k (fun _ _ => 0) = 0 := by
    induction k with
    | zero => simp [path]
    | succ k ih => simpa [path] using ih
  apply le_trans (zero n).ge
  apply path_mono m
  intro s x
  split <;> norm_num

theorem one_nn (m : Model K p) (sol : ∀ g, ∃ h, poisson K p g h) (f : X → ℝ) (n : ℕ) :
    0 ≤ oneRisk K p f n := by
  obtain ⟨u,po⟩ := sol f
  unfold oneRisk
  rw [bridge po]
  apply le_trans (run_const m u n 0).ge
  exact run_mono m u n (fun _ => ite_nonneg zero_le_one le_rfl)

theorem score_criterion (m : Model K p) (sol : ∀ g, ∃ h, poisson K p g h) (G : X → I → ℝ) :
    Tendsto (risk K p G) atTop (𝓝 0) ↔ ∀ i, 0 < avg p (fun x => G x i) := by
  constructor
  · intro lim i
    apply (one_rival m sol _).mp
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
      (one_nn m sol _) (fun n => (sandwich m G n).1 i)
  intro gaps
  have limits (i) := (one_rival m sol (fun x => G x i)).mpr (gaps i)
  have lim : Tendsto (fun n => ∑ i, oneRisk K p (fun x => G x i) n) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum univ (fun i _ => limits i)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
    (risk_nn m G) (fun n => (sandwich m G n).2)

theorem summable_risk (m : Model K p) (sol : ∀ g, ∃ h, poisson K p g h) (G : X → I → ℝ)
    (gaps : ∀ i, 0 < avg p (fun x => G x i)) : Summable (risk K p G) := by
  have each (i) : Summable (oneRisk K p (fun x => G x i)) := by
    obtain ⟨u,po⟩ := sol (fun x => G x i)
    have e : oneRisk K p (fun x => G x i) = fun n =>
        run K p u n (event fun t => total p (fun x => G x i) u n t < 1) := by
      funext n
      exact bridge po n (fun s _ => if s < 1 then 1 else 0)
    rw [e]
    exact strict_success m _ _ (gaps i)
  apply Summable.of_nonneg_of_le (risk_nn m G) (fun n => (sandwich m G n).2)
  exact summable_sum fun i _ => each i

end DependentScores
