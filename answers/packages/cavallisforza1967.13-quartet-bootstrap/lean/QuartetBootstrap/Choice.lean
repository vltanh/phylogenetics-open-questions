module
public import QuartetBootstrap.Fit
public import QuartetBootstrap.Variance
import Mathlib.Tactic
@[expose] public noncomputable section
namespace QuartetBootstrap
open Finset
open scoped Classical

theorem first_accept {X : Type} (step : X → Option X) (stop : X → X → Bool)
    (n : ℕ) (x z : X) :
    iterateFit step stop n x = some z ↔ Accepted step stop n x z := by
  constructor
  · induction n generalizing x with
    | zero => simp [iterateFit]
    | succ n ih =>
      rw [iterateFit]
      split
      · simp
      · rename_i y h
        cases eq : stop x y
        · exact fun a => Accepted.next h eq (ih y a)
        · simp only [ite_true,Option.some.injEq]
          rintro rfl
          exact Accepted.last h eq
  · intro a
    induction a with
    | last h s => simp [iterateFit,h,s]
    | next h l _ ih => simp [iterateFit,h,l,ih]

theorem choice {X : Type} (score : X → ℝ) (xs : List X) :
    (chooseFit score xs = none ∧ xs = []) ∨
      ∃ p x q, xs = p ++ x :: q ∧ chooseFit score xs = some x ∧
      (∀ y ∈ p, score y < score x) ∧ (∀ y ∈ q, score y ≤ score x) := by
  induction xs with
  | nil => exact Or.inl ⟨rfl,rfl⟩
  | cons a xs ih =>
    right
    rcases ih with ⟨_,rfl⟩|⟨p,x,q,rfl,c,l,r⟩
    · exact ⟨[],a,[],rfl,rfl,by simp,by simp⟩
    rw [chooseFit,c]
    by_cases le : score x ≤ score a
    · refine ⟨[],a,p ++ x :: q,rfl,by simp [le],by simp,?_⟩
      intro y hy
      rcases List.mem_append.mp hy with h|h
      · exact le_trans (l y h).le le
      rcases List.mem_cons.mp h with eq|h
      · exact eq.symm ▸ le
      exact (r y h).trans le
    · refine ⟨a :: p,x,q,rfl,by simp [le],?_,r⟩
      simpa [lt_of_not_ge le] using l

theorem successful_law {Ω : Type} [Fintype Ω] (law : WeightedLaw Ω)
    (valid : Ω → Prop) [DecidablePred valid]
    (pos : 0 < ∑ s, if valid s then law.mass s else 0) :
    ∃ u : WeightedLaw Ω, ∀ s,
      u.mass s = (if valid s then law.mass s else 0) /
        (∑ j, if valid j then law.mass j else 0) := by
  let v (s : Ω) := if valid s then law.mass s else 0
  refine ⟨⟨fun s => v s / ∑ j, v j,?_,?_⟩,fun _ => rfl⟩
  · intro s
    exact div_nonneg (by unfold v; split; exact law.nonnegative _; exact le_rfl) pos.le
  · rw [← sum_div,div_self pos.ne']

theorem optional_dimension {Ω : Type} [Fintype Ω] (law : WeightedLaw Ω)
    (x : Ω → Option ℝ) (hp : 0 < mean law (fun s => if (x s).isSome then 1 else 0)) :
    let p := mean law (fun s => if (x s).isSome then 1 else 0)
    let y := fun s => (x s).getD 0
    let m := mean law y / p
    let v := mean law (fun s => if (x s).isSome then (y s - m)^2 else 0) / p
    variance law y = p * v + p * (1-p) * m^2 := by
  let select (s : Ω) : Option Split := if (x s).isSome then some 0 else none
  let y (s : Ω) := (x s).getD 0
  have h (g : Ω → ℝ) : extension select g 0 = fun s => if (x s).isSome then g s else 0 := by
    funext s
    cases eq : x s <;> simp [select,extension,eq]
  have hy : extension select y 0 = y := by
    funext s
    cases eq : x s <;> simp [select,extension,eq,y]
  have p : splitProbability law select 0 = mean law (fun s => if (x s).isSome then 1 else 0) :=
    congrArg (mean law) (h _)
  have v := split_variance law select y 0 (by rw [p]; exact hp)
  rw [hy,p] at v
  simpa only [h] using v

end QuartetBootstrap
