module
public import DoubleHits.Response
public import DoubleHits.Turnover
import Mathlib.Tactic
@[expose] public noncomputable section
namespace DoubleHits
open Finset
open scoped Classical

variable {K : Type} [Fintype K]

theorem projected (a q h l b : ℝ) (balance : mix q h l = b + (1-b)*a)
    (P : K → K → ℝ) (f : Bool → K → ℝ) (z : ℝ) (k : K) :
    start z (response q h l ((1-b)*a) P f) k =
      mix b (start z f k) (start a f k) +
        z*q * (avg (P k) (start h f) - start h f k) := by
  simp only [start,response,ite_true,Bool.false_eq_true,ite_false]
  dsimp only [mix] at *
  linear_combination z * (f true k - f false k) * balance

theorem suffices_rates (a q h l b : ℝ) (balance : mix q h l = b + (1-b)*a)
    (P : K → K → ℝ) (g : K → ℝ) (n : ℕ) :
    (start a (value q h l ((1-b)*a) P g n),start h (value q h l ((1-b)*a) P g n)) =
      reduced (a*q) (h*q) b P g n := by
  induction n with
  | zero => simp only [value,reduced]; congr 1 <;> funext x <;> simp [start,mix] <;> ring
  | succ n ih =>
    have mx (x : ℝ) : mix b x x = x := by unfold mix; ring
    rw [value,reduced,← ih]
    apply Prod.ext <;> funext x <;> simp only [projected a q h l b balance,mx]

theorem equal_retention (a q b : ℝ) (P : K → K → ℝ) (g : K → ℝ) (n : ℕ) :
    perSite a q b P g n = (reduced (a*q) ((b+(1-b)*a)*q) b P g n).1 := by
  let h := b+(1-b)*a
  have eq : mix q h h = h := by unfold mix; ring
  rw [← suffices_rates a q h h b eq]
  have e : tag a q b P g n = value q h h ((1-b)*a) P g n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      let f := value q h h ((1-b)*a) P g n
      have e1 : refresh a b f true = start h f := by
        funext k
        simp only [refresh,start,h,mix]
        ring
      have e2 : refresh a b f false = start ((1-b)*a) f := by
        funext k
        simp only [refresh,start,mix]
        ring
      rw [tag,value,ih]
      change step a q b P f = response q h h ((1-b)*a) P f
      funext t k
      cases t <;> simp [step,response,e1,e2]
  funext k
  simp [perSite,e]

theorem ambiguity (P : K → K → ℝ) (g : K → ℝ) (n : ℕ) :
    possible 12 4 (2/3) (2/3) ∧ possible 12 2 (1/3) (5/6) ∧
    perSite (4/12) (1/4) (1/2) P g n =
      start (2/12) (value (1/2) (1/3) (5/6) (1/12) P g n) := by
  refine ⟨by norm_num [possible],by norm_num [possible],?_⟩
  have h := congrArg Prod.fst (suffices_rates (2/12) (1/2) (1/3) (5/6) (1/2)
    (by norm_num [mix]) P g n)
  rw [equal_retention]
  norm_num at h ⊢
  exact h.symm

end DoubleHits
