module

public import ThinBinets.GapData

set_option autoImplicit false

@[expose] public section

namespace ThinBinets
noncomputable section
open scoped Classical
open Finset Function

variable {X M J : Type}

theorem mean_mono [Fintype X] (p : Law X) {g h : X → ℝ}
    (e : ∀ x, 0 < p.wt x → g x ≤ h x) : p.mean g ≤ p.mean h := by
  apply sum_le_sum
  intro x _
  rcases (p.pos x).eq_or_lt with z|l
  · simp [← z]
  exact mul_le_mul_of_nonneg_left (e x l) l.le

@[simp] theorem mean_const [Fintype X] (p : Law X) (c : ℝ) :
    p.mean (fun _ => c) = c := by
  simp [Law.mean,← sum_mul,p.one]

theorem mean_add [Fintype X] (p : Law X) (g h : X → ℝ) :
    p.mean (fun x => g x + h x) = p.mean g + p.mean h := by
  simp [Law.mean,mul_add,sum_add_distrib]

theorem mean_scale [Fintype X] (p : Law X) (c : ℝ) (g : X → ℝ) :
    p.mean (fun x => c * g x) = c * p.mean g := by
  simp only [Law.mean,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem mean_div [Fintype X] (p : Law X) (c : ℝ) (g : X → ℝ) :
    p.mean (fun x => g x / c) = p.mean g / c := by
  simp only [div_eq_inv_mul,mean_scale]

theorem mean_comm [Fintype X] (p : Law X) (h : X → X → ℝ) :
    (p.mean fun x => p.mean fun y => h x y) = p.mean fun y => p.mean fun x => h x y := by
  simp only [Law.mean,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- `lem:cousins` Replacing each ternary branch by a parallel pair followed by a series split satisfies every ordered cousin test. -/
theorem cousin_test (t : Tree3 X) (x y z : X) (h : t.cousin x y z) :
    query t.triangle.call x y z = 1 := by
  induction t with
  | leaf => exact h.elim
  | node s a b c ha hb hc =>
    rcases h with ⟨hx,hy,hz⟩|⟨hx,hy,hz,h⟩|⟨hx,hy,hz,h⟩|⟨hx,hy,hz,h⟩
    · norm_num [query,hit,Tree3.triangle,Plan.call,hx,hy,hz]
    · simpa [query,Tree3.triangle,Plan.call,hx,hy,hz] using ha h
    · simpa [query,Tree3.triangle,Plan.call,hx,hy,hz] using hb h
    · simpa [query,Tree3.triangle,Plan.call,hx,hy,hz] using hc h

variable [Fintype M] [Fintype J]

theorem has_test {a : M → X} {t : Tree3 X} {p : Probe M}
    (h : p.pattern a t) : 1 ≤ p.test a t.triangle := by
  rw [← mean_const p.law 1]
  apply mean_mono
  rintro ⟨x,y,z⟩ l
  exact (cousin_test t _ _ _ (h x y z l)).symm.le

theorem query_range (f : X → X → Fin 3) (x y z : X) :
    0 ≤ query f x y z ∧ query f x y z ≤ 1 := by
  unfold query hit
  split_ifs <;> norm_num

theorem ties_bound (p : Probe M) (k : ℕ) (f : M → ℕ) : p.ties k f ≤ 1 := by
  rw [← mean_const p.law 1]
  apply mean_mono
  rintro ⟨x,y,z⟩ _
  dsimp
  unfold collision
  split_ifs <;> norm_num

/-- `lem:complete` High payoff in the ternary tree problem yields a high weighted binet score. -/
theorem completeness (B : Batch M X J) (p : Probe M) (k : ℕ) (f : X → ℕ) (t : Tree3 X) :
    2 * B.payoff p k f t - 1 ≤ B.value p t.triangle := by
  let H (j) := if p.pattern (B.tuple j) t ∧ leads (f ∘ B.tuple j) p.first then (1:ℝ)
                else p.ties k (f ∘ B.tuple j) / 2
  have e : B.law.mean (fun j => 2 * H j + (-1)) ≤ B.value p t.triangle := by
    apply mean_mono
    intro j _
    dsimp only [H]
    split
    · rename_i hj
      linarith [has_test hj.1]
    have low : 0 ≤ p.test (B.tuple j) t.triangle := by
      rw [← mean_const p.law 0]
      exact mean_mono p.law (fun _ _ => (query_range _ _ _ _).1)
    linarith [ties_bound p k (f ∘ B.tuple j)]
  rw [mean_add,mean_scale,mean_const] at e
  exact e

/-- `lem:iid` Independent labels score one third for the board query under every common distribution. -/
theorem iid_third (k : ℕ) (d : Law (Board k)) : iid d (query classify) = 1 / 3 := by
  let T (x y : Board k) := hit (classify x y) 0
  let R (x y : Board k) := hit (classify x y) 1
  have id (x y) : T x y + R x y + R y x = 1 := by
    simp only [T,R,hit,classify,comparePair]
    split_ifs <;> norm_num <;> omega
  have key : (d.mean fun x => d.mean fun y => T x y + R x y + R y x) = 1 := by
    simp only [id,mean_const]
  simp only [mean_add] at key
  rw [← mean_comm d R] at key
  unfold iid query
  simp only [mean_div,mean_add,mean_const]
  unfold T R at key
  linarith

end
end ThinBinets
