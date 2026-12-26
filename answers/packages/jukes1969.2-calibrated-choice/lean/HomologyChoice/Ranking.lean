module
public import HomologyChoice.Cut
public import HomologyChoice.Power
import Mathlib.Tactic
@[expose] public noncomputable section
namespace HomologyChoice
open Finset
open scoped Classical

variable {X I : Type} [Fintype X] [Fintype I]

omit [Fintype X] in
private lemma monotone_cut (s : X → ℝ) (c r : ℝ) (hr : rule (test s c r)) :
    ordered s (test s c r) := by
  intro x y h
  rcases lt_trichotomy (s x) c with a | a | a
  · exact le_trans (by simp [test, a.not_gt, a.ne] : test s c r x ≤ 0) (hr y).1
  · rcases (a ▸ h : c ≤ s y).eq_or_lt with b | b
    · simp [test, a, ← b]
    · exact (hr x).2.trans (by simp [test,b])
  · simp [test, a, a.trans_le h]

theorem compatible (p q s r : X → ℝ) (hp : law p) (hq : law q)
    (pos : ∀ x, 0 < p x) (rat : ∀ x, q x = p x*r x)
    (ok : agrees r s) : optimalScore p q s := by
  intro b hb hb'
  rcases hb'.eq_or_lt with e | e
  · subst b
    refine ⟨fun _ => 1, fun _ => ⟨zero_le_one,le_rfl⟩, fun _ _ _ => le_rfl,
      by simp [mean,hp.2], ?_⟩
    intro g hg _
    apply sum_le_sum
    exact fun x _ => mul_le_mul_of_nonneg_left (hg x).2 (hq.1 x)
  obtain ⟨c,t,⟨z,rfl⟩,cut,mass⟩ := calibrate p s hp b hb e
  refine ⟨_, cut.1, monotone_cut _ _ _ cut.1, mass.le, ?_⟩
  intro g hg budget
  have nn : 0 ≤ r z := nonneg_of_mul_nonneg_right ((rat z) ▸ hq.1 z) (pos z)
  apply optimal p q _ g (r z) nn cut.1 hg (budget.trans mass.ge)
  · intro x h
    rw [rat, mul_comm (r z)] at h
    exact cut.2.1 x (ok _ _ ((mul_lt_mul_iff_right₀ (pos x)).mp h))
  · intro x h
    rw [rat, mul_comm (r z)] at h
    exact cut.2.2 x (ok _ _ ((mul_lt_mul_iff_right₀ (pos x)).mp h))

theorem necessary (p q s r : X → ℝ) (hp : law p) (hq : law q)
    (pos : ∀ x, 0 < p x) (rat : ∀ x, q x = p x*r x)
    (opt : optimalScore p q s) : agrees r s := by
  intro x y h
  let k := (r x+r y)/2
  have hk : 0 ≤ k := by
    have a : 0 ≤ r x := nonneg_of_mul_nonneg_right ((rat x) ▸ hq.1 x) (pos x)
    unfold k
    linarith
  let f := fun i => if k * p i < q i then (1:ℝ) else 0
  have hf : rule f := by intro i; unfold f; split <;> simp
  have high : ∀ i, k * p i < q i → f i = 1 := fun i hi => ite_eq_left hi
  have low : ∀ i, q i < k * p i → f i = 0 := fun i hi => ite_eq_right hi.not_gt
  have lo : 0 ≤ mean p f := sum_nonneg fun i _ => mul_nonneg (hp.1 i) (hf i).1
  have hi : mean p f ≤ 1 := calc
    _ ≤ ∑ i, p i := sum_le_sum fun i _ => mul_le_of_le_one_right (hp.1 i) (hf i).2
    _ = 1 := hp.2
  obtain ⟨g,hg,sort,sz,win⟩ := opt _ lo hi
  have eq := (optimal p q _ _ k hk hf hg sz high low).antisymm (win f hf le_rfl)
  have agree := ((equality p q _ _ k hk hf hg sz high low).mp eq).2
  have small : q x < k*p x := by
    rw [rat, mul_comm k]
    exact mul_lt_mul_of_pos_left (by unfold k; linarith) (pos x)
  have large : k*p y < q y := by
    rw [rat, mul_comm k]
    exact mul_lt_mul_of_pos_left (by unfold k; linarith) (pos y)
  by_contra! rev
  have wrong := sort y x rev
  rw [agree y large.ne', agree x small.ne, high y large, low x small] at wrong
  norm_num at wrong

omit [Fintype X] in
theorem common_score (r : I → X → ℝ) :
    (∃ s, ∀ i, agrees (r i) s) ↔
      ∀ i j x y, r i x < r i y → r j x ≤ r j y := by
  constructor
  · rintro ⟨s,h⟩ i j x y hi
    exact le_of_not_gt fun hj => (h i x y hi).asymm (h j y x hj)
  · intro h
    refine ⟨fun x => ∑ i, r i x, ?_⟩
    intro i x y lt
    exact sum_lt_sum (fun j _ => h i j x y lt) ⟨i,mem_univ _,lt⟩

end HomologyChoice
