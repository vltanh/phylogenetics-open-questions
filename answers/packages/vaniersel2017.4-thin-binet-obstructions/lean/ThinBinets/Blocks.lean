module

public import ThinBinets.Ranks
public import ThinBinets.Presentation

set_option autoImplicit false

@[expose] public section

namespace ThinBinets
noncomputable section
open scoped Classical
open Finset Function

variable {X : Type} [Fintype X] {k : ℕ}

theorem block_lt (hk : 0 < k) (f : X → ℕ) (x : X) : block k f x < k := by
  unfold block
  rw [Nat.div_lt_iff_lt_mul (Nat.succ_pos _)]
  have lm := Nat.mod_lt (Fintype.card X) hk
  have h := Nat.mod_add_div (Fintype.card X) k
  rw [Nat.mul_succ]
  have := rank_lt f x
  omega

theorem block_compare (f : X → ℕ) {x y : X} (ne : block k f x ≠ block k f y) :
    block k f x < block k f y ↔ f x < f y := by
  rw [← rank_iff f x y]
  constructor
  · intro h
    exact lt_of_not_ge fun u => not_lt_of_ge (Nat.div_le_div_right u) h
  · intro h
    exact lt_of_le_of_ne (Nat.div_le_div_right h.le) ne

/-- `lem:ties` Each point collides with at most the integer part of the average block size. -/
theorem one_collision {f : X → ℕ} (hf : Injective f) (k : ℕ) (x : X) :
    ∑ y, collision k f x y ≤ (Fintype.card X / k : ℕ) := by
  let b := Fintype.card X / k + 1
  let S := univ.filter fun y => block k f x = block k f y
  let A := univ.filter fun y => x ≠ y ∧ block k f x = block k f y
  have hS : S.card ≤ b := by
    let m (x : X) : Fin b := ⟨Rank f x % b, Nat.mod_lt _ (Nat.succ_pos _)⟩
    suffices Set.InjOn m S by
      rw [← card_image_of_injOn this]
      exact (card_le_univ _).trans_eq (Fintype.card_fin b)
    intro y hy z hz h
    have e : Rank f y / b = Rank f z / b :=
      (mem_filter.mp hy).2.symm.trans (mem_filter.mp hz).2
    apply rank_injective hf
    exact (Nat.mod_add_div _ b).symm.trans
      ((congrArg₂ (· + ·) (show Rank f y % b = Rank f z % b from congrArg Fin.val h)
        (congrArg (b * ·) e)).trans (Nat.mod_add_div _ b))
  have hA : A.card < S.card := by
    refine card_lt_card ⟨fun y hy => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2.2⟩,?_⟩
    intro sub
    exact (mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ x,rfl⟩))).2.1 rfl
  have h : A.card ≤ Fintype.card X / k := Nat.lt_succ_iff.mp (lt_of_lt_of_le hA hS)
  simpa [collision,A,← sum_filter] using (Nat.cast_le (α := ℝ)).mpr h

/-- `lem:mass` The total ordered collision mass is at most the squared population divided by the block count. -/
theorem total_collision {f : X → ℕ} (hf : Injective f) (hk : 0 < k) :
    ∑ x, ∑ y, collision k f x y ≤ loss X k := by
  have h : ((Fintype.card X / k : ℕ) : ℝ) ≤ (Fintype.card X : ℝ) / k := by
    apply (le_div_iff₀ (by positivity : (0:ℝ) < k)).mpr
    exact_mod_cast Nat.div_mul_le_self (Fintype.card X) k
  refine (sum_le_sum fun x _ => (one_collision hf k x).trans h).trans_eq ?_
  simp [loss,pow_two,mul_div_assoc]

theorem flat_ok {t : Plan X} {f g : X → ℕ} (h : Represents t f g) {x y : X}
    (a : block k f x ≠ block k f y) (b : block k g x ≠ block k g y) :
    flat k f g x y = t.call x y := by
  rw [h.2.2]
  simp [flat, comparePair,block_compare f a,block_compare f a.symm,block_compare g b,
    block_compare g b.symm]

omit [Fintype X] in
theorem self_call (t : Plan X) (x : X) : t.call x x = 0 := by
  induction t with
  | tips => rfl
  | split s l a b ha hb => cases h : l x <;> simp [Plan.call,h,ha,hb]

/-- `thm:grid` A bounded template and a board assignment lose at most two collision masses. -/
theorem grid_approx [Nonempty X] {w : Reward X} (hw : Bounded w) (hk : 0 < k) (t : Plan X) :
    ∃ p : Plan (Board k), ∃ a : X → Board k, score w t ≤ score w (p.pull a) + 2 * loss X k := by
  obtain ⟨f,g,h⟩ := orders t
  let a (x : X) : Board k := (⟨block k f x,block_lt hk f x⟩,⟨block k g x,block_lt hk g x⟩)
  let r := invFun a
  let p := t.pull r
  have re (x : X) : a (r (a x)) = a x := invFun_eq ⟨x,rfl⟩
  have rf (x : X) : block k f (r (a x)) = block k f x :=
    congrArg (fun u => u.1.val) (re x)
  have rg (x : X) : block k g (r (a x)) = block k g x :=
    congrArg (fun u => u.2.val) (re x)
  refine ⟨p,a,?_⟩
  have point (x y : X) :
      w x y (t.call x y) ≤ w x y ((p.pull a).call x y) + collision k f x y + collision k g x y := by
    by_cases same : x = y
    · subst y
      simp [self_call,collision]
    have hb := (hw x y (t.call x y)).2
    have hl := (hw x y ((p.pull a).call x y)).1
    by_cases ne : block k f x = block k f y
    · simp only [collision,ne,same,ne_eq,not_false_eq_true,true_and,ite_true]
      split_ifs <;> linarith
    by_cases ng : block k g x = block k g y
    · simp [collision,ne,ng,same]
      linarith
    have e : (p.pull a).call x y = t.call x y := by
      unfold p
      rw [plan_pull,plan_pull,← flat_ok h ne ng,
        ← flat_ok (k:=k) (x:=r (a x)) (y:=r (a y)) h (by rwa [rf,rf]) (by rwa [rg,rg])]
      simp only [flat,rf,rg]
    simp [e,collision,ne,ng]
  have hsum := sum_le_sum (s:=univ) fun x _ => sum_le_sum (s:=univ) fun y _ => point x y
  simp only [sum_add_distrib] at hsum
  unfold score
  linarith [total_collision h.1 hk,total_collision h.2.1 hk]

end
end ThinBinets
