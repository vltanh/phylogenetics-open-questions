module
public import StackOrientation.Defs
@[expose] public noncomputable section
namespace StackOrientation

theorem count_gate {v a b c : Mark} (h : gate v a b c) :
    weight v a + weight v b + weight v c = 1 + v.2.toNat := by
  rw [h.2.2.2.1]
  cases v.2 <;> rfl

theorem stack_limit {v a b c : Mark} (h : gate v a b c) :
    v.2.toNat + a.2.toNat ≤ 1 ∧ v.2.toNat + b.2.toNat ≤ 1 ∧
    v.2.toNat + c.2.toNat ≤ 1 := by
  cases e : v.2
  · cases a.2 <;> cases b.2 <;> cases c.2 <;> decide
  obtain ⟨i,j,k⟩ := h.2.2.2.2 e
  simp [i,j,k]

theorem dual_weight {x y : Mark} (h : x.1 ≠ y.1) : weight x y + weight y x = 1 := by
  unfold weight
  split_ifs <;> omega

theorem triangle_flow {p x y z q r : Mark} (h : triangle p x y z q r)
    (feed : p.1 < x.1) : y.1 < q.1 ∧ z.1 < r.1 := by
  obtain ⟨a,b,c⟩ := h
  have ca := count_gate a
  have cb := count_gate b
  have cc := count_gate c
  have ab := dual_weight a.2.1
  have ac := dual_weight a.2.2.1
  have bc := dual_weight b.2.1
  have sa := stack_limit a
  have sb := stack_limit b
  have u : weight x p = 1 := ite_eq_left feed
  have eq : weight y q + weight z r = 0 := by omega
  have := b.2.2.1
  have := c.2.2.1
  unfold weight at eq
  split_ifs at eq <;> omega

theorem paired_input {x y p q a b : Mark}
    (g : gate x p y a) (h : gate y q x b) (px : p.1 < x.1) (qy : q.1 < y.1) :
    x.2 ≠ y.2 ∧ x.1 < a.1 ∧ y.1 < b.1 := by
  have i := count_gate g
  have j := count_gate h
  have e : weight x p = 1 := ite_eq_left px
  have f : weight y q = 1 := ite_eq_left qy
  have s := (stack_limit g).2.1
  have d := dual_weight g.2.1
  have eq : weight x a + weight y b = 0 := by omega
  refine ⟨?_,?_⟩
  · intro t
    rw [t] at i
    omega
  have := g.2.2.1
  have := h.2.2.1
  unfold weight at eq
  split_ifs at eq <;> omega

theorem ret_parent {x p y : Mark} (h : gate x p y (tip x)) (a : p.2 = true)
    (b : p.1 < x.1) : x.1 < y.1 := by
  have k := count_gate h
  have t : x.2 = false := by
    cases e : x.2
    · rfl
    have := (h.2.2.2.2 e).1
    simp_all
  have := h.2.1
  simp [weight,t,b,tip] at k
  omega

theorem ends_or {a b c u z p q r : Mark} (h : ends a b c u z p q r)
    (pa : p.1 < a.1) (qb : q.1 < b.1) (rc : r.1 < c.1) :
    p.2 = false ∨ q.2 = false ∨ r.2 = false := by
  by_contra! e
  simp only [Bool.not_eq_false] at e
  obtain ⟨ha,hb,hc,hu,hz⟩ := h
  have au := ret_parent ha e.1 pa
  have bz := ret_parent hb e.2.1 qb
  have cz := ret_parent hc e.2.2 rc
  have zt := count_gate hz
  have ut := count_gate hu
  have s := (stack_limit hz).1
  have d := dual_weight hz.1
  simp only [weight,tip,au,bz,cz,ite_true,Nat.not_succ_lt_self,ite_false] at zt ut d
  split_ifs at * <;> omega

end StackOrientation
