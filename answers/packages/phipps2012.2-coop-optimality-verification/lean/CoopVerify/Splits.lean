module

public import CoopVerify.SplitDefs
public import CoopVerify.Fan

set_option autoImplicit false

@[expose] public section

namespace CoopVerify

open Finset
open scoped NNReal BigOperators

noncomputable section

open scoped Classical

variable {α β : Type} {G : Graph} {f : α → Vertex} {D : α → α → ℝ≥0}
    {x a b c d : α} {z : Vertex} {A B : Set α}

lemma isolates_formula [Fintype β] (s : β → α → Bool) (w : β → ℝ≥0) (x a b : α) :
    splitSum s w x a + splitSum s w x b = splitSum s w a b +
      2 * (∑ i, if Isolates (s i) x a b then w i else 0) := by
  unfold splitSum
  rw [mul_sum,←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold Isolates
  cases s i x <;> cases s i a <;> cases s i b <;> simp [delta,two_mul]

lemma chord_formula [Fintype β] (s : β → α → Bool) (w : β → ℝ≥0) (x y u v : α)
    (h : ∀ i, NotAlternating (s i) x y u v) :
    splitSum s w x u + splitSum s w y v = splitSum s w x v + splitSum s w y u +
      2 * (∑ i, if contribution (s i) x y u v then w i else 0) := by
  unfold splitSum
  rw [mul_sum,←sum_add_distrib,←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  specialize h i
  unfold NotAlternating at h
  unfold contribution
  cases hx : s i x <;> cases hy : s i y <;> cases hu : s i u <;> cases hv : s i v <;>
    simp_all [delta,two_mul]

lemma Fits.sym (h : Fits G f D) (a b : α) : D a b = D b a :=
  le_antisymm ((h.2 a b).2 (h.2 b a).1.reverse) ((h.2 b a).2 (h.2 a b).1.reverse)

lemma Fits.diagonal (h : Fits G f D) (a : α) : D a a = 0 :=
  nonpos_iff_eq_zero.mp ((h.2 a a).2 (.nil _))

lemma SideRoute.bound (p : SideRoute D x A a b) (h : Fits G f D) :
    D a b ≤ D a x + D x b := by
  rcases p.2 with rfl|k
  · simp [h.diagonal]
  exact k.2.le

lemma Across.closed (u : Across D x A B) (h : Fits G f D)
    (p : a ∈ A ∨ a = x) (q : b ∈ B ∨ b = x) : D a b = D a x + D x b := by
  rcases p with p|rfl
  · rcases q with q|rfl
    · exact u a p b q
    simp [h.diagonal]
  simp [h.diagonal]

lemma SideRoute.last (p : SideRoute D x A a b) : b ∈ A ∨ b = x :=
  p.2.symm.imp_left And.left

lemma no_strict (h : Fits G f D) (u : Across D x A B)
    (p : SideRoute D x A a b) (q : SideRoute D x B c d)
    (r : Via G (f a) (f b) (D a b) z) (s : Via G (f c) (f d) (D c d) z) :
    b = x ∧ d = x := by
  have eq : D a c + D b d = (D a x + D x b) + (D c x + D x d) := by
    rw [u a p.1 c q.1,u.closed h p.last q.last,h.sym b x,h.sym x c]
    ac_rfl
  have t : D a c + D b d ≤ D a b + D c d := by
    by_contra! bad
    exact incompatible h (show Repels D a b c d from bad.trans_le (le_max_left _ _)) r s
  rw [eq] at t
  constructor
  · exact p.2.resolve_right (fun y => (add_lt_add_of_lt_of_le y.2 (q.bound h)).not_ge t)
  exact q.2.resolve_right (fun y => (add_lt_add_of_le_of_lt (p.bound h) y.2).not_ge t)

lemma Positive.zero (g : Positive G) {p : ℝ≥0} {a b : Vertex}
    (q : PathWeight G a b p) (e : p = 0) : a = b := by
  cases q with
  | nil => rfl
  | @cons x y z w u t _ =>
    obtain ⟨j,m,rfl,_⟩ := t
    exact ((lt_of_lt_of_le (g j m) le_self_add).ne e.symm).elim

lemma overlap (h : Fits G f D) (g : Positive G) (u : Across D x A B)
    (p : SideRoute D x A a b) (q : SideRoute D x B c d)
    (r : Via G (f a) (f b) (D a b) z) (s : Via G (f c) (f d) (D c d) z) :
    z = f x := by
  have m := u a p.1 c q.1
  obtain ⟨rfl,rfl⟩ := no_strict h u p q r s
  obtain ⟨p,q,v,k,e⟩ := r
  obtain ⟨w,_,y,_,t⟩ := s
  have l : D a c ≤ p + w := (h.2 a c).2 (v.append y.reverse)
  rw [m,h.sym d c,←e,←t] at l
  apply g.zero k
  apply nonpos_iff_eq_zero.mp
  exact le_of_add_le_add_left (a := p+w) (by
    rw [add_zero]
    exact le_trans (by rw [add_right_comm]; gcongr;exact le_self_add) l)

lemma cut_charge {ι : Type} [Fintype β] [Fintype ι] (s : β → α → Bool)
    (w : β → ℝ≥0) (a b : ι → α) (cross : β → Bool)
    (cover : ∀ d, cross d → ∃ i, s d (a i) ≠ s d (b i)) :
    (∑ d, if cross d then w d else 0) ≤ ∑ i, splitSum s w (a i) (b i) := by
  unfold splitSum
  rw [sum_comm]
  refine sum_le_sum fun d _ => ?_
  split_ifs with h
  · obtain ⟨i,m⟩ := cover d h
    simpa [delta,m] using (single_le_sum (f := fun j => w d *
      (delta (s d (a j)) (s d (b j)) : ℝ≥0)) (fun _ _ => zero_le) (mem_univ i))
  exact zero_le

lemma split_separates {ι : Type} [Fintype ι] (s : α → Bool)
    (a b : ι → α) (h : Odd ((∑ i, (s (a i)).toNat) + ∑ i, (s (b i)).toNat)) :
    ∃ i, s (a i) ≠ s (b i) := by
  by_contra! bad
  simp_rw [bad] at h
  obtain ⟨m,e⟩ := h
  omega

end
end CoopVerify
