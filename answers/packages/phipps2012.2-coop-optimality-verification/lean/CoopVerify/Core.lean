module

public import CoopVerify.Dual
public import CoopVerify.CoreDefs

set_option autoImplicit false

@[expose] public section

namespace CoopVerify

open Finset
open scoped NNReal BigOperators

noncomputable section

open scoped Classical

variable {V E D I : Type} {H : Supply V E} {Q : CoreQuery V D I}

lemma minimize (H : Supply V E) (w : E → ℕ) :
    ∃ choose : V → V → List E, ∀ x y, (∃ p, Journey H x p y) → Best H w x y (choose x y) := by
  have aux (x y : V) : ∃ p, (∃ r, Journey H x r y) → Best H w x y p := by
    by_cases h : ∃ r, Journey H x r y
    · obtain ⟨r,j⟩ := h
      have p : ∃ n, ∃ s, Journey H x s y ∧ price w s = n := ⟨_,_,j,rfl⟩
      obtain ⟨s,u,t⟩ := Nat.find_spec p
      exact ⟨s,fun _ => ⟨u,fun q b => t.trans_le (Nat.find_min' p ⟨q,b,rfl⟩)⟩⟩
    exact ⟨[],fun p => (h p).elim⟩
  choose pick h using aux
  exact ⟨pick,h⟩

lemma forced_middle {a b x y : Bool} {n : ℕ}
    (l : delta x y ≤ n)
    (z : delta a x + n + delta y b = delta a b) : n = delta x y := by
  have := delta_triangle a x b
  have := delta_triangle x y b
  omega

lemma price_test [Fintype I] :
    (∃ r, Q.ok H r) ↔
      Q.available H ∧ ∃ w : E → ℕ, (∀ e, w e ≤ Fintype.card I) ∧
       ∀ pick : V → V → List E,
        (∀ x y, (∃ p, Journey H x p y) → Best H w x y (pick x y)) →
        Q.ok H (fun d => pick (Q.first d) (Q.last d)) := by
  constructor
  · rintro ⟨r,g,k⟩
    choose c pins fit using k
    refine ⟨fun d => ⟨_,g d⟩,combined H c,combined_bound _ _,?_⟩
    intro pick best
    have t (d : D) := best _ _ ⟨_,g d⟩
    refine ⟨fun d => (t d).1,fun i => ⟨c i,pins i,fun d => ?_⟩⟩
    have all (j : I) := forced_middle ((g d).lower (c j)) (fit j d)
    have eq := choose_shortest H c (r d) (t d).1 all ((t d).2 _ (g d)) i
    rw [eq,← all]
    exact fit i d
  rintro ⟨_,w,_,ok⟩
  obtain ⟨f,h⟩ := minimize H w
  exact ⟨_,ok f h⟩

end
end CoopVerify
