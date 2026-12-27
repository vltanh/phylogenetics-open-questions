module

public import BoundaryTrees.Powers

set_option autoImplicit false

@[expose] public section

namespace BoundaryTrees
noncomputable section
open Finset

variable {X : Type} [Fintype X] [DecidableEq X]
variable {r g p : X → Character} {U V : Signal X} {S T : Finset (Finset X)} {s t : Finset X}
variable {a b : Finset X → Spectrum} {f : Spectrum} {d e h k : Character}
variable {D : Law} {Q : Signal X}

variable {x y z w o : X} {t' : TreeSplits X o}

omit [Fintype X] in
lemma sum_single (s : Finset X) (x : X) (h : Character) :
    ∑ v ∈ s, singletonLabel x h v = if x ∈ s then h else 0 := by
  simp only [singletonLabel,sum_ite_eq']

omit [Fintype X] in
lemma pendant_norm (ha : trimmed S a) (x y z : X) : positiveNormalized (pendants a S x y z) := by
  refine ⟨prod_eq_one (fun s _ => by split;exact (ha.2.2 s).1;rfl),
    fun h => prod_pos (fun s _ => ?_)⟩
  split
  · exact (ha.2.2 s).2 h
  exact zero_lt_one

omit [Fintype X] in
lemma three_marginal (ha : trimmed S a) (x y z : X) (g h t : Character) (n : g+h+t = 0) :
    extend one S a (singletonLabel x g + singletonLabel y h + singletonLabel z t) =
    pendants a S x y z g * pendants a S y x z h * pendants a S z x y t := by
  rw [extend,one,one_mul,pendants,pendants,pendants,← prod_mul_distrib,← prod_mul_distrib]
  refine prod_congr rfl (fun s _ => ?_)
  have eq₁ : g+h = t := char_solve _ _ n
  have eq₂ : g+t = h := char_solve _ _ (by rw [add_right_comm,n])
  have eq₃ : h+t = g := char_solve _ _ (by rw [add_comm (h+t),← add_assoc,n])
  simp only [factor,Pi.add_apply,sum_add_distrib,sum_single,separates]
  by_cases m : x ∈ s <;> by_cases b : y ∈ s <;> by_cases c : z ∈ s <;>
    simp [m,b,c,eq₁,eq₂,eq₃,(ha.2.2 s).1]

/-- `lem:star` The three-leaf marginal of any single tree factors on a positive star. -/
theorem Proof.triple {X : Type} [Fintype X] [DecidableEq X] (o : X) (D : Law) (Q : Signal X)
    (t : singleTree o D Q) (x y z : X) :
    star (fun g h u => Q (singletonLabel x g + singletonLabel y h + singletonLabel z u)) := by
  obtain ⟨S,a,f,rfl⟩ := t
  have n := f.trimmed S.nonempty
  exact ⟨_,_,_,pendant_norm n x y z,pendant_norm n y x z,pendant_norm n z x y,
    three_marginal n x y z⟩

omit [Fintype X] [DecidableEq X] in
lemma cannot_cross (comp : s ⊆ t ∨ t ⊆ s ∨ Disjoint s t)
    (n : separates s x y) (m : x ∈ s ↔ z ∈ s) (k : y ∈ s ↔ w ∈ s)
    (a : separates t x z) (b : separates t y w) : False := by
  rw [disjoint_left] at comp
  unfold separates at n a b
  grind

omit [Fintype X] in
lemma pairing (l : laminar S) (x y z w : X) :
    (∀ s ∈ S, ¬ (separates s x y ∧ separates s z w)) ∨
    (∀ s ∈ S, ¬ (separates s x z ∧ separates s y w)) ∨
    (∀ s ∈ S, ¬ (separates s x w ∧ separates s y z)) := by
  by_cases m : ∃ s ∈ S, separates s x y ∧ separates s z w
  · obtain ⟨s,b,n,k⟩ := m
    right
    by_cases c : x ∈ s ↔ z ∈ s
    · left
      intro t u e
      exact cannot_cross (l _ b _ u) n c (by unfold separates at *;tauto) e.1 e.2
    right
    intro t u e
    exact cannot_cross (l _ b _ u) n (by unfold separates at *;tauto)
      (by unfold separates at *;tauto) e.1 e.2
  exact Or.inl (fun s b z => m ⟨s,b,z⟩)

omit [Fintype X] in
lemma pair_zero (l : ¬ separates s x y) (h : Character) : ∑ v ∈ s, pair x y h v = 0 := by
  have m := not_not.mp l
  simp only [pair,Pi.add_apply,sum_add_distrib,sum_single,m]
  split <;> simp

omit [Fintype X] in
lemma paired (ha : trimmed S a) (f : ∀ s ∈ S, ¬ (separates s x y ∧ separates s z w)) (h : Character) :
    extend one S a (pair x y h + pair z w h) = extend one S a (pair x y h) *
      extend one S a (pair z w h) := by
  simp only [extend,one,one_mul,← prod_mul_distrib]
  refine prod_congr rfl (fun s m => ?_)
  simp only [factor,Pi.add_apply,sum_add_distrib]
  by_cases k : separates s x y
  · have n : ¬ separates s z w := fun p => f _ m ⟨k,p⟩
    rw [pair_zero n,add_zero,(ha.2.2 s).1,mul_one]
  rw [pair_zero k,zero_add,(ha.2.2 s).1,one_mul]

/-- `lem:pair` A pairing product must equal the four-character term on every tree. -/
theorem Proof.quartet {X : Type} [Fintype X] [DecidableEq X] (o : X) (D : Law) (Q : Signal X)
    (t : singleTree o D Q) (x y z w : X) (h : Character) : witnessed Q x y z w h := by
  obtain ⟨S,a,f,rfl⟩ := t
  have n := f.trimmed S.nonempty
  rw [witnessed]
  rcases pairing S.compatible x y z w with j|j|j
  · exact Or.inl (paired n j h)
  · rw [show pair x y h + pair z w h = pair x z h + pair y w h by unfold pair;ac_rfl]
    exact Or.inr (Or.inl (paired n j h))
  rw [show pair x y h + pair z w h = pair x w h + pair y z h by unfold pair;ac_rfl]
  exact Or.inr (Or.inr (paired n j h))

end
end BoundaryTrees
