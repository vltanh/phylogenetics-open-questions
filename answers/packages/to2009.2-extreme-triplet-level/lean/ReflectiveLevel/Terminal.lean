module

public import ReflectiveLevel.Charge

set_option autoImplicit false

@[expose] public section

namespace ReflectiveLevel.Hard

open Finset Relation

open Sum

variable {W V X M : Type} {E R : W → W → Prop} {ρ v w a b c u t : W}
    {L : X → W} {p : V → W} {q : M → W} {i j : V} {x y : M}

lemma nearest (r : Path E u v) (h : ¬ Forced E u v) :
    ∃ w, Join E w ∧ Forced E w v ∧ ∀ a, Path E a v → ¬ Forced E a v → Path E a w := by
  induction r with
  | refl => exact (h .refl).elim
  | @tail a b t e ih =>
    by_cases j : Join E b
    · exact ⟨b,j,.refl,fun _ p _ => p⟩
    have one := not_not.mp j
    have fixed : Forced E a b := fun _ s => .single (s.keeps e one)
    obtain ⟨w,c,f,d⟩ := ih (fun g => h (g.trans fixed))
    refine ⟨w,c,f.trans fixed,?_⟩
    intro v r nf
    rcases r.cases_tail with eq|⟨z,s,t⟩
    · subst v;exact (nf .refl).elim
    exact d _ (one t e ▸ s) (fun g => nf (g.trans fixed))

lemma obstruction (w : Witness E a b c) (f : Forced E v a)
    (n : ¬ Path E v b) : ¬ Forced E v c := by
  obtain ⟨S,s,d,h,r,t⟩ := w
  intro g
  have k := (same_branch s h (f _ s)).resolve_right (fun p => n (path_sub s.sub (p.trans r)))
  exact t (k.trans (g _ s))

structure Landmarks (E : W → W → Prop) (p a b : Option V → W) (m : M → W) : Prop where
  plain : ∀ z, ¬ Join E (p z)
  pinned : ∀ z, Forced E (p z) (b z)
  parent : ∀ z w, Join E w → Path E w (b z) → Path E w (p z)
  higher : ∀ z, ¬ Path E (p z) (a z)
  feed : ∀ x, Path E (p none) (m x)
  escape : ∀ z x, Witness E (b z) (a z) (m x)
  separate : ∀ i j, i ≠ j → Witness E (b (some i)) (a (some i)) (b (some j))
  common : ∀ x y, x ≠ y → Witness E (m x) (b none) (m y)
  distinguish : ∀ x i, Witness E (m x) (b none) (b (some i))
  all : ∀ z t x, z ≠ t → z ≠ inr x → t ≠ inr x →
    Witness E (Sum.elim (fun i => b (some i)) m z) (Sum.elim (fun i => b (some i)) m t) (m x)

namespace Landmarks

variable {p a b : Option V → W} {m : M → W}
    (g : Landmarks E p a b m)

include g

lemma not_fixed (z) (x) : ¬ Forced E (p z) (m x) :=
  obstruction (g.escape z x) (g.pinned z) (g.higher z)

lemma start (x) :
    ∃ w, Join E w ∧ Forced E w (m x) ∧
      ∀ z, Path E (p z) (m x) → Path E (p z) w := by
  obtain ⟨w,c,f,d⟩ := nearest (g.feed x) (g.not_fixed none x)
  exact ⟨w,c,f,fun z r => d _ r (g.not_fixed z x)⟩

lemma count [Fintype W] [Fintype V] [Fintype M] (f : Frame E ρ) :
    ∃ A : Finset V, A.card + 2 * Fintype.card M ≤ 2 * mass E ∧
      ∀ i j x, i ≠ j → Path E (p (some i)) (m x) → Path E (p (some j)) (m x) →
        i ∈ A ∨ j ∈ A := by
  classical
  obtain ⟨q,prop⟩ := Classical.axiomOfChoice g.start
  have jq x := (prop x).1
  have pin x := (prop x).2.1
  have hit x := (prop x).2.2
  have away (x) : ¬ Path E (q x) (b none) := by
    intro r
    have d := hit x none (g.feed x)
    have jn : Join E (q x) := jq _
    have ne : q x ≠ p none := fun e => g.plain _ (e ▸ jn)
    exact ne (dag_anti f.dag (g.parent _ _ jn r) d)
  have inj : Function.Injective q := by
    intro x y eq
    by_contra n
    exact obstruction (g.common _ _ n) (pin x) (away x) (eq.symm ▸ pin y)
  let r := fun i => p (some i)
  let label := Sum.elim (fun i => b (some i)) m
  have t : Tokens E r q label := by
    refine ⟨?_,?_,g.all⟩
    · rintro (i|x)
      · exact g.pinned _
      exact pin _
    rintro (j|x) i h
    · by_cases eq : j = i
      · exact congrArg _ eq
      exact (obstruction (g.separate j i eq) (g.pinned _) (g.higher _) h).elim
    exact (obstruction (g.distinguish x i) (pin _) (away x) h).elim
  refine ⟨fees E r q,?_,?_⟩
  · have card := fees_card t f
    have eq := free_mass jq inj
    omega
  intro i j x ne pi pj
  by_contra! h
  have plain (a) : ¬ Join E (r a) := g.plain _
  exact ne (t.unique f (no_fee f plain h.1 (hit x _ pi)) (no_fee f plain h.2 (hit x _ pj)))

end Landmarks

end ReflectiveLevel.Hard
