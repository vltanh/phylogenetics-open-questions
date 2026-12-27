module

public import GallCoverage.GuideDefs

set_option autoImplicit false

@[expose] public section

namespace GallCoverageProof

open GallCoverageDraft Finset

lemma suffix_unique {U : Type*} {a b : List U} (x y : List U)
    (e : a = x ++ b) (f : b = y ++ a) : a = b := by
  have h := congrArg List.length e
  have k := congrArg List.length f
  rw [List.length_append] at h k
  have z : x = [] := List.length_eq_zero_iff.mp (by omega)
  simpa only [z,List.nil_append] using e

lemma longest_suffix {A P O U R : Type*} (s : Site A P O U R) (a b : A)
    (agree : ∀ p q, p ≠ q → s.tail a p q = s.tail b p q) :
    s.single a = s.single b := by
  funext p
  have same := agree p
  obtain ⟨q,e,long⟩ := s.longest a p
  obtain ⟨r,f,long'⟩ := s.longest b p
  obtain ⟨x,hx⟩ := s.suffix b p q e
  obtain ⟨y,hy⟩ := s.suffix a p r f
  apply suffix_unique y x
  · rw [long',←same _ f,hy]
  · rw [long,same _ e,hx]

/-- `lem:cancel` -/
theorem unary_recovery {A P O U R : Type*} (s : Site A P O U R) (a b : A)
    (c d : P → List U) (ctx : Context s a b c d) :
    c = d ∧ s.single a = s.single b := by
  have cd : c = d := by
    funext p
    obtain ⟨q,e,clear⟩ := s.clearSpur a p
    obtain ⟨r,f,clear'⟩ := s.clearSpur b p
    refine suffix_unique (s.spur b p q) (s.spur a p r) ?_ ?_
    · simpa only [clear,List.nil_append] using ctx.pair p q e
    · simpa only [clear',List.nil_append] using (ctx.pair p r f).symm
  subst d
  exact ⟨rfl,longest_suffix s a b (fun p q ne => List.append_cancel_right (ctx.path p q ne))⟩

/-- `lem:stem` -/
theorem stem_recovery {A P O U R : Type*} (s : Site A P O U R) (a b : A)
    (eq : s.core a = s.core b) : s.view a = s.view b := by
  have one := longest_suffix s a b (s.extract a b eq)
  funext o
  have h := s.decompose a o
  rw [one,eq,s.decompose b o] at h
  exact Prod.ext (congrFun eq o) (List.append_cancel_right h.symm)

lemma compose_core {W I U Z : Type*} {B D E F : I → Type*}
    (t : Assembly W I U Z B D E F) (x y : W) (chains : t.chain x = t.chain y)
    (eq : ∀ i, (t.site i).core (t.branch x i) = (t.site i).core (t.branch y i)) :
    t.record x = t.record y :=
  t.compose x y chains (fun i => stem_recovery _ _ _ (eq i))

/-- `thm:factor` -/
theorem guide_factorization {W I U Z : Type*} {B D E F : I → Type*}
    (t : Assembly W I U Z B D E F) (x y : W) :
    t.record x = t.record y ↔ t.chain x = t.chain y ∧
      ∀ i, (t.site i).core (t.branch x i) = (t.site i).core (t.branch y i) := by
  constructor
  · intro h
    have ctx (i : I) : Nonempty (Context (t.site i) (t.branch x i) (t.branch y i)
        (t.chain x i) (t.chain y i)) := by
      induction i using WellFounded.induction (measure t.rank).wf with
      | h i ih =>
        refine t.restrict x y h i ?_
        intro j hj
        obtain ⟨c⟩ := ih j hj
        exact unary_recovery _ _ _ _ _ c
    constructor
    · funext i
      exact (unary_recovery _ _ _ _ _ (ctx i).some).1
    · intro i
      exact funext ((ctx i).some.core (unary_recovery _ _ _ _ _ (ctx i).some).1)
  · exact fun ⟨e,g⟩ => compose_core t x y e g

/-- `thm:guide` -/
theorem guide_criterion {W I U Z : Type*} {B D E F : I → Type*}
    (t : Assembly W I U Z B D E F) (allowed : ∀ i, B i → Prop)
    (freedom : independence t allowed) :
    Function.Injective t.record ↔
      ∀ i a b, allowed i a → allowed i b → (t.site i).core a = (t.site i).core b → a = b := by
  constructor
  · intro inject i a b ha hb eq
    obtain ⟨x,y,hx,hy,e,fix⟩ := freedom.2 i a b ha hb
    have same : x = y := by
      refine inject (compose_core t x y e ?_)
      intro j
      by_cases h : j = i
      · subst j
        rw [hx,hy,eq]
      · rw [fix _ h]
    rw [←hx,same,hy]
  · intro localEq x y he
    obtain ⟨c,h⟩ := (guide_factorization t x y).mp he
    exact t.expand x y (funext (fun i => localEq i _ _ (freedom.1 _ _) (freedom.1 _ _) (h i))) c

/-- `thm:guide` -/
theorem guide_auxiliary {W I U Z Y : Type*} {B D E F : I → Type*}
    (t : Assembly W I U Z B D E F) (aux : W → Y) :
    Function.Injective (fun x => (aux x,t.record x)) ↔
      ∀ x y, aux x = aux y → t.chain x = t.chain y → x ≠ y →
        ∃ i, (t.site i).core (t.branch x i) ≠ (t.site i).core (t.branch y i) := by
  constructor
  · intro inject x y a c ne
    by_contra! h
    exact ne (inject (Prod.ext a (compose_core t _ _ c h)))
  · intro separate x y eq
    obtain ⟨a,e⟩ := Prod.mk.inj eq
    obtain ⟨c,h⟩ := (guide_factorization t x y).mp e
    by_contra ne
    obtain ⟨i,diff⟩ := separate x y a c ne
    exact diff (h i)

end GallCoverageProof
