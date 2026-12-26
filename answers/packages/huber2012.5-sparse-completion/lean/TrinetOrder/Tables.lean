module
public import TrinetOrder.Dynamic
import Mathlib.Tactic
@[expose] public noncomputable section
namespace TrinetOrder
open Finset
open scoped Classical

theorem completeTables {N H : Type*} (tab : N → H → Fin 61)
    (test : (H → Fin 61) → Prop)
    (inj : Function.Injective tab) (dense : ∀ t, test t ↔ ∃ n, tab n = t) :
    Function.Bijective (fun n => (⟨tab n,(dense _).2 ⟨n,rfl⟩⟩ : {t // test t})) := by
  constructor
  · exact fun a b eq => inj (congrArg Subtype.val eq)
  · rintro ⟨t,ht⟩
    obtain ⟨n,rfl⟩ := (dense t).1 ht
    exact ⟨n,rfl⟩

theorem capacity {N H : Type*} [Fintype H] [Fintype N] (tab : N → H → Fin 61)
    (inj : Function.Injective tab) : Fintype.card N ≤ 61 ^ Fintype.card H := by
  simpa using Fintype.card_le_of_injective _ inj

theorem dummy {A : Type*} (P : A → Prop) :
    (∃! t : Option A, t.elim True P) ↔ ¬ ∃ a, P a := by
  constructor
  · rintro ⟨t,_,h⟩ ⟨a,ha⟩
    cases ((h none trivial).trans (h (some a) ha).symm)
  · intro h
    refine ⟨none,trivial,?_⟩
    rintro (_|a) ha
    · rfl
    · exact (h ⟨a,ha⟩).elim

theorem intersection {A : Type*} (P : A → Prop) :
    (∃! a, P a) ↔ (∃ a, P a) ∧ ¬ ∃ a b, P a ∧ P b ∧ a ≠ b := by
  constructor
  · rintro ⟨t,p,h⟩
    refine ⟨⟨t,p⟩,?_⟩
    rintro ⟨a,b,x,y,ne⟩
    exact ne ((h _ x).trans (h _ y).symm)
  · rintro ⟨⟨a,x⟩,h⟩
    exact ⟨a,x,fun b y => Classical.byContradiction fun ne => h ⟨b,a,y,x,ne⟩⟩

theorem unsigned {V : Type*} (y : V × Bool → Bool) :
    (∀ v, nae (y (v,false)) (y (v,true)) (y (v,true))) ↔
    ∃! x : V → Bool, ∀ v s, y (v,s) = xor (x v) s := by
  constructor
  · intro h
    refine ⟨fun v => y (v,false), ?_, ?_⟩
    · intro v s
      have ne : y (v,false) ≠ y (v,true) := fun f => h v ⟨f,rfl⟩
      cases s <;> cases a : y (v,false) <;> cases b : y (v,true) <;> simp_all
    · intro x hx
      funext v
      simpa using (hx v false).symm
  · rintro ⟨x,hx,_⟩ v
    rw [hx,hx]
    cases x v <;> simp [nae]

theorem seed (x : Bool) : nae false true x := by
  simp [nae]

end TrinetOrder
