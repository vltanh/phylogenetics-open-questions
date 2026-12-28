module

public import SampledNetwork.Graft

set_option autoImplicit false

@[expose] public section

namespace SampledNetwork
open Relation Finset
open scoped Classical BigOperators

noncomputable section


namespace Gall
open Network
variable {g : ℕ} {bits : Fin g → Bool} {u v w : Fin (g-1) ⊕ Fin g × Fin 7} {j : Fin g}

variable (pos : 0 < g) (bits : Fin g → Bool)


def tag : Vtx g → Option (Fin g)
  | .inl _ => none
  | .inr (i,_) => some i

lemma stay (a : arc u v) (e : tag u = some j) : tag v = some j := by
  rcases u with k|⟨i,x⟩
  · contradiction
  rcases v with l|⟨k,y⟩
  · exact False.elim a
  obtain ⟨rfl,_⟩ := a
  exact e

lemma enter (a : arc u v) (e : tag u ≠ some j) (f : tag v = some j) :
    v = .inr (j,0) := by
  rcases v with k|⟨l,x⟩
  · contradiction
  obtain rfl := Option.some.inj f
  rcases u with k|⟨i,y⟩
  · exact congrArg (fun z => Sum.inr (l,z)) a.1
  obtain ⟨rfl,_⟩ := a
  exact (e rfl).elim

lemma separated (a : arc u v) (e : tag u ≠ tag v) : (net pos bits).bridge u v := by
  obtain ⟨j,eq⟩ : ∃ j, tag v = some j := by
    rcases v with k|⟨j,x⟩
    · rcases u with k|⟨i,y⟩
      · exact (e rfl).elim
      exact False.elim a
    exact ⟨j,rfl⟩
  have no : tag u ≠ some j := fun f => e (f.trans eq.symm)
  obtain rfl := enter a no eq
  refine ⟨a,?_⟩
  intro path
  have away {x : Vtx g} (r : (net pos bits).track u (.inr (j,0)) x) : tag x ≠ some j := by
    induction r with
    | refl => exact no
    | @tail x y _ d ih =>
      intro hit
      rcases d.1 with g|g
      · have z := enter g ih hit
        exact d.2.1 (Prod.ext (unique_start j (z ▸ g) a) z)
      exact ih (stay g hit)
  exact away (reach_iff.mp path) rfl

lemma level : (net pos bits).levelAtMost 1 := by
  let N := net pos bits
  have same {x y : Vtx g} (e : N.sameBlock x y) : tag x = tag y := by
    induction e with
    | refl => rfl
    | tail _ b ih =>
      apply ih.trans
      rcases b with ⟨a,f⟩|⟨a,f⟩
      · exact by_contra fun neq => f (separated pos bits a neq)
      exact by_contra fun neq => f (separated pos bits a (Ne.symm neq))
  intro B hb
  obtain ⟨x,_,rfl⟩ := mem_image.mp hb
  refine card_le_one.mpr ?_
  intro v hv w hw
  obtain ⟨vv,r⟩ := mem_filter.mp hv
  obtain ⟨ww,t⟩ := mem_filter.mp hw
  have eq := (same (block_mem.mp vv)).symm.trans (same (block_mem.mp ww))
  obtain ⟨i,rfl⟩ := (hybrids pos bits _).mp r
  obtain ⟨j,rfl⟩ := (hybrids pos bits _).mp t
  rw [show i = j from Option.some.inj eq]

lemma distinct (other : Fin g → Bool) (iso : (net pos bits).isomorphic (net pos other)) :
    bits = other := by
  obtain ⟨f,_,lab,pres⟩ := iso
  funext i
  by_contra ne
  obtain ⟨z,hz,kz⟩ := (show ∀ a b, a ≠ b → ∃ j, slot a j = 6 ∧ slot b j = 5 by
    decide +kernel) _ _ ne
  let u : Vtx g := .inr (i,3)
  let v : Vtx g := .inr (i,2)
  have c : (net pos bits).arc u ((net pos bits).leaf (i,z)) := by
    change arc u (.inr (i,slot (bits i) z))
    rw [hz]
    exact ⟨rfl,rfl⟩
  have d : (net pos other).arc v ((net pos other).leaf (i,z)) := by
    change arc v (.inr (i,slot (other i) z))
    rw [kz]
    exact ⟨rfl,rfl⟩
  have a := (pres _ _).mp c
  rw [lab] at a
  have uv := one_pa ((tree pos other).core.leaf_in _) a d
  have left : (net pos other).arc (f (.inr (i,1))) (f u) :=
    (pres _ _).mp ⟨rfl,rfl⟩
  have right : (net pos other).arc (f (.inr (i,2))) (f u) :=
    (pres _ _).mp ⟨rfl,rfl⟩
  have one : (net pos other).indegree (f u) = 1 := by
    rw [uv,inner pos i (show (2:Node) ≠ 0 by decide)]
    exact (show ∀ b, (localTable b).input 2 = 1 by decide +kernel) _
  exact (show (1:Node) ≠ 2 by decide)
    (Prod.mk.inj (Sum.inr.inj (f.injective (one_pa one left right)))).2

end Gall

end

end SampledNetwork
