module

public import FoldingGap.Repeats

@[expose] public section

noncomputable section
namespace FoldingGap
open Finset
open scoped Classical BigOperators

namespace Span

variable (b : Span)

def bar (i : b.Index) : b.comb.Code := .node ⟨i,b.mixed i⟩

theorem bar_inj : Function.Injective b.bar := by
  intro i j e
  exact congrArg Subtype.val (Gene.Code.node.inj e)

theorem shortcut (many : 2 ≤ b.g-b.s) (k : b.Index) (low : 0 < k.val)
    (high : k.val < b.g-2) :
    ∃ x y : b.Index, x.val < k.val ∧ k.val < y.val ∧
      ∃ a, b.comb.port x a ∧ b.comb.port y a := by
  have s := b.species
  let q : b.Index := ⟨0,by omega⟩
  by_cases l : k.val < b.s
  · refine ⟨q,⟨b.s,by omega⟩,low,l,b.o,?_,?_⟩ <;> rw [b.place] <;> dsimp [q,o] <;> omega
  · by_cases extra : 2*b.s < b.g
    · refine ⟨q,b.last,low,high,b.z,?_,?_⟩ <;> rw [b.place] <;> dsimp [q,z,last] <;> omega
    · let a : b.Label := ⟨b.g-b.s-1,by omega⟩
      let i : b.Index := ⟨a.val,by dsimp [a]; omega⟩
      refine ⟨i,b.last,by dsimp [i,a]; omega,high,a,?_,?_⟩ <;>
        rw [b.place] <;> dsimp [i,a,last] <;> omega

theorem bar_step (i j : b.Index) (adj : j.val = i.val+1) :
    Arc b.comb.network (b.bar j) (b.bar i) :=
  (b.comb.internal _ _).mpr ((b.sequence _ _).mpr adj)

theorem connect_to (z : b.comb.Code) (i j : b.Index) (ord : i.val ≤ j.val)
    (safe : ∀ k : b.Index, i.val ≤ k.val → k.val ≤ j.val → b.bar k ≠ z) :
    avoiding b.comb.network z (b.bar i) (b.bar j) := by
  by_cases eq : i.val = j.val
  · rw [Fin.ext eq]
    exact Relation.ReflTransGen.refl
  · have h : i.val ≤ (b.prev j).val := by dsimp [prev]; omega
    have e : j.val = (b.prev j).val + 1 := by dsimp [prev]; omega
    have p := connect_to z i (b.prev j) h (fun k x y => safe k x (by omega))
    exact p.tail ⟨safe _ h (by omega),safe _ ord le_rfl,Or.inr (b.bar_step _ _ e)⟩
termination_by j.val
decreasing_by dsimp [prev]; omega

theorem reverse {z u v : b.comb.Code} (r : avoiding b.comb.network z u v) :
    avoiding b.comb.network z v u := by
  induction r with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h ih => exact ih.head ⟨h.2.1,h.1,h.2.2.symm⟩

theorem around (many : 2 ≤ b.g-b.s) (z : b.comb.Code) (i j : b.Index)
    (ord : i.val ≤ j.val) (left : b.bar i ≠ z) (right : b.bar j ≠ z) :
    avoiding b.comb.network z (b.bar i) (b.bar j) := by
  by_cases good : ∀ k : b.Index, i.val ≤ k.val → k.val ≤ j.val → b.bar k ≠ z
  · exact b.connect_to z i j ord good
  · push Not at good
    obtain ⟨k,l,r,rfl⟩ := good
    have f : i.val ≠ k.val := fun eq => left (congrArg b.bar (Fin.ext eq))
    have g : j.val ≠ k.val := fun eq => right (congrArg b.bar (Fin.ext eq))
    obtain ⟨x,y,hx,hy,a,px,py⟩ := b.shortcut many k (by omega) (by omega)
    have safe (u : b.Index) (ne : u.val ≠ k.val) : b.bar u ≠ b.bar k :=
      fun eq => ne (congrArg Fin.val (b.bar_inj eq))
    have route (u v : b.Index)
        (h : (u.val < k.val ∧ v.val < k.val) ∨ (k.val < u.val ∧ k.val < v.val)) :
        avoiding b.comb.network (b.bar k) (b.bar u) (b.bar v) := by
      rcases le_total u.val v.val with uv|vu
      · exact b.connect_to _ u v uv (fun t e p => safe t (by omega))
      · exact b.reverse (b.connect_to _ v u vu (fun t e p => safe t (by omega)))
    have no : b.comb.gate a ≠ b.bar k := b.comb.not_node a _
    have m := (route i x (by omega)).tail
      ⟨safe _ hx.ne,no,Or.inl ((b.comb.exposed _ _).mpr px)⟩
    exact m.trans ((route y j (by omega)).head
      ⟨no,safe _ hy.ne',Or.inr ((b.comb.exposed _ _).mpr py)⟩)


end Span

end FoldingGap
