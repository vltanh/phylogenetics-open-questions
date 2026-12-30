module
public import DenseEnumeration.Plan
import all DenseEnumeration.Plan
import all DenseEnumeration.Defs
public section

namespace DenseEnumeration
open Finset Relation Relation.ReflTransGen


private def pairRank {m n : Nat} {A B : Type} (p : Fin m ≃ A) (q : Fin n ≃ B) :
    Fin (n * m) ≃ A × B :=
  (finProdFinEquiv.symm.trans (Equiv.prodComm _ _)).trans (p.prodCongr q)

noncomputable def index : (p : Plan) → Fin (mass p) ≃ Ways p
  | .empty => finZeroEquiv
  | .atom _ => finOneEquiv
  | .either p q => finSumFinEquiv.symm.trans ((index p).sumCongr (index q))
  | .both p q => pairRank (index p) (index q)

private def splitSum {A B : Type} (f : A → Nat) (g : B → Nat) (d : Nat) :
    ({a // f a = d} ⊕ {b // g b = d}) ≃ {s : A ⊕ B // Sum.elim f g s = d} where
  toFun
    | .inl a => ⟨.inl a.val,a.property⟩
    | .inr b => ⟨.inr b.val,b.property⟩
  invFun
    | ⟨.inl a,h⟩ => .inl ⟨a,h⟩
    | ⟨.inr b,h⟩ => .inr ⟨b,h⟩
  left_inv := by rintro (a|b) <;> rfl
  right_inv := by rintro ⟨a|b,h⟩ <;> rfl

private def splitCost {A B : Type} (f : A → Nat) (g : B → Nat) (d : Nat) :
    (Σ i : Fin (d+1), {a // f a = i.val} × {b // g b = d-i.val}) ≃
      {w : A × B // f w.1 + g w.2 = d} where
  toFun
    | ⟨i, ⟨a,ha⟩, ⟨b,hb⟩⟩ => ⟨(a,b), by dsimp; omega⟩
  invFun
    | ⟨(a,b),h⟩ => ⟨⟨f a, by dsimp at h; omega⟩, ⟨a,rfl⟩, ⟨b, by change f a + g b = d at h; change g b = d - f a; omega⟩⟩
  left_inv := by
    rintro ⟨⟨i,hi⟩, ⟨a,ha⟩, ⟨b,hb⟩⟩
    dsimp at ha
    subst i
    rfl
  right_inv := by rintro ⟨⟨a,b⟩,h⟩; rfl

noncomputable def costIndex (p : Plan) (d : Nat) : Fin (coeff p d) ≃ {a // weight p a = d} := by
  induction p generalizing d with
  | empty =>
    change Fin 0 ≃ {a : Empty // _}
    exact finZeroEquiv.trans (Equiv.equivEmpty _).symm
  | atom n =>
    by_cases eq : n = d
    · subst d
      simp only [coeff, ite_true]
      exact finOneEquiv.trans ⟨fun a => ⟨a,rfl⟩, Subtype.val, fun _ => rfl, fun _ => rfl⟩
    simp only [coeff,eq,↓reduceIte]
    haveI : IsEmpty {a // weight (.atom n) a = d} := ⟨fun a => eq a.2⟩
    exact finZeroEquiv.trans (Equiv.equivEmpty _).symm
  | either p q ih jh =>
    rw [coeff]
    exact (finSumFinEquiv.symm.trans ((ih d).sumCongr (jh d))).trans
      (splitSum (weight p) (weight q) d)
  | both p q ih jh =>
    rw [coeff]
    exact (finSigmaFinEquiv.symm.trans (Equiv.sigmaCongrRight (fun i : Fin (d+1) =>
      pairRank (ih i.val) (jh (d-i.val))))).trans (splitCost (weight p) (weight q) d)

theorem rank_bijection (p : Plan) : Nonempty (Fin (mass p) ≃ Ways p) := by
  exact ⟨index p⟩

theorem cost_bijection (p : Plan) (d : Nat) :
    Nonempty (Fin (coeff p d) ≃ {a // weight p a = d}) := by
  exact ⟨costIndex p d⟩

theorem mixed_radix (m n : Nat) (i : Fin (n*m)) :
    (finProdFinEquiv.symm i).2.val = i.val % m ∧
    (finProdFinEquiv.symm i).1.val = i.val / m := by
  exact ⟨rfl,rfl⟩

theorem reachable_cost (p : Plan) (d : Nat) : 0 < coeff p d ↔ ∃ a, weight p a = d := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := costIndex p d ⟨0,h⟩
    exact ⟨a,ha⟩
  rintro ⟨a,ha⟩
  exact Fin.pos ((costIndex p d).symm ⟨a,ha⟩)

theorem ranked_models (X : Taxa) (spec : Network → Prop) (p : Plan)
    (assemble : Ways p → Network) (h : Models X spec p assemble) :
    Representatives X spec (mass p) := by
  refine ⟨fun i => assemble (index p i),fun i => h.1 _,fun i j e =>
    (index p).injective (h.2.1 _ _ e), ?_⟩
  intro N hn
  obtain ⟨a,ha⟩ := h.2.2 N hn
  exact ⟨(index p).symm a,by simpa using ha⟩

end DenseEnumeration
