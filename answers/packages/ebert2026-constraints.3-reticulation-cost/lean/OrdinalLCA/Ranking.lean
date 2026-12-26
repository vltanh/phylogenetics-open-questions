module

public import OrdinalLCA.Routes

open scoped Classical Topology

@[expose] public noncomputable section

namespace OrdinalLCA

open Finset

namespace Routing

variable {n k : ℕ} {G : Setup n k} {a b : V G} {x y : Fin n}

def tier (G : Setup n k) (a : V G) : Lex (Fin n × ℕ) :=
  toLex ((owners G a).max' (owned a), (owners G a).card)

lemma raising (hs : sound G) (he : arc G a b) : tier G a < tier G b := by
  apply Prod.Lex.lt_iff.mpr
  cases b with
  | inl v =>
    left
    change (owners G a).max' (owned a) < (owners G (.inl v)).max' (owned _)
    have hp := gate_arc hs he _ (max'_mem _ (owned a))
    simp only [owners, max'_singleton]
    exact lt_of_le_of_ne (hp.1.le hs.1) (Ne.symm hp.2)
  | inr p =>
    have hss : owners G a ⊂ owners G (.inr p) := hub_arc he
    have hle := le_max' _ _ (hss.1 (max'_mem _ (owned a)))
    exact (lt_or_eq_of_le hle).imp_right fun h => ⟨h, card_lt_card hss⟩

lemma ranked {A Z : Type} [Fintype A] [LinearOrder Z] (r : A → Z) :
    ∃ e : A ≃ Fin (Fintype.card A), ∀ a b, r a < r b → e a < e b := by
  let idn := Fintype.equivFin A
  let f := fun a => toLex (r a, idn a)
  have hi : Function.Injective f := by
    intro a b he
    exact idn.injective (congrArg (fun x => (ofLex x).2) he)
  let _inst : LinearOrder A := LinearOrder.lift' f hi
  let e := (Fintype.orderIsoFinOfCardEq A rfl).symm
  refine ⟨e.toEquiv, ?_⟩
  intro a b hab
  apply e.strictMono
  change f a < f b
  exact Prod.Lex.left _ _ hab

variable {m : ℕ} (e : V G ≃ Fin m)

def translate : Edges m := fun u v => decide (arc G (e.symm u) (e.symm v))

lemma cross : translate e (e a) (e b) = true ↔ arc G a b := by
  simp [translate]

lemma travel : Below (translate e) (e a) (e b) ↔ Relation.ReflTransGen (arc G) b a := by
  constructor
  · intro h
    have ht : ∀ u v, Below (translate e) v u → Relation.ReflTransGen (arc G) (e.symm u) (e.symm v) := by
      intro u v hv
      induction hv with
      | refl => exact .refl
      | tail _ h ih => exact ih.tail (of_decide_eq_true h)
    simpa using ht _ _ h
  · intro h
    induction h with
    | refl => exact Below.refl _
    | tail _ he ih => exact (Below.edge ((cross e).mpr he)).trans ih

lemma old_order (hs : sound G) :
    Below (translate e) (e (.inl x)) (e (.inl y)) ↔ Below G.E x y :=
  (travel e).trans (old_path hs)

lemma is_ordered (hs : sound G) (he : ∀ a b, tier G a < tier G b → e a < e b) :
    Topological (translate e) := by
  intro u v huv
  obtain ⟨a, rfl⟩ := e.surjective u
  obtain ⟨b, rfl⟩ := e.surjective v
  exact he a b (raising hs ((cross e).mp huv))

lemma tier_separated (h : Below (translate e) (e a) (e b)) (hs : sound G) :
    b = a ∨ tier G b < tier G a := by
  have ht := (travel e).mp h
  clear h
  induction ht with
  | refl => exact .inl rfl
  | tail _ h ih =>
    have hlt := raising hs h
    rcases ih with rfl | ih
    · exact .inr hlt
    · exact .inr (ih.trans hlt)

end Routing
end OrdinalLCA
