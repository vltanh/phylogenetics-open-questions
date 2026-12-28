module

public import AnchoredHybrids.Model

set_option autoImplicit false

@[expose] public section

namespace AnchoredHybridsDraft

open Finset Relation

namespace Proof

variable {I X V : Type*} [DecidableEq V] [Fintype I] [DecidableEq I]

section
variable {g : DAG V} {a b c : V}

lemma down (h : Descends g a b) (k : Descends g b c) : Descends g a c :=
  ReflTransGen.trans h k

lemma antisymm_down (h : Descends g a b) (k : Descends g b a) : a = b := by
  rcases reflTransGen_iff_eq_or_transGen.mp h with he | h
  · exact he.symm
  rcases reflTransGen_iff_eq_or_transGen.mp k with he | k
  · exact he
  exact (g.acyclic _ (h.trans k)).elim

lemma edge_ne (e : Edge g a b) : a ≠ b := by
  rintro rfl
  exact g.acyclic _ (.single e)

lemma leaf_end (hl : Leaf g a) (t : Descends g a b) : a = b := by
  rcases ReflTransGen.cases_head t with h | ⟨u,e,_⟩
  · exact h
  exact (hl u e).elim

lemma outside {x : V} (ha : Descends g b a)
    (h : ∃ c, IsLCA g a x c ∧ Descends g c b ∧ c ≠ b) :
    ¬ Descends g b x := by
  obtain ⟨u,hu,hb,hn⟩ := h
  exact fun hx => hn (antisymm_down hb (hu.2.2 _ ha hx))

end

@[simp] lemma in_sig {g : DAG V} {row : I ↪ V} {x : V} {i : I} :
    i ∈ ActualSignature g row x ↔ Descends g (row i) x := by
  classical
  simp [ActualSignature]

section
variable [PartialOrder I] [DecidableLE I]

@[simp] lemma in_principal {i j : I} : j ∈ Principal i ↔ i ≤ j := by
  simp [Principal]

/-- `lem:forcing` -/
theorem anchored_constraints_force_signatures
    (m : X → Finset I) (g : DAG V) (row : I ↪ V) (leaf : LeafLabel I X ↪ V)
    (h : RealizesAnchored m g row leaf) :
    (∀ x, ActualSignature g row (leaf x) = Augmented m x) ∧
    ∀ i, ActualSignature g row (row i) = Principal i := by
  have H (x : LeafLabel I X) (i : I) :
      Descends g (row i) (leaf x) ↔ i ∈ Augmented m x := by
    have hx := (h.2.2 i).2 x
    split at hx
    · exact iff_of_true hx.1 ‹_›
    exact iff_of_false (outside (h.2.2 i).1.1 hx) ‹_›
  constructor
  · intro x
    ext i
    exact in_sig.trans (H x i)
  intro i
  ext j
  rw [in_sig,in_principal]
  constructor
  · intro e
    have hx := (H _ j).mp (down e (h.2.2 i).1.1)
    exact in_principal.mp hx
  intro hij
  rcases hij.eq_or_lt with h | he
  · rw [h]
    exact .refl
  exact h.2.1 i j he

end

lemma hybrid_edge_iff {g : DAG V} {v : V} :
    Hybrid g v ↔ ∃ a b, Edge g a v ∧ Edge g b v ∧ a ≠ b := by
  rw [Hybrid,one_lt_card]
  constructor
  · rintro ⟨⟨a,x⟩,ha,⟨b,y⟩,hb,hne⟩
    obtain ⟨e,hx : x = v⟩ := mem_filter.mp ha
    obtain ⟨f,hy : y = v⟩ := mem_filter.mp hb
    subst x y
    exact ⟨a,b,e,f,fun h => hne (Prod.ext h rfl)⟩
  rintro ⟨a,b,e,f,hn⟩
  exact ⟨(a,v),mem_filter.mpr ⟨e,rfl⟩,(b,v),mem_filter.mpr ⟨f,rfl⟩,
    fun h => hn (congrArg Prod.fst h)⟩

def Highest (g : DAG V) (row : I ↪ V) (v : V) : Prop :=
  ∀ u, Descends g u v → ActualSignature g row u = ActualSignature g row v → u = v

lemma exists_highest [Fintype V] (g : DAG V) (row : I ↪ V) (x : V) :
    ∃ v, Highest g row v ∧ ActualSignature g row v = ActualSignature g row x := by
  let R := TransGen (Edge g)
  let : IsTrans _ R := ⟨fun _ _ _ h k => TransGen.trans h k⟩
  let : Std.Irrefl R := ⟨fun v => g.acyclic v⟩
  obtain ⟨v,hv,hmin⟩ := (Finite.wellFounded_of_trans_of_irrefl R).has_min
    {u | ActualSignature g row u = ActualSignature g row x} ⟨x,rfl⟩
  refine ⟨v,?_,hv⟩
  intro u hu hs
  rcases reflTransGen_iff_eq_or_transGen.mp hu with he | he
  · exact he.symm
  exact (hmin u (hs.trans hv) he).elim

lemma highest_hybrid {g : DAG V} {row : I ↪ V} {v : V}
    (hh : Highest g row v) (hne : (ActualSignature g row v).Nonempty)
    (hn : ∀ i, v ≠ row i) : Hybrid g v := by
  have pred (i : I) (hi : i ∈ ActualSignature g row v) :
      ∃ u, Edge g u v ∧ Descends g (row i) u := by
    obtain ⟨u,k,e⟩ := (ReflTransGen.cases_tail (in_sig.mp hi)).resolve_left (hn i)
    exact ⟨u,e,k⟩
  obtain ⟨i,hi⟩ := hne
  obtain ⟨u,e,_⟩ := pred i hi
  by_contra no
  apply edge_ne e
  apply hh u (.single e)
  ext j
  constructor
  · exact fun hj => in_sig.mpr (down (in_sig.mp hj) (.single e))
  intro hj
  obtain ⟨w,f,hw⟩ := pred j hj
  have hwu : w = u := by
    by_contra hn
    exact no (hybrid_edge_iff.mpr ⟨w,u,f,e,hn⟩)
  exact in_sig.mpr (hwu ▸ hw)

end Proof

end AnchoredHybridsDraft
