module

public import OrdinalLCA.ProblemDefs
public import OrdinalLCA.Base

open scoped Classical Topology

@[expose] public noncomputable section

namespace OrdinalLCA

open Finset

namespace Restriction

variable {X P : Type} {n : ℕ} {E : Edges n}

def index (s : Finset (Fin n)) : Fin s.card ↪o Fin n :=
  s.orderEmbOfFin rfl

lemma selected (s : Finset (Fin n)) (a : Fin s.card) : index s a ∈ s :=
  orderEmbOfFin_mem s rfl a

lemma represented {s : Finset (Fin n)} {a : Fin n} (ha : a ∈ s) :
    ∃ i, index s i = a := by
  change a ∈ Set.range (s.orderEmbOfFin rfl)
  rwa [range_orderEmbOfFin]

def graph (E : Edges n) (s : Finset (Fin n)) : Edges s.card :=
  fun a b => decide (Below E (index s b) (index s a) ∧ b ≠ a)

variable {s : Finset (Fin n)} {a b : Fin s.card}

lemma edge : graph E s a b = true ↔ Below E (index s b) (index s a) ∧ b ≠ a := by
  simp [graph]

lemma topological (ht : Topological E) (s : Finset (Fin n)) :
    Topological (graph E s) := by
  intro a b he
  obtain ⟨hb, hne⟩ := edge.mp he
  exact lt_of_le_of_ne ((index s).le_iff_le.mp (hb.le ht)) hne.symm

lemma path : Below (graph E s) a b ↔ Below E (index s a) (index s b) := by
  constructor
  · intro h
    induction h with
    | refl => exact Below.refl _
    | tail _ he ih => exact (edge.mp he).1.trans ih
  · intro h
    by_cases he : a = b
    · rw [he]
      exact Below.refl _
    exact Below.edge (edge.mpr ⟨h, he⟩)

def minimal (E : Edges n) (a b u : Fin n) : Prop :=
  Below E a u ∧ Below E b u ∧ ∀ v, Below E a v → Below E b v → Below E v u → v = u

lemma downward (ht : Topological E) {a b c : Fin n} (ha : Below E a c) (hb : Below E b c) :
    ∃ u, minimal E a b u ∧ Below E u c := by
  let candidates := univ.filter fun v => Below E a v ∧ Below E b v ∧ Below E v c
  have ex : candidates.Nonempty :=
    ⟨c, mem_filter.mpr ⟨mem_univ _, ha, hb, Below.refl _⟩⟩
  let u := candidates.max' ex
  obtain ⟨hau, hbu, huc⟩ := (mem_filter.mp (max'_mem candidates ex)).2
  refine ⟨u, ⟨hau, hbu, ?_⟩, huc⟩
  intro v hav hbv hvu
  exact le_antisymm (le_max' candidates v
    (mem_filter.mpr ⟨mem_univ _, hav, hbv, hvu.trans huc⟩)) (hvu.le ht)

lemma witnesses (ht : Topological E) (hr : rooted E) (a b : Fin n) :
    ∃ u v, minimal E a b u ∧ minimal E a b v ∧ (u = v → LCA E a b u) := by
  obtain ⟨r, h⟩ := hr
  obtain ⟨u, hu, _⟩ := downward ht (h a) (h b)
  by_cases he : LCA E a b u
  · exact ⟨u, u, hu, hu, fun _ => he⟩
  have hn : ¬ ∀ v, Below E a v → Below E b v → Below E u v :=
    fun hall => he ⟨hu.1, hu.2.1, hall⟩
  push Not at hn
  obtain ⟨c, ha, hb, huc⟩ := hn
  obtain ⟨v, hv, hvc⟩ := downward ht ha hb
  exact ⟨u, v, hu, hv, fun he => False.elim (huc (he.symm ▸ hvc))⟩

lemma at_lca {a b t : Fin s.card} {u v : Fin n}
    (hu : minimal E (index s a) (index s b) u)
    (hv : minimal E (index s a) (index s b) v)
    (he : u = v → LCA E (index s a) (index s b) u)
    (su : u ∈ s) (sv : v ∈ s) :
    LCA (graph E s) a b t ↔ LCA E (index s a) (index s b) (index s t) := by
  have hres (z : Fin n) (hz : minimal E (index s a) (index s b) z) (hs : z ∈ s)
      (hl : LCA (graph E s) a b t) : index s t = z := by
    obtain ⟨j, rfl⟩ := represented hs
    exact hz.2.2 _ (path.mp hl.1) (path.mp hl.2.1)
      (path.mp (hl.2.2 j (path.mpr hz.1) (path.mpr hz.2.1)))
  constructor
  · intro hl
    have htu := hres u hu su hl
    rw [htu]
    exact he (htu.symm.trans (hres v hv sv hl))
  · intro hl
    exact ⟨path.mpr hl.1, path.mpr hl.2.1,
      fun _ h1 h2 => path.mpr (hl.2.2 _ (path.mp h1) (path.mp h2))⟩

lemma preserve (Q : Problem X P) (label : X ↪ Fin n) (small : X ↪ Fin s.card)
    (hc : conforms Q E label)
    (hall : ∀ p t, LCA (graph E s) (small (Q.first p)) (small (Q.second p)) t ↔
        LCA E (label (Q.first p)) (label (Q.second p)) (index s t))
    (hsel : ∀ p v, LCA E (label (Q.first p)) (label (Q.second p)) v → v ∈ s) :
    conforms Q (graph E s) small := by
  constructor
  · intro p q h
    obtain ⟨u, v, hu, hv, he⟩ := hc.1 p q h
    obtain ⟨i, rfl⟩ := represented (hsel p u hu)
    obtain ⟨j, rfl⟩ := represented (hsel q v hv)
    refine ⟨i, j, (hall p i).mpr hu, (hall q j).mpr hv, ?_⟩
    simpa only [path, EmbeddingLike.apply_eq_iff_eq, ne_eq] using he
  · intro p q h
    obtain ⟨h1, h2⟩ := hc.2 p q h
    constructor
    · intro hm
      obtain ⟨u, v, hu, hv⟩ := h1 hm
      obtain ⟨i, rfl⟩ := represented (hsel p u hu)
      obtain ⟨j, rfl⟩ := represented (hsel q v hv)
      exact ⟨i, j, (hall p i).mpr hu, (hall q j).mpr hv⟩
    · intro i j hi hj hij
      obtain ⟨e, hn⟩ := h2 _ _ ((hall p i).mp hi) ((hall q j).mp hj) (path.mp hij)
      exact ⟨(index s).injective e, hn⟩

end Restriction
end OrdinalLCA
