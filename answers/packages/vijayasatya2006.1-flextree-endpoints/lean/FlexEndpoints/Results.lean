module

public import FlexEndpoints.Model

set_option autoImplicit false

@[expose] public section

namespace FlexEndpoints
open scoped BigOperators

variable {n : ℕ} (T : ParentTree n) (g : Genotype n)

theorem parity_indicator (d e t : ℕ) (he : e ≤ 1) (_ht : t ≤ 1)
    (h : d = e + 2 * t) :
    e = 1 ↔ d % 2 = 1 := by
  omega

theorem local_dependence (T' : ParentTree n) (v : Fin (n + 1))
    (hp : ∀ i, T.parent i = v ↔ T'.parent i = v) :
    degree T g v = degree T' g v ∧
      (v ∈ endVertices T g ↔ v ∈ endVertices T' g) := by
  have hcount : childCount T g.hetero v = childCount T' g.hetero v := by
    unfold childCount
    congr 1
    ext i
    simp only [Finset.mem_filter]
    exact and_congr_right (fun _ => hp i)
  have hdegree : degree T g v = degree T' g v := by
    unfold degree
    rw [hcount]
  refine ⟨hdegree, ?_⟩
  unfold endVertices
  split <;> simp [hdegree]

theorem deferred_parent_domain {V : Type*} [DecidableEq V]
    (p0 alt p : V) (alternates : Finset V)
    (ha : alt ∈ alternates) (hp : p = p0 ∨ p = alt) :
    p ∈ insert p0 alternates := by
  rcases hp with rfl | rfl <;> simp [ha]

theorem separate_component_minima {A B : Type*} (f : A → ℕ) (g : B → ℕ)
    (a : A) (b : B) (ha : ∀ x, f a ≤ f x) (hb : ∀ y, g b ≤ g y) :
    ∀ pair : A × B, f a + g b ≤ f pair.1 + g pair.2 := by
  intro p
  exact add_le_add (ha p.1) (hb p.2)

private theorem lastShared_not_hetero :
    lastShared g ∉ g.hetero := by
  classical
  by_cases hs : g.shared.Nonempty
  · obtain ⟨v,hv,hmax⟩ := Finset.exists_max_image g.shared id hs
    have he : lastShared g = v := by
      unfold lastShared
      apply le_antisymm (Finset.sup_le hmax)
      exact Finset.le_sup (f := id) hv
    rw [he]
    exact fun hmem => Finset.disjoint_left.mp g.disjoint hv hmem
  · have he : g.shared = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    have hbot : (⊥ : Fin (n+1)) = 0 := rfl
    simpa [lastShared, he, hbot] using g.heteroRoot

private theorem minimum_hetero_parent (h : FeasibleRow T g) (hn : g.hetero.Nonempty) :
    ∃ i ∈ g.hetero, T.parent i = lastShared g ∧
      ∀ j ∈ g.hetero, i ≤ j := by
  obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image g.hetero id hn
  have hpr := h.2.2.1 i hi
  rw [Finset.mem_insert] at hpr
  have hprec := T.precedes i (fun hzero => g.heteroRoot (hzero ▸ hi))
  refine ⟨i,hi,?_,hmin⟩
  rcases hpr with hp | hp
  · exact hp
  · exact (not_le_of_gt hprec (hmin _ hp)).elim

theorem last_active_forced (h : FeasibleRow T g) :
    lastActive g ∈ endVertices T g := by
  classical
  by_cases hh : g.hetero = ∅
  · simp [endVertices, lastActive, lastShared, hh]
  have hn := Finset.ne_empty_iff_nonempty.mp hh
  obtain ⟨i,hi,hp,_⟩ := minimum_hetero_parent T g h hn
  have hprec := T.precedes i (fun hz => g.heteroRoot (hz ▸ hi))
  have hia : i ≤ lastActive g := Finset.le_sup (f := id) (Finset.mem_union_right _ hi)
  have hlt : lastShared g < lastActive g := by
    rw [← hp]
    exact hprec.trans_le hia
  obtain ⟨m,hm,hmax⟩ := Finset.exists_max_image (g.shared ∪ g.hetero) id
    ⟨i, Finset.mem_union_right _ hi⟩
  have hma : lastActive g = m :=
    le_antisymm (Finset.sup_le hmax) (Finset.le_sup (f := id) hm)
  have hmh : m ∈ g.hetero := by
    rcases Finset.mem_union.mp hm with hs | hh
    · exact (not_le_of_gt hlt (hma ▸ Finset.le_sup (f := id) hs)).elim
    · exact hh
  have hz : childCount T g.hetero m = 0 := by
    unfold childCount
    rw [Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    obtain ⟨hj, hpm⟩ := Finset.mem_filter.mp hj
    have hless := T.precedes j (fun h0 => g.heteroRoot (h0 ▸ hj))
    rw [hpm] at hless
    exact not_le_of_gt hless (hmax j (Finset.mem_union_right _ hj))
  rw [endVertices, ite_eq_right hh, hma, Finset.mem_filter]
  exact ⟨Finset.mem_univ _, by simp [degree,hmh,hz]⟩

theorem degree_sum : (∑ v, degree T g v) = 2 * g.hetero.card := by
  have hc : (∑ v, childCount T g.hetero v) = g.hetero.card := by
    simpa [childCount] using Finset.sum_card_fiberwise_eq_card_filter g.hetero
      (Finset.univ : Finset (Fin (n+1))) T.parent
  have hi : (∑ v : Fin (n+1), if v ∈ g.hetero then (1 : ℕ) else 0) = g.hetero.card := by
    rw [← Finset.sum_filter]
    simp
  simp only [degree, Finset.sum_add_distrib, hi, hc]
  omega

theorem heterozygous_endpoint_count (h : FeasibleRow T g) (hn : g.hetero.Nonempty) :
    (endVertices T g).card = 2 := by
  classical
  obtain ⟨i,hi,hp,_⟩ := minimum_hetero_parent T g h hn
  have hzero (v : Fin (n+1)) (hv : v ∉ insert (lastShared g) g.hetero) : degree T g v = 0 := by
    have hvh : v ∉ g.hetero := fun hvh => hv (Finset.mem_insert_of_mem hvh)
    have hz : childCount T g.hetero v = 0 := by
      unfold childCount
      rw [Finset.card_eq_zero]
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hx,he⟩ := Finset.mem_filter.mp hx
      exact hv (he ▸ h.2.2.1 x hx)
    simp [degree,hvh,hz]
  have hpos (v : Fin (n+1)) (hv : v ∈ insert (lastShared g) g.hetero) : 0 < degree T g v := by
    by_cases hh : v ∈ g.hetero
    · simp [degree, hh]
    have hve : v = lastShared g := (Finset.mem_insert.mp hv).resolve_right hh
    subst v
    have hc : 0 < childCount T g.hetero (lastShared g) :=
      Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi,hp⟩⟩
    simpa [degree, hh] using hc
  have hpt (v : Fin (n+1)) :
      degree T g v + (if degree T g v = 1 then 1 else 0) =
        (if v ∈ insert (lastShared g) g.hetero then 2 else 0) := by
    by_cases hv : v ∈ insert (lastShared g) g.hetero
    · rw [ite_eq_left hv]
      have hp := hpos v hv
      have hb := h.2.2.2 v
      split <;> omega
    · simp [hv,hzero v hv]
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin (n+1)))) rfl (fun v _ => hpt v)
  have hactive :
      (∑ v : Fin (n+1), if v ∈ insert (lastShared g) g.hetero then (2 : ℕ) else 0) =
        2 * (g.hetero.card + 1) := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, Finset.card_insert_of_notMem (lastShared_not_hetero g)]
    exact Nat.mul_comm _ _
  have hend : (∑ v : Fin (n+1), if degree T g v = 1 then (1 : ℕ) else 0) =
      (endVertices T g).card := by
    rw [← Finset.sum_filter]
    simp [endVertices, hn.ne_empty]
  rw [Finset.sum_add_distrib, degree_sum, hend, hactive] at hsum
  omega

private theorem pathSites_max (v : Fin (n + 1)) : (pathSites T v).sup id = v := by
  classical
  have hdecr (u : Fin (n+1)) : T.parent u ≤ u := by
    by_cases hu : u = 0
    · subst u; rw [T.root]
    · exact (T.precedes u hu).le
  have hb (k : ℕ) : (T.parent^[k]) v ≤ v := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (hdecr _).trans ih
  apply le_antisymm
  · apply Finset.sup_le
    intro u hu
    unfold pathSites at hu
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hu).2
    exact hb k
  · by_cases hv : v = 0
    · simp [hv]
    have hm : v ∈ pathSites T v := by
      unfold pathSites
      exact Finset.mem_erase.mpr ⟨hv, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩⟩
    exact Finset.le_sup (f := id) hm

theorem homozygous_endpoints (u v : Fin (n + 1)) (hh : g.hetero = ∅)
    (h : Explains T g u v) : endVertices T g = {u,v} := by
  have hsub : pathSites T u = pathSites T v := by
    apply Finset.Subset.antisymm
    · intro i hi
      by_contra hn
      have hm : i ∈ (pathSites T u \ pathSites T v) ∪ (pathSites T v \ pathSites T u) :=
        Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi,hn⟩)
      rw [h.2,hh] at hm
      exact Finset.notMem_empty i hm
    · intro i hi
      by_contra hn
      have hm : i ∈ (pathSites T u \ pathSites T v) ∪ (pathSites T v \ pathSites T u) :=
        Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hi,hn⟩)
      rw [h.2,hh] at hm
      exact Finset.notMem_empty i hm
  have huv : u = v := by rw [← pathSites_max T u, hsub, pathSites_max T v]
  have hs : g.shared = pathSites T v := by rw [← h.1,hsub,Finset.inter_self]
  simp [endVertices,hh,lastShared,hs,huv,pathSites_max]

theorem occupied_count_of_endpoint_sets {R : Type*} [Fintype R] (rows : R → Genotype n)
    (u v : R → Fin (n + 1)) (h : ∀ r, endVertices T (rows r) = {u r,v r}) :
    (occupied T rows).card = ((Finset.univ.image u) ∪ (Finset.univ.image v)).card := by
  classical
  congr 1
  ext x
  simp only [occupied, Finset.mem_biUnion, Finset.mem_univ, true_and, h, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨r, hr | hr⟩
    · exact Or.inl ⟨r,hr.symm⟩
    · exact Or.inr ⟨r,hr.symm⟩
  · rintro (⟨r,hr⟩ | ⟨r,hr⟩)
    · exact ⟨r,Or.inl hr.symm⟩
    · exact ⟨r,Or.inr hr.symm⟩

end FlexEndpoints
