module

public import GeneratorGrowth.BridgeDefs
public import GeneratorGrowth.Graphs

public section
noncomputable section

namespace GeneratorGrowth
open Finset
attribute [local instance] Classical.propDecidable

variable {V : Type*} [DecidableEq V] {G : Raw V} {S T : Finset V} {r x y z : V}

omit [DecidableEq V] in
theorem Pendant.stays (h : Pendant G S x y) (u v : V) (hu : u ∈ S) (he : Edge G u v) : v ∈ S := by
  rcases h.2.2.2 u v he with e | ⟨rfl,_⟩
  · exact e.mp hu
  · exact (h.1 hu).elim

variable [Fintype V]

theorem Pendant.outside (hr : RootPattern G r) (ha : Ranked G) (h : Pendant G S x y) : r ∉ S :=
  fun mem => h.1 ((root_reaches hr ha x).preserves (· ∈ S) h.stays mem)

theorem Pendant.descends (hr : RootPattern G r) (ha : Ranked G) (h : Pendant G S x y)
    (hz : z ∈ S) : Walk (Edge G) y z := by
  have claim (v) (path : Walk (Edge G) r v) : v ∈ S → Walk (Edge G) y v := by
    induction path with
    | refl => exact fun mem => (h.outside hr ha mem).elim
    | @append v w _ edge ih =>
      intro mem
      rcases h.2.2.2 v w edge with e | ⟨_,rfl⟩
      · exact (ih (e.mpr mem)).append edge
      · exact .refl _
  exact claim _ (root_reaches hr ha z) hz

theorem terminal_disjoint (hr : RootPattern G r) (ha : Ranked G)
    (h : Terminal G S) (k : Terminal G T) (ne : S ≠ T) : Disjoint S T := by
  obtain ⟨a,b,hs⟩ := h.1
  obtain ⟨c,d,ht⟩ := k.1
  have bs : b ∉ T := by
    intro mem
    have sub : S ⊆ T := fun v hv => (hs.descends hr ha hv).preserves (· ∈ T) ht.stays mem
    exact ne (Subset.antisymm sub (k.2 S h.1 sub))
  have dt : d ∉ S := by
    intro mem
    have sub : T ⊆ S := fun v hv => (ht.descends hr ha hv).preserves (· ∈ S) hs.stays mem
    exact ne (Subset.antisymm (h.2 T k.1 sub) sub)
  have step (u v : V) (old : ¬(u ∈ S ∧ u ∈ T)) (he : Edge G u v) : ¬(v ∈ S ∧ v ∈ T) := by
    rintro ⟨vs,vt⟩
    rcases hs.2.2.2 u v he with e | ⟨_,rfl⟩
    · rcases ht.2.2.2 u v he with f | ⟨_,rfl⟩
      · exact old ⟨e.mpr vs,f.mpr vt⟩
      · exact dt vs
    · exact bs vt
  apply disjoint_left.mpr
  intro v vs vt
  exact (root_reaches hr ha v).preserves (fun u => ¬(u ∈ S ∧ u ∈ T)) step
    (fun mem => hs.outside hr ha mem.1) ⟨vs,vt⟩

theorem excludes_branch (hr : RootPattern G r) (ha : Ranked G) (hb : Biconnected G)
    (S : Finset V) : ¬Branch G S := by
  rintro ⟨x,y,h⟩
  have all (z) (hz : z ≠ x) : z ∈ S := by
    have ne : y ≠ x := fun he => h.1 (he ▸ h.2.1)
    refine (hb x y z ne hz).preserves (· ∈ S) ?_ h.2.1
    rintro u v hu ⟨_,vn,huv|hvu⟩
    · exact h.stays u v hu huv
    · rcases h.2.2.2 _ _ hvu with e | ⟨ex,_⟩
      · exact e.mpr hu
      · exact (vn ex).elim
  have eq : r = x := Classical.byContradiction fun ne => h.outside hr ha (all r ne)
  subst x
  have only (v : V) (hv : v ≠ y) : (G r v).val = 0 := by
    by_cases he : v = r
    · exact he ▸ ranked_no_loop ha r
    by_contra ne
    rcases h.2.2.2 r v (Nat.pos_of_ne_zero ne) with e | ⟨_,eq⟩
    · exact h.1 (e.mpr (all _ he))
    · exact hv eq
  have sum : outdegree G r = 1 := by
    unfold outdegree
    rw [sum_eq_single y (fun v _ hv => only v hv) (by simp),h.2.2.1]
  exact (by omega : (2 : ℕ) ≠ 1) (hr.2.1.symm.trans sum)

private def Side (G : Raw V) (c : V) (S : Finset V) : Prop :=
  c ∉ S ∧ S.Nonempty ∧
    ∀ u v, u ≠ c → v ≠ c → Edge G u v → (u ∈ S ↔ v ∈ S)

private def incident (G : Raw V) (c : V) (S : Finset V) (v : V) :=
  if v ∈ S then (G c v).val + (G v c).val else 0

private theorem side_positive (hr : RootPattern G r) (ha : Ranked G) {c : V}
    (h : Side G c S) : 0 < ∑ v, incident G c S v := by
  by_contra! hz
  have no (v) (m : v ∈ S) : (G c v).val + (G v c).val = 0 := by
    have bound := single_le_sum (s := univ) (f := incident G c S)
      (fun _ _ => Nat.zero_le _) (mem_univ v)
    simp only [incident,ite_eq_left m] at bound
    exact Nat.eq_zero_of_le_zero (bound.trans hz)
  have same (u v) (he : Edge G u v) : u ∈ S ↔ v ∈ S := by
    by_cases hu : u = c
    · subst u
      refine ⟨fun m => (h.1 m).elim,fun m => ?_⟩
      have e := no v m
      unfold Edge at he
      omega
    by_cases hv : v = c
    · subst v
      refine ⟨fun m => ?_,fun m => (h.1 m).elim⟩
      have e := no u m
      unfold Edge at he
      omega
    exact h.2.2 _ _ hu hv he
  have fixed (v) : r ∈ S ↔ v ∈ S := by
    have path := root_reaches hr ha v
    induction path with
    | refl => exact Iff.rfl
    | append _ e ih => exact ih.trans (same _ _ e)
  obtain ⟨u,hu⟩ := h.2.1
  exact h.1 ((fixed c).mp ((fixed u).mpr hu))

private theorem side_one {c : V} (h : Side G c S) (hs : (∑ v, incident G c S v) = 1) :
    ∃ T, Branch G T := by
  obtain ⟨z,hz,hrest⟩ := sum_one_support _ hs
  have mem : z ∈ S := by
    by_contra hn
    simp [incident,hn] at hz
  simp only [incident,ite_eq_left mem] at hz
  have cross (u v) (e : Edge G u v) (ne : ¬(u ∈ S ↔ v ∈ S)) :
      (u = c ∧ v = z) ∨ (u = z ∧ v = c) := by
    by_cases hu : u = c
    · subst u
      have m : v ∈ S := by simpa [h.1] using ne
      refine Or.inl ⟨rfl,?_⟩
      by_contra n
      have bad := hrest v n
      simp only [incident,ite_eq_left m] at bad
      unfold Edge at e
      omega
    have hv : v = c := Classical.byContradiction fun hn => ne (h.2.2 u v hu hn e)
    subst v
    have m : u ∈ S := by simpa [h.1] using ne
    refine Or.inr ⟨?_,rfl⟩
    by_contra n
    have bad := hrest u n
    simp only [incident,ite_eq_left m] at bad
    unfold Edge at e
    omega
  by_cases pos : (G c z).val = 1
  · refine ⟨S,c,z,h.1,mem,pos,?_⟩
    intro u v e
    by_cases ne : u ∈ S ↔ v ∈ S
    · exact Or.inl ne
    rcases cross _ _ e ne with m | ⟨rfl,rfl⟩
    · exact Or.inr m
    · unfold Edge at e
      omega
  · refine ⟨Sᶜ,z,c,by simpa using mem,mem_compl.mpr h.1,by omega,?_⟩
    intro u v e
    by_cases ne : u ∈ S ↔ v ∈ S
    · exact Or.inl (by simp [ne])
    rcases cross _ _ e ne with ⟨rfl,rfl⟩ | m
    · unfold Edge at e
      omega
    · exact Or.inr m

theorem branch_of_cut (hr : RootPattern G r) (ha : Ranked G) (hb : ¬Biconnected G) :
    ∃ S, Branch G S := by
  unfold Biconnected at hb
  push Not at hb
  obtain ⟨c,u,v,hu,hv,h⟩ := hb
  let A := univ.filter (fun w => w ≠ c ∧ Walk (AwayEdge G c) u w)
  let B := univ.filter (fun w => w ≠ c ∧ w ∉ A)
  have sideA : Side G c A := by
    refine ⟨by simp [A],⟨u,mem_filter.mpr ⟨mem_univ _,hu,.refl _⟩⟩,?_⟩
    intro p q hp hq e
    simp only [A, mem_filter, mem_univ, true_and]
    exact ⟨fun a => ⟨hq,a.2.append ⟨hp,hq,.inl e⟩⟩,fun a => ⟨hp,a.2.append ⟨hq,hp,.inr e⟩⟩⟩
  have sideB : Side G c B := by
    refine ⟨by simp [B],⟨v,by simp [B,A,hv,h]⟩,?_⟩
    intro p q hp hq e
    simp [B,hp,hq,sideA.2.2 p q hp hq e]
  have small : indegree G c + outdegree G c ≤ 3 := by
    by_cases eq : c = r
    · subst c
      rw [hr.1,hr.2.1]
      decide
    rcases hr.2.2 c eq with k|k|k <;> omega
  have limit : (∑ w, incident G c A w) + (∑ w, incident G c B w) ≤ 3 := by
    apply le_trans _ small
    rw [← sum_add_distrib,indegree,outdegree,← sum_add_distrib]
    apply sum_le_sum
    intro w _
    by_cases m : w ∈ A <;> by_cases n : w = c <;>
      simp [incident,B,m,n,sideA.1,Nat.add_comm]
  have pos := side_positive hr ha sideA
  have pos' := side_positive hr ha sideB
  by_cases done : (∑ w, incident G c A w) = 1
  · exact side_one sideA done
  · exact side_one sideB (by omega)

theorem no_terminal_iff (hr : RootPattern G r) (ha : Ranked G) :
    (¬ ∃ S, Terminal G S) ↔ Biconnected G := by
  constructor
  · intro nt
    by_contra hb
    obtain ⟨S,hS⟩ := branch_of_cut hr ha hb
    have pos : (univ.filter (Branch G)).Nonempty := ⟨S,by simp [hS]⟩
    obtain ⟨T,ht,hmin⟩ := exists_min_image _ Finset.card pos
    refine nt ⟨T,(mem_filter.mp ht).2,?_⟩
    intro U hu sub
    exact (eq_of_subset_of_card_le sub (hmin U (by simp [hu]))).symm.subset
  · rintro hb ⟨S,h⟩
    exact excludes_branch hr ha hb S h.1

omit [Fintype V] [DecidableEq V] in
private theorem branch_map {p : Equiv.Perm V} (hp : Preserves G p) (h : Branch G S) :
    Branch G (S.map p.toEmbedding) := by
  obtain ⟨a,b,h⟩ := h
  refine ⟨p a,p b,by simpa using h.1,by simpa using h.2.1,?_,?_⟩
  · rw [← hp]
    exact h.2.2.1
  · intro u v
    obtain ⟨x,rfl⟩ := p.surjective u
    obtain ⟨y,rfl⟩ := p.surjective v
    intro e
    have edge : Edge G x y := by simpa only [Edge,hp x y] using e
    simpa using h.2.2.2 x y edge

omit [Fintype V] [DecidableEq V] in
theorem terminal_map {p : Equiv.Perm V} (hp : Preserves G p) (h : Terminal G S) :
    Terminal G (S.map p.toEmbedding) := by
  have inv : Preserves G p.symm := fun x y => by simpa using (hp (p.symm x) (p.symm y)).symm
  refine ⟨branch_map hp h.1,?_⟩
  intro T ht sub
  have small : T.map p.symm.toEmbedding ⊆ S := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
    obtain ⟨z,hz,eq⟩ := mem_map.mp (sub hy)
    simpa [← eq] using hz
  have back := h.2 _ (branch_map inv ht) small
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
  obtain ⟨z,hz,eq⟩ := mem_map.mp (back hy)
  simpa [← eq] using hz

theorem marking_weight (hr : RootPattern G r) (ha : Ranked G) (p : Equiv.Perm V) :
    markWeight G p = if Biconnected G then 1 else 0 := by
  classical
  have empty : blocks G p = ∅ ↔ ¬ ∃ S, Terminal G S := by
    simp [blocks,filter_eq_empty_iff]
  unfold markWeight
  rw [sum_powerset_neg_one_pow_card]
  have eq := empty.trans (no_terminal_iff hr ha)
  by_cases hb : Biconnected G
  · simp [eq.mpr hb,hb]
  · simp [mt eq.mp hb,hb]

theorem batch_weight {A : Type*} (S : Finset A) (h : S.Nonempty) :
    (∑ B ∈ S.powerset with B.Nonempty, -((-1 : ℤ)^B.card)) = 1 := by
  classical
  have hs := sum_powerset_neg_one_pow_card_of_nonempty h
  rw [← sum_filter_add_sum_filter_not S.powerset Finset.Nonempty] at hs
  have eq : S.powerset.filter (fun B => ¬B.Nonempty) = {∅} := by ext; simp; rintro rfl; exact empty_subset _
  rw [eq,sum_singleton,card_empty,pow_zero] at hs
  rw [sum_neg_distrib]
  omega

end GeneratorGrowth
