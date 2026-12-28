module

public import FullTreeClosure.Semantic

set_option autoImplicit false

@[expose] public section

namespace FullTreeClosureDraft.Proof
open Finset Relation


open FullTreeClosureDraft.Cubic
variable {V : Type*} [DecidableEq V] [Fintype V]

lemma half_cover (G : Cubic V) (B : Finset V) (k : G.Cover B) :
    Fintype.card V ≤ 2 * B.card := by
  classical
  let S := fun v => ({G.a v,G.b v,G.c v} : Finset V)
  have mem (v w) : w ∈ S v ↔ G.Adj v w := by simp [S,Adj]
  have degree (v) : (S v).card = 3 := by
    unfold S
    rw [card_insert_of_notMem (by simp [G.ab,G.ac]),card_pair (G.bc v)]
  have t : Bᶜ.card * 3 ≤ B.card * 3 := by
    apply card_mul_le_card_mul G.Adj
    · intro v hv
      rw [←degree v]
      apply card_le_card
      intro w hw
      have e := (mem _ _).mp hw
      exact (mem_bipartiteAbove _).mpr ⟨(k v w e).resolve_left (mem_compl.mp hv),e⟩
    intro v _
    rw [←degree v]
    apply card_le_card
    intro w hw
    exact (mem _ _).mpr (G.symm w v ((mem_bipartiteBelow _).mp hw).2)
  rw [card_compl] at t
  omega

/-- `cor:gap` Exact optimum and the two inequalities for an L-reduction. -/
theorem cover_gap [Nonempty V] (G : Cubic V) (B : Finset V) (h : G.Cover B)
    (m : ∀ C, G.Cover C → B.card ≤ C.card) :
    Minimum G.order (4 * Fintype.card V + B.card) ∧
    4 * Fintype.card V + B.card ≤ 9 * B.card ∧
    ∀ A, Represents G.order A → G.Cover (decode A) ∧
      (decode A).card - B.card ≤ A.card - (4 * Fintype.card V + B.card) := by
  have w : NetworkOrder G.order := rooted_of_shallow (circuit_shallow G.circuit)
  refine ⟨minimum_of_optimum w ⟨?_,_,cover_upper G B h⟩,?_,?_⟩
  · intro A k
    obtain ⟨c,e⟩ := cover_lower G A k
    exact (Nat.add_le_add_left (m _ c) _).trans e
  · have := half_cover G B h
    omega
  intro A r
  obtain ⟨c,e⟩ := cover_lower G A ((represents_iff _ _ w).mp r).2
  exact ⟨c,by omega⟩

open Circuit

/-- `thm:circuit` Equal LCAs introduce no choice of orientation in a circuit order. -/
theorem circuit_antisymm (D : Circuit V) (p q : Label (Leaf V)) (k : D.order p q)
    (t : D.order q p) : p = q := by
  have f {a b : Label (Leaf V)} (e : D.order a b) (hb : (∃ x, b = diagonal x) ∨
      (∃ v, b = pair (some v))) (ha : a.val.card ≠ 1 ∨ b.val.card = 1) : a = b := by
    have j := e.2.2
    rcases hb with ⟨x,rfl⟩|⟨u,rfl⟩
    · rw [mask_leaf] at j
      exact small_label j
    rw [mask_pair] at j
    obtain ⟨i,rfl⟩ := e.1.resolve_left (ha.resolve_right (by simp [pair_card]))
    rw [unique_layer j]
  rcases active_cases k.1 with ⟨x,rfl⟩|⟨i,rfl⟩
  · exact (f t (.inl ⟨_,rfl⟩) (.inr (card_singleton _))).symm
  rcases active_cases t.1 with ⟨x,rfl⟩|⟨j,rfl⟩
  · exact f k (.inl ⟨_,rfl⟩) (.inr (card_singleton _))
  cases j with
  | some v => exact f k (.inr ⟨v,rfl⟩) (.inl (by simp [pair_card]))
  | none =>
    cases i with
    | none => rfl
    | some v => exact (f t (.inr ⟨v,rfl⟩) (.inl (by simp [pair_card]))).symm

/-- `thm:circuit` Distinct supported proper pairs have no common endpoint. -/
theorem circuit_disjoint (D : Circuit V) (p q : Label (Leaf V))
    (k : D.order p p) (t : D.order q q) (hp : p.val.card = 2)
    (hq : q.val.card = 2) (ne : p ≠ q) : Disjoint p.val q.val := by
  obtain ⟨i,rfl⟩ := k.1.resolve_left (by omega)
  obtain ⟨j,rfl⟩ := t.1.resolve_left (by omega)
  refine disjoint_left.mpr ?_
  exact fun _ x y => ne (congrArg pair ((pair_point x).symm.trans (pair_point y)))

omit [Fintype V] in
/-- Keep one vertex and skip its listed neighbours. Every nonempty subset
of the retained vertices has a vertex with no listed neighbour inside. -/
lemma peel (S : Finset V) (adj : V → Finset V) (d : ℕ)
    (irref : ∀ v, v ∉ adj v) (bound : ∀ v, (adj v).card ≤ d) :
    ∃ U ⊆ S, S.card ≤ (d + 1) * U.card ∧
      ∀ T : Set V, T.Nonempty → (∀ x ∈ T, x ∈ U) → ∃ v ∈ T, ∀ w ∈ T, w ∉ adj v := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases empty : S = ∅
    · subst S
      exact ⟨∅,Subset.refl _,by simp,fun _ ⟨x,hx⟩ h => (notMem_empty x (h x hx)).elim⟩
    obtain ⟨v,hv⟩ := ne_empty_iff_nonempty.mp empty
    let R := S \ insert v (adj v)
    have sub : R ⊆ S := sdiff_subset
    have drop : v ∉ R := fun h => (mem_sdiff.mp h).2 (mem_insert_self _ _)
    have lt : R ⊂ S := ⟨sub,fun h => drop (h hv)⟩
    obtain ⟨U,ur,card,prop⟩ := ih R lt
    refine ⟨insert v U,insert_subset hv (ur.trans sub),?_,?_⟩
    · have cover : S ⊆ R ∪ insert v (adj v) := by
        intro x xs
        by_cases e : x ∈ insert v (adj v)
        · exact mem_union_right _ e
        exact mem_union_left _ (mem_sdiff.mpr ⟨xs,e⟩)
      have t := (card_le_card cover).trans (card_union_le _ _)
      have a := card_insert_le v (adj v)
      have b := bound v
      rw [card_insert_of_notMem (fun h => drop (ur h)),Nat.mul_succ]
      omega
    intro T t h
    by_cases vt : v ∈ T
    · refine ⟨v,vt,?_⟩
      intro w wt
      rcases mem_insert.mp (h w wt) with rfl|wu
      · exact irref _
      exact fun z => (mem_sdiff.mp (ur wu)).2 (mem_insert_of_mem z)
    exact prop T t (fun x xt => (mem_insert.mp (h x xt)).resolve_left (fun e => vt (e ▸ xt)))

/-- `cor:gap` The complement of the retained set is a hitting set.
The corresponding generator has approximation ratio at most 4/3. -/
theorem circuit_approx [Nonempty V] (D : Circuit V) :
    ∃ S : Finset V, D.Hits S ∧ 3 * S.card ≤ 2 * Fintype.card V ∧
      Represents D.order (D.arcs S) ∧
      ∀ A, Represents D.order A → 3 * (D.arcs S).card ≤ 4 * A.card := by
  let adj := fun v => ({D.pred v false, D.pred v true} : Finset V)
  obtain ⟨U,_,size,safe⟩ := peel univ adj 2
    (by intro v; simp [adj,Ne.symm (D.irref v false),Ne.symm (D.irref v true)])
    (fun _ => card_le_two)
  have hit : D.Hits Uᶜ := by
    intro T t trap
    by_contra! miss
    obtain ⟨v,vt,h⟩ := safe T t (fun x xt => by
      by_contra hx
      exact miss x (mem_compl.mpr hx) xt)
    obtain ⟨b,hb⟩ := trap v vt
    exact h _ hb (by cases b <;> simp [adj])
  have w := rooted_of_shallow (circuit_shallow D)
  obtain ⟨gen,cost⟩ := encode_circuit D _ hit
  rw [card_univ] at size
  have bound : 3 * Uᶜ.card ≤ 2 * Fintype.card V := by rw [card_compl]; omega
  refine ⟨Uᶜ,hit,bound,(represents_iff _ _ w).mpr gen,?_⟩
  intro A r
  obtain ⟨_,le⟩ := decode_circuit D A ((represents_iff _ _ w).mp r).2
  omega

/-- `cor:gap` In a specified cubic presentation the greedy independent
set gives a generator within 19/18 of every feasible generator. -/
theorem cubic_approx [Nonempty V] (G : Cubic V) :
    ∃ B : Finset V, G.Cover B ∧ 4 * B.card ≤ 3 * Fintype.card V ∧
      Represents G.order (G.encode B) ∧
      ∀ A, Represents G.order A → 18 * (G.encode B).card ≤ 19 * A.card := by
  let adj := fun v => ({G.a v,G.b v,G.c v} : Finset V)
  have mem (v w) : w ∈ adj v ↔ G.Adj v w := by simp [adj,Adj]
  obtain ⟨U,_,size,safe⟩ := peel univ adj 3
    (by intro v; simp [adj,Ne.symm (G.na v),Ne.symm (G.nb v),Ne.symm (G.nc v)])
    (fun _ => card_le_three)
  have cover : G.Cover Uᶜ := by
    intro v w vw
    by_contra! h
    simp only [mem_compl,not_not] at h
    obtain ⟨x,hx,y⟩ := safe {v,w} ⟨v,by simp⟩ (by
      intro z hz
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
      rcases hz with rfl|rfl <;> simp [h.1,h.2])
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl
    · exact y w (by simp) ((mem _ _).mpr vw)
    exact y v (by simp) ((mem _ _).mpr (G.symm _ _ vw))
  have w : NetworkOrder G.order := rooted_of_shallow (circuit_shallow G.circuit)
  obtain ⟨gen,cost⟩ := cover_upper G _ cover
  rw [card_univ] at size
  have bound : 4 * Uᶜ.card ≤ 3 * Fintype.card V := by rw [card_compl]; omega
  refine ⟨Uᶜ,cover,bound,(represents_iff _ _ w).mpr gen,?_⟩
  intro A r
  obtain ⟨c,le⟩ := cover_lower G A ((represents_iff _ _ w).mp r).2
  have lower := half_cover G _ c
  omega

end FullTreeClosureDraft.Proof
