module

public import CoopMinimumFaces.Reuse

set_option autoImplicit false

@[expose] public section

namespace CoopMinimumFaces

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

open Equiv Equiv.Perm CombinatorialMap

variable {D : Type}  {M N : CombinatorialMap D} {x y z a : D} {p q : List D}
  {w : D → ℚ} {n : ℕ} {t : Fin n → D} {d : MetricTable}

variable {E Z V W : Finset (Set D)} {G : Finset (Finset (Set D))}

variable [Finite D] {S : Finset (Fin n × Fin n)}

structure Routes (M : CombinatorialMap D) (w : D → ℚ) (t : Fin n → D)
    (d : MetricTable) (S : Finset (Fin n × Fin n)) (E : Finset (Set D))
    (G : Finset (Finset (Set D))) : Prop where
  convexity : ∀ V ∈ G, convex M w E V
  active : covered G ⊆ tab M.vertices
  anchor : ∀ V ∈ G, ∃ i, vertex M (t i) ∈ V
  paths : ∀ i j, (i,j) ∈ S → ∃ p, walk M (t i) p (t j) ∧ total w p = d i.val j.val ∧
    links M p ⊆ E ∧ vertex M (t i) ∈ covered G ∧ vertex M (t j) ∈ covered G
  count : G.card ≤ S.card
  budget : E.card + S.card ≤ (covered G).card + S.card.choose 2

theorem Basis.routes (B : Basis M w t d) (S : Finset (Fin n × Fin n)) :
    ∃ E G, Routes M w t d S E G := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨∅, ∅, ?_⟩
    constructor <;> simp [covered]
  | @insert a S ha ih =>
    obtain ⟨E, G, R⟩ := ih
    obtain ⟨i, j⟩ := a
    obtain ⟨p, h, e⟩ := (B.dist i j).choose E
    let V := sites M (t j) p
    let W := links M p
    have eq : covered (insert V G) = V ∪ covered G := by rw [covered, biUnion_insert]; rfl
    refine ⟨W ∪ E, insert V G, ?_⟩
    constructor
    · intro A hA u v hu hv
      rcases mem_insert.mp hA with rfl | hs
      · obtain ⟨q, hq, hc⟩ := h.1.convex B.toLengths hu hv
        exact ⟨q, hq.trans subset_union_left, hc⟩
      · obtain ⟨q, hq, hc⟩ := R.convexity A hs hu hv
        exact ⟨q, hq.trans subset_union_right, hc⟩
    · rw [eq]
      exact union_subset (h.1.1.sites_active (B.live j)) R.active
    · intro A hA
      rcases mem_insert.mp hA with rfl | hs
      · exact ⟨_, h.1.1.site_start⟩
      · exact R.anchor A hs
    · intro u v huv
      rw [eq]
      rcases mem_insert.mp huv with he | hs
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        exact ⟨p, h.1.1, e, subset_union_left, mem_union_left _ h.1.1.site_start,
          mem_union_left _ (site_end _ _ _)⟩
      · obtain ⟨q, hq, hcost, hsub, hu, hv⟩ := R.paths _ _ hs
        exact ⟨q, hq, hcost, hsub.trans subset_union_right, mem_union_right _ hu,
          mem_union_right _ hv⟩
    · rw [card_insert_of_notMem ha]
      exact (card_insert_le _ _).trans (Nat.succ_le_succ R.count)
    · have a : (W ∪ E).card ≤ E.card + fresh M E p := count_fresh _ _ _
      have b : fresh M E p + 1 ≤ (V \ covered G).card + (touched G V).card :=
        h.cost B.toLengths R.convexity
      have c : (touched G V).card ≤ S.card := (card_le_card (filter_subset _ _)).trans R.count
      have d := R.budget
      have f := card_sdiff_add_card_inter V (covered G)
      have g := card_union_add_card_inter V (covered G)
      rw [card_insert_of_notMem ha, eq, Nat.choose_succ_succ, Nat.choose_one_right]
      rw [show Nat.succ 1 = 2 from rfl]
      omega

def pairs (n : ℕ) := (univ ×ˢ univ : Finset (Fin n × Fin n)).filter fun a => a.1 < a.2

@[simp] theorem mem_pairs {i j : Fin n} : (i,j) ∈ pairs n ↔ i < j := by simp [pairs]

@[simp] theorem card_pairs : (pairs n).card = n.choose 2 := by
  rw [pairs, card_product_filter_lt, card_univ, Fintype.card_fin]

theorem Routes.covered_pair (R : Routes M w t d (pairs n) E G)
    (B : Basis M w t d) (i j : Fin n) :
    ∃ p, walk M (t i) p (t j) ∧ total w p = d i.val j.val ∧ links M p ⊆ E := by
  rcases lt_trichotomy i j with h | rfl | h
  · obtain ⟨p, hp, ep, hs, _⟩ := R.paths i j (mem_pairs.mpr h)
    exact ⟨_, hp, ep, hs⟩
  · exact ⟨[], walk.refl _ _, (best.self B.toLengths _).unique (B.dist i i), by simp⟩
  · obtain ⟨p, hp, ep, hs, _⟩ := R.paths j i (mem_pairs.mpr h)
    exact ⟨_, hp.backwards, (hp.reverse_cost B.toLengths).trans
      (ep.trans (((B.dist j i).symm B.toLengths).unique (B.dist i j))), by rw [links_back]; exact hs⟩

def reached (M : CombinatorialMap D) (x : D) (E V : Finset (Set D)) :=
  ∀ y, vertex M y ∈ V → ∃ p, walk M x p y ∧ links M p ⊆ E

theorem Routes.reach (R : Routes M w t d (pairs n) E G)
    (B : Basis M w t d) (i : Fin n) : reached M (t i) E (covered G) := by
  intro y hy
  obtain ⟨V, hv, hV⟩ := mem_biUnion.mp hy
  obtain ⟨j, hj⟩ := R.anchor V hv
  obtain ⟨p, hp, _, hs⟩ := R.covered_pair B i j
  obtain ⟨q, hq, hc⟩ := R.convexity V hv hj hV
  exact ⟨_, hp.append hc.1, by rw [links_append]; exact union_subset hs hq⟩

theorem Routes.root (R : Routes M w t d (pairs n) E G) (hn : 2 ≤ n) :
    vertex M (t ⟨0,by omega⟩) ∈ covered G := by
  obtain ⟨_, _, _, _, h, _⟩ := R.paths ⟨0,by omega⟩ ⟨1,by omega⟩
    (mem_pairs.mpr (by simp))
  exact h

theorem frontier (h : joined M) (hx : x ∈ M.darts) (hr : vertex M x ∈ V)
    (hs : V ⊂ tab M.vertices) :
    ∃ a ∈ M.darts, vertex M a ∈ V ∧ vertex M (M.rev a) ∉ V := by
  by_contra! closed
  have rot : ∀ a ∈ M.darts, vertex M a ∈ V → vertex M (M.rot a) ∈ V :=
    fun _ _ ha => by rw [vertex_rot]; exact ha
  apply hs.2
  intro u hu
  obtain ⟨a, ha, rfl⟩ := mem_tab.mp hu
  exact h.spread (p := fun y => vertex M y ∈ V) rot closed hx hr ha

theorem reached.complete {E V : Finset (Set D)} (r : reached M x E V) (h : joined M) (hx : x ∈ M.darts)
    (hr : vertex M x ∈ V) (hs : V ⊆ tab M.vertices) :
    ∃ F, E ⊆ F ∧ reached M x F (tab M.vertices) ∧
      F.card + V.card ≤ E.card + M.vertices.ncard := by
  by_cases u : tab M.vertices ⊆ V
  · have eq := Subset.antisymm hs u
    subst V
    exact ⟨E, Subset.rfl, r, by rw [card_tab]⟩
  obtain ⟨a, ha, hA, hb⟩ := frontier h hx hr ⟨hs, u⟩
  let b := vertex M (M.rev a)
  have s : insert b V ⊆ tab M.vertices :=
    insert_subset (mem_tab.mpr (class_mem (rev_active ha))) hs
  have r' : reached M x (insert (edge M a) E) (insert b V) := by
    intro y hy
    rcases mem_insert.mp hy with e | hy
    · obtain ⟨p, hp, hs⟩ := r a hA
      refine ⟨_, (hp.append (walk.single ha)).stop (vertex_eq.mp e).symm, ?_⟩
      rw [links_append, links_cons, links_nil]
      exact union_subset (hs.trans (subset_insert _ _)) (by simp)
    · obtain ⟨q, hq, hsub⟩ := r y hy
      exact ⟨_, hq, hsub.trans (subset_insert _ _)⟩
  have smaller : M.vertices.ncard - (insert b V).card < M.vertices.ncard - V.card := by
    have b' : b ∉ V := hb
    have z := card_le_card s
    rw [card_tab, card_insert_of_notMem b'] at z
    rw [card_insert_of_notMem b']
    omega
  obtain ⟨F, hF, rF, k⟩ := reached.complete r' h hx (mem_insert_of_mem hr) s
  rw [card_insert_of_notMem (show b ∉ V from hb)] at k
  have hi := card_insert_le (edge M a) E
  exact ⟨_, (subset_insert _ _).trans hF, rF, by omega⟩
termination_by M.vertices.ncard - V.card

omit [Finite D] in
theorem avoiding (h : links M p ⊆ E) (hx : edge M x ∉ E) : avoids M x p := by
  intro a ha
  exact keep_iff.mpr fun e => hx (e ▸ h (link_of_mem ha))

theorem Minimal.edges (B : Minimal M w t d) (hn : 2 ≤ n) :
    M.edges.ncard + n.choose 2 ≤ M.vertices.ncard + (n.choose 2).choose 2 := by
  obtain ⟨E, G, R⟩ := B.toBasis.routes (pairs n)
  let i : Fin n := ⟨0, by omega⟩
  obtain ⟨F, hF, reach, b⟩ := (R.reach B.toBasis i).complete B.connect (B.live i)
    (R.root hn) R.active
  have sub : tab M.edges ⊆ F := by
    intro e he
    obtain ⟨x, hx, rfl⟩ := mem_tab.mp he
    by_contra h
    obtain ⟨p, hp, he⟩ := reach x (mem_tab.mpr (class_mem hx))
    obtain ⟨q, hq, hf⟩ := reach _ (mem_tab.mpr (class_mem (rev_active hx)))
    have ha := (avoiding he h).back.append (avoiding hf h)
    exact B.needed (by omega) hx (fun hb => hb (ha.link (hp.backwards.append hq)))
      (fun j k => by
        obtain ⟨r, hr, er, hs⟩ := R.covered_pair B.toBasis j k
        exact ⟨r, hr, avoiding (hs.trans hF) h, er.le⟩)
  have ha := card_le_card sub
  rw [card_tab] at ha
  have := R.budget
  rw [card_pairs] at this
  omega

theorem pairs_growth {n : ℕ} (hn : 3 ≤ n) : n ≤ n.choose 2 := by
  rw [Nat.choose_two_right]
  have := Nat.mul_le_mul_left n (show 2 ≤ n - 1 by omega)
  omega

theorem thin_realization (g : PlaneMap) (d : MetricTable) (h : isCOOP g) (dist : realizes g d) :
    ∃ small, normalized small ∧ realizes small d ∧
      small.terminals.length = g.terminals.length ∧ rank small ≤ rank g ∧
      rank small + g.terminals.length.choose 2 ≤ (g.terminals.length.choose 2).choose 2 + 1 ∧
      small.vertices.card + 2 * g.terminals.length.choose 2 ≤
        2 * g.terminals.length + 2 * (g.terminals.length.choose 2).choose 2 := by
  have hn := h.2.1
  obtain ⟨M, _, ⟨C⟩⟩ := decode h.1 (by omega) 0
  obtain ⟨t, rec, L⟩ := C.unwrap h.1 rfl (by omega)
  have B : Basis M C.weight t d := ⟨L, C.read_tips h rec L, (C.model_iff rec L).mp dist⟩
  obtain ⟨N, v, R, hr⟩ := B.minimize
  obtain ⟨s, hs, hd, ht, hk, hv⟩ := R.compile hn
  have he := R.edges (by omega)
  have hb := (degree_bounds hs).1
  unfold hiddenCount at hb
  have hp := pairs_growth hn
  have hq := pairs_growth (hn.trans hp)
  rw [C.rank_eq]
  refine ⟨s, hs, hd, ht, hk.le.trans hr, ?_⟩
  unfold genusRank at hk
  omega

end
end CoopMinimumFaces
