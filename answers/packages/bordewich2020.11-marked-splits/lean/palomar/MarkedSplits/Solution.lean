module
public import Mathlib

@[expose] public noncomputable section
namespace MarkedSplits

abbrev V := Sum ℕ ℕ
abbrev Arc := V × V
structure Graph where
  vertices : Finset V
  arcs : Finset Arc
  root : V

def pre (A : Finset Arc) (v : V) := (A.filter fun e => e.2 = v).image Prod.fst
def post (A : Finset Arc) (v : V) := (A.filter fun e => e.1 = v).image Prod.snd


def rank (G : Graph) : ℕ := (G.arcs.card+1)-G.vertices.card

def reaches (A : Finset Arc) (u v : V) : Prop :=
  Relation.ReflTransGen (fun a b => (a,b) ∈ A) u v


structure Coloured where
  G : Graph
  paths : Fin 4 → Finset Arc


def hidden (H : Coloured) : Finset V := by
  classical
  exact H.G.vertices.filter fun v =>
    (post H.G.arcs v).card = 2 ∧ ∀ i, (post (H.paths i) v).card < 2

def fullyVisited (H : Coloured) : Prop := ∀ v ∈ hidden H, ∀ i, (post (H.paths i) v).Nonempty

def WidthLE (H : Coloured) (w : ℕ) : Prop := ∀ i (S : Finset V), S ⊆ hidden H →
  (∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ reaches (H.paths i) u v) → S.card ≤ w



/-- The old arc is subdivided once and a new pendant taxon is attached. -/
def insertMarker (G : Graph) (p c u z : V) : Graph :=
  ⟨insert u (insert z G.vertices),
    insert (p,u) (insert (u,c) (insert (u,z) (G.arcs.erase (p,c)))), G.root⟩

theorem marker_size (G : Graph) (p c u z : V) (arc : (p,c) ∈ G.arcs)
    (endpoints : ∀ e ∈ G.arcs, e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices)
    (hu : u ∉ G.vertices) (hz : z ∉ G.vertices) (huz : u ≠ z) :
    (insertMarker G p c u z).vertices.card = G.vertices.card + 2 ∧
    (insertMarker G p c u z).arcs.card = G.arcs.card + 2 := by
  have hp := (endpoints _ arc).1
  have hc := (endpoints _ arc).2
  have hpu : p ≠ u := fun h => hu (h ▸ hp)
  have hcz : c ≠ z := fun h => hz (h ▸ hc)
  have h1 : (p,u) ∉ G.arcs := fun h => hu (endpoints _ h).2
  have h2 : (u,c) ∉ G.arcs := fun h => hu (endpoints _ h).1
  have h3 : (u,z) ∉ G.arcs := fun h => hu (endpoints _ h).1
  constructor
  · unfold insertMarker
    rw [Finset.card_insert_of_notMem (by simp [hu, huz]), Finset.card_insert_of_notMem hz]
  · unfold insertMarker
    rw [Finset.card_insert_of_notMem (by simp [hpu, h1]),
        Finset.card_insert_of_notMem (by simp [hcz, h2]),
        Finset.card_insert_of_notMem (by simp [h3])]
    have h := Finset.card_erase_add_one arc
    omega

theorem marker_rank (G : Graph) (p c u z : V) (arc : (p,c) ∈ G.arcs)
    (endpoints : ∀ e ∈ G.arcs, e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices)
    (hu : u ∉ G.vertices) (hz : z ∉ G.vertices) (huz : u ≠ z) :
    rank (insertMarker G p c u z) = rank G := by
  obtain ⟨hv, ha⟩ := marker_size G p c u z arc endpoints hu hz huz
  unfold rank
  rw [hv, ha]
  omega

/-- Inserting a pendant marker preserves acyclicity of the compact witness. -/
theorem marker_acyclic (G : Graph) (p c u z : V) (arc : (p,c) ∈ G.arcs)
    (endpoints : ∀ e ∈ G.arcs, e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices)
    (hu : u ∉ G.vertices) (hz : z ∉ G.vertices) (huz : u ≠ z)
    (h : V → ℕ) (htop : ∀ e ∈ G.arcs, h e.1 < h e.2) :
    ∃ h' : V → ℕ, ∀ e ∈ (insertMarker G p c u z).arcs, h' e.1 < h' e.2 := by
  let h' : V → ℕ := fun v =>
    if v = u then 2*h p + 1 else if v = z then 2*h p + 2 else 2*h v
  have old (v : V) (hv : v ∈ G.vertices) : h' v = 2*h v := by
    have hne1 : v ≠ u := fun he => hu (he ▸ hv)
    have hne2 : v ≠ z := fun he => hz (he ▸ hv)
    simp [h', hne1, hne2]
  refine ⟨h', ?_⟩
  intro e he
  change e ∈ insert (p,u) (insert (u,c) (insert (u,z) (G.arcs.erase (p,c)))) at he
  have hp := (endpoints _ arc).1
  have hc := (endpoints _ arc).2
  have hpu : h' u = 2*h p+1 := by simp [h']
  have hpz : h' z = 2*h p+2 := by simp [h', Ne.symm huz]
  simp only [Finset.mem_insert, Finset.mem_erase] at he
  rcases he with rfl | rfl | rfl | ⟨_, hm⟩
  · change h' p < h' u
    rw [old p hp, hpu]
    omega
  · change h' u < h' c
    rw [hpu, old c hc]
    have hold : h p < h c := htop (p,c) arc
    omega
  · change h' u < h' z
    rw [hpu, hpz]
    omega
  · rw [old _ (endpoints _ hm).1, old _ (endpoints _ hm).2]
    exact Nat.mul_lt_mul_of_pos_left (htop _ hm) (by decide)

/-- Subdivide a selected arc in a colour image. A colour that does not use the
old arc retains all its arcs. -/
def splitArc (A : Finset Arc) (p c u : V) : Finset Arc :=
  if (p,c) ∈ A then insert (p,u) (insert (u,c) (A.erase (p,c))) else A

theorem split_arc_preserves_path (A : Finset Arc) (p c u a b : V)
    (h : reaches A a b) : reaches (splitArc A p c u) a b := by
  unfold reaches at h ⊢
  induction h with
  | refl => exact .refl
  | @tail x y h e ih =>
    by_cases he : (x,y) = (p,c)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      have hp : (x,u) ∈ splitArc A x y u := by simp [splitArc, e]
      have hc : (u,y) ∈ splitArc A x y u := by simp [splitArc, e]
      exact (ih.tail hp).tail hc
    · have hxy : (x,y) ∈ splitArc A p c u := by
        unfold splitArc
        split_ifs
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨he,e⟩))
        · exact e
      exact ih.tail hxy

def extendImage (A : Finset Arc) (p c u z : V) : Finset Arc :=
  insert (p,u) (insert (u,z) (splitArc A p c u))

theorem old_path_in_marked_image (A : Finset Arc) (p c u z a b : V)
    (h : reaches A a b) : reaches (extendImage A p c u z) a b := by
  have hs := split_arc_preserves_path A p c u a b h
  clear h
  unfold reaches at hs ⊢
  induction hs with
  | refl => exact .refl
  | tail _ e ih => exact ih.tail (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem e))

theorem new_marker_reachable (A : Finset Arc) (p c u z a : V)
    (h : reaches A a p) : reaches (extendImage A p c u z) a z := by
  have h1 : (p,u) ∈ extendImage A p c u z := by simp [extendImage]
  have h2 : (u,z) ∈ extendImage A p c u z := by simp [extendImage]
  have hs := old_path_in_marked_image A p c u z a p h
  unfold reaches at hs ⊢
  exact (hs.tail h1).tail h2

private theorem arc_post (A : Finset Arc) (a b : V) (h : (a,b) ∈ A) : b ∈ post A a := by
  unfold post
  exact Finset.mem_image.mpr ⟨(a,b), Finset.mem_filter.mpr ⟨h,rfl⟩, rfl⟩

theorem colour_branches_at_marker (A : Finset Arc) (p c u z : V) (h : (p,c) ∈ A)
    (hcz : c ≠ z) : 2 ≤ (post (extendImage A p c u z) u).card := by
  have hc : c ∈ post (extendImage A p c u z) u :=
    arc_post _ _ _ (by simp [extendImage, splitArc, h])
  have hz : z ∈ post (extendImage A p c u z) u :=
    arc_post _ _ _ (by simp [extendImage])
  have hin : ({c,z} : Finset V) ⊆ post (extendImage A p c u z) u := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact hc
    · rwa [Finset.mem_singleton.mp hv]
  simpa [hcz] using Finset.card_le_card hin

theorem colour_branches_at_original_split (A : Finset Arc) (p c d u z : V)
    (old : (p,d) ∈ A) (hcd : d ≠ c) (hdu : d ≠ u) :
    2 ≤ (post (extendImage A p c u z) p).card := by
  have hd : (p,d) ∈ splitArc A p c u := by
    unfold splitArc
    split_ifs
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_erase.mpr ⟨fun he => hcd (Prod.mk.inj he).2,old⟩))
    · exact old
  have hd' : d ∈ post (extendImage A p c u z) p :=
    arc_post _ _ _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hd))
  have hu : u ∈ post (extendImage A p c u z) p :=
    arc_post _ _ _ (by simp [extendImage])
  have hin : ({d,u} : Finset V) ⊆ post (extendImage A p c u z) p := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact hd'
    · rwa [Finset.mem_singleton.mp hv]
  simpa [hdu] using Finset.card_le_card hin


open scoped BigOperators

private theorem predecessor_count (A : Finset Arc) (v : V) :
    (pre A v).card = (A.filter fun e => e.2 = v).card := by
  unfold pre
  apply Finset.card_image_of_injOn
  intro a ha b hb hf
  exact Prod.ext hf ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)

/-- The graph rank is the sum of indegree excesses at its nonroot vertices. -/
theorem rank_indegree_excess (G : Graph) (hr : G.root ∈ G.vertices)
    (htarget : ∀ e ∈ G.arcs, e.2 ∈ G.vertices)
    (hzero : (pre G.arcs G.root).card = 0)
    (hp : ∀ v ∈ G.vertices, v ≠ G.root → 1 ≤ (pre G.arcs v).card) :
    rank G = ∑ v ∈ G.vertices.erase G.root, ((pre G.arcs v).card - 1) := by
  have h := Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (s := G.arcs) (t := G.vertices) htarget
  simp_rw [← predecessor_count] at h
  rw [← Finset.sum_erase_add _ _ hr, hzero, add_zero] at h
  have hsplit : (∑ v ∈ G.vertices.erase G.root, (pre G.arcs v).card) =
      ∑ v ∈ G.vertices.erase G.root, (((pre G.arcs v).card - 1) + 1) := by
    apply Finset.sum_congr rfl
    intro v hv
    obtain ⟨hneq, hv⟩ := Finset.mem_erase.mp hv
    exact (Nat.sub_add_cancel (hp v hv hneq)).symm
  have h' : G.arcs.card = (∑ v ∈ G.vertices.erase G.root, ((pre G.arcs v).card - 1)) +
      (G.vertices.erase G.root).card := by
    calc
      _ = ∑ v ∈ G.vertices.erase G.root, (((pre G.arcs v).card - 1) + 1) := h.trans hsplit
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
        rfl
  have hc := Finset.card_erase_add_one hr
  unfold rank
  omega

/-- Each multi-parent vertex pays for at least one unit of rank. -/
theorem reticulations_bounded_by_rank (G : Graph) (hr : G.root ∈ G.vertices)
    (htarget : ∀ e ∈ G.arcs, e.2 ∈ G.vertices)
    (hzero : (pre G.arcs G.root).card = 0)
    (hp : ∀ v ∈ G.vertices, v ≠ G.root → 1 ≤ (pre G.arcs v).card) :
    (G.vertices.filter fun v => 2 ≤ (pre G.arcs v).card).card ≤ rank G := by
  classical
  let R := G.vertices.filter fun v => 2 ≤ (pre G.arcs v).card
  have hsub : R ⊆ G.vertices.erase G.root := by
    intro v hv
    obtain ⟨hmem, hpre⟩ := Finset.mem_filter.mp hv
    refine Finset.mem_erase.mpr ⟨?_, hmem⟩
    intro he
    subst v
    omega
  have ht : R.card ≤ ∑ v ∈ R, ((pre G.arcs v).card - 1) := by
    calc
      R.card = ∑ _ ∈ R, (1 : ℕ) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun v hv => by
        have := (Finset.mem_filter.mp hv).2
        omega)
  exact ht.trans ((Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)).trans_eq
    (rank_indegree_excess G hr htarget hzero hp).symm)

/-- A nontrivial contracted tree retains O(blocks + markers) edges.
All vertices outside the distinguished set have degree three. -/
theorem contracted_tree_edge_bound (distinguished other edges distinguishedDegree : ℕ)
    (tree : edges + 1 = distinguished + other)
    (degreeSum : 2*edges = distinguishedDegree + 3*other)
    (positiveDegree : distinguished ≤ distinguishedDegree) :
    edges + 3 ≤ 2*distinguished := by
  omega

/-- Enumerating the cuts of the uncontracted edges has the claimed
single-exponential cost as a finite set cardinality. -/
theorem forest_cut_budget (edges : Finset Arc) (distinguished : ℕ)
    (cap : edges.card ≤ 2*distinguished) :
    edges.powerset.card ≤ 2 ^ (2*distinguished) := by
  rw [Finset.card_powerset]
  exact Nat.pow_le_pow_right (by decide) cap


/-- Predecessors are queried by their strict order in the remaining points. -/
def frontier (predecessor : V → V → Bool) (points : Finset V) : Finset V :=
  points.filter (fun v => ∀ u ∈ points, predecessor u v = false)

def extensions (predecessor : V → V → Bool) (w : ℕ) :
    ℕ → Finset V → Finset (List V)
  | 0, pts => if pts = ∅ then {[]} else ∅
  | fuel+1, pts =>
    if pts = ∅ then {[]}
    else
      let ready := frontier predecessor pts
      if ready.card ≤ w then
        ready.biUnion fun v =>
          (extensions predecessor w fuel (pts.erase v)).image (List.cons v)
      else ∅

/-- Each recursion has at most w children, and the empty order occurs once. -/
theorem width_enumeration_bound (predecessor : V → V → Bool) (w fuel : ℕ)
    (pts : Finset V) : (extensions predecessor w fuel pts).card ≤ (max 1 w)^fuel := by
  induction fuel generalizing pts with
  | zero => by_cases hx : pts = ∅ <;> simp [extensions, hx]
  | succ fuel ih =>
    by_cases hx : pts = ∅
    · simp only [extensions, hx, ite_true, Finset.card_singleton]
      exact Nat.one_le_pow _ _ (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
    · by_cases hwidth : (frontier predecessor pts).card ≤ w
      · simp only [extensions, hx, hwidth, ite_false, ite_true]
        refine (Finset.card_biUnion_le_card_mul _ _ ((max 1 w)^fuel) ?_).trans ?_
        · intro v _
          exact Finset.card_image_le.trans (ih (pts.erase v))
        · rw [pow_succ, mul_comm ((max 1 w)^fuel)]
          exact Nat.mul_le_mul_right _ (hwidth.trans (le_max_right _ _))
      · simp [extensions, hx, hwidth]

/-- A complete order that chooses an available point at every step appears
in the finite family whenever the successive frontiers meet the width bound. -/
inductive AvailableOrder (predecessor : V → V → Bool) (w : ℕ) : Finset V → List V → Prop where
  | empty : AvailableOrder predecessor w ∅ []
  | next {pts : Finset V} {v : V} {tail : List V} :
      v ∈ frontier predecessor pts → (frontier predecessor pts).card ≤ w →
      AvailableOrder predecessor w (pts.erase v) tail →
      AvailableOrder predecessor w pts (v :: tail)

theorem available_order_enumerated (predecessor : V → V → Bool) (w fuel : ℕ)
    (pts : Finset V) (order : List V) (h : AvailableOrder predecessor w pts order)
    (hlen : order.length ≤ fuel) : order ∈ extensions predecessor w fuel pts := by
  induction h generalizing fuel with
  | empty => cases fuel <;> simp [extensions]
  | @next pts v tail hfront hwidth htail ih =>
    cases fuel with
    | zero => simp at hlen
    | succ fuel =>
      have hn : pts ≠ ∅ := Finset.ne_empty_of_mem (Finset.mem_filter.mp hfront).1
      rw [extensions, if_neg hn, if_pos hwidth]
      exact Finset.mem_biUnion.mpr ⟨v,hfront,Finset.mem_image.mpr
        ⟨tail,ih fuel (by simpa using hlen),rfl⟩⟩

/-- The minimal remaining points form an antichain in each colour order. -/
theorem width_bounds_frontier (H : Coloured) (w : ℕ) (i : Fin 4) (pts : Finset V)
    (hs : pts ⊆ hidden H) (hw : WidthLE H w) :
    (frontier (fun u v => @decide (u ≠ v ∧ reaches (H.paths i) u v) (Classical.propDecidable _)) pts).card ≤ w := by
  classical
  let p := fun u v => @decide (u ≠ v ∧ reaches (H.paths i) u v) (Classical.propDecidable _)
  change (frontier p pts).card ≤ w
  apply hw i (frontier p pts) ((Finset.filter_subset _ _).trans hs)
  intro u hu v hv huv huv'
  have h := (Finset.mem_filter.mp hv).2 u ((Finset.mem_filter.mp hu).1)
  simp [p, huv, huv'] at h

/-- A single-colour witness that uses both child arcs meets the definition
of a visible split. A shared hull edge gives such a witness. -/
theorem shared_arc_excludes_hidden (H : Coloured) (v a b : V) (i : Fin 4)
    (ha : ∀ j, (v,a) ∈ H.paths j) (hb : (v,b) ∈ H.paths i) (hab : a ≠ b) :
    v ∉ hidden H := by
  intro h
  have hs : (post (H.paths i) v).card < 2 := ((Finset.mem_filter.mp h).2.2) i
  have hmem (c : V) (hc : (v,c) ∈ H.paths i) : c ∈ post (H.paths i) v := by
    unfold post
    exact Finset.mem_image.mpr ⟨(v,c), Finset.mem_filter.mpr ⟨hc,rfl⟩,rfl⟩
  have hsub : ({a,b} : Finset V) ⊆ post (H.paths i) v := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact hmem _ (ha i)
    · rw [Finset.mem_singleton.mp ht]
      exact hmem _ hb
  have hc : 2 ≤ (post (H.paths i) v).card := by simpa [hab] using Finset.card_le_card hsub
  omega

end MarkedSplits
