import TwoCard.Decoration

namespace TwoCard

def withoutTwo (S : Finset ℕ) (x y : ℕ) : Finset ℕ := (S.erase x).erase y

theorem withoutTwo_subset (S : Finset ℕ) (x y : ℕ) : withoutTwo S x y ⊆ S :=
  (Finset.erase_subset y (S.erase x)).trans (Finset.erase_subset x S)

theorem insert_y_withoutTwo {S : Finset ℕ} {x y : ℕ}
    (hy : y∈S) (hxy : x≠y) : insert y (withoutTwo S x y)=S.erase x := by
  apply Finset.insert_erase
  exact Finset.mem_erase.mpr ⟨hxy.symm,hy⟩

theorem insert_x_withoutTwo {S : Finset ℕ} {x y : ℕ}
    (hx : x∈S) (hxy : x≠y) : insert x (withoutTwo S x y)=S.erase y := by
  unfold withoutTwo
  rw [Finset.erase_right_comm]
  apply Finset.insert_erase
  exact Finset.mem_erase.mpr ⟨hxy,hx⟩

theorem restore_withoutTwo {S : Finset ℕ} {x y : ℕ}
    (hx : x∈S) (hy : y∈S) (hxy : x≠y) : insert x (insert y (withoutTwo S x y))=S := by
  rw [insert_y_withoutTwo hy hxy, Finset.insert_erase hx]

theorem decoration_two_insertions {C : Graph} {S : Finset ℕ} {a b p : ℕ → ℕ}
    (g : DecorationGeometry C S a b p) (x y : ℕ) (hx : x∈S) (hy : y∈S) (hxy : x≠y) :
    TwoInsertions (decorate C (withoutTwo S x y) a b p)
      (a x) (b x) (a y) (b y) (p x) (p y) x y := by
  have hpxpy : p x≠p y := fun h => hxy (g.parents_injective x hx y hy h)
  refine ⟨remaining_insertion g _ (withoutTwo_subset S x y) x hx ?_,
    remaining_insertion g _ (withoutTwo_subset S x y) y hy ?_, ?_,
    g.edges_distinct x hx y hy hxy⟩
  · simp [withoutTwo]
  · simp [withoutTwo]
  · simp [List.nodup_cons, hpxpy, g.parents_labels x hx x hx,
      g.parents_labels x hx y hy, g.parents_labels y hy x hx,
      g.parents_labels y hy y hy, hxy]

theorem decoration_card_x {C : Graph} {S : Finset ℕ} {a b p : ℕ → ℕ}
    {x y : ℕ} (hy : y∈S) (hxy : x≠y) :
    decorate C (S.erase x) a b p =
      insertEdge (decorate C (withoutTwo S x y) a b p) (a y) (b y) (p y) y := by
  exact decorate_reinsert C (S.erase x) a b p y (Finset.mem_erase.mpr ⟨hxy.symm,hy⟩)

theorem decoration_card_y {C : Graph} {S : Finset ℕ} {a b p : ℕ → ℕ}
    {x y : ℕ} (hx : x∈S) (hxy : x≠y) :
    decorate C (S.erase y) a b p =
      insertEdge (decorate C (withoutTwo S x y) a b p) (a x) (b x) (p x) x := by
  have h := decorate_reinsert C (S.erase y) a b p x (Finset.mem_erase.mpr ⟨hxy,hx⟩)
  simpa only [withoutTwo, Finset.erase_right_comm] using h

theorem decoration_pair_form {C : Graph} {S : Finset ℕ} {a b p : ℕ → ℕ}
    {x y : ℕ} (hx : x∈S) (hy : y∈S) (hxy : x≠y) :
    decorate C S a b p =
      insertEdge (insertEdge (decorate C (withoutTwo S x y) a b p)
        (a y) (b y) (p y) y) (a x) (b x) (p x) x := by
  rw [decorate_reinsert C S a b p x hx, decoration_card_x hy hxy]

/-- Every pair of distinct decorated leaves reconstructs the whole literal
simple graph, including against nonbinary simple competitors. Both competitor
cards are given by the primitive raw-card operation, not by an attachment chart. -/
theorem asymmetric_generator_two_cards {C G A B : Graph} {S : Finset ℕ}
    {a b p : ℕ → ℕ} {x y : ℕ}
    (hc : Simple C) (hr : Rigid ∅ C) (g : DecorationGeometry C S a b p)
    (hx : x∈S) (hy : y∈S) (hxy : x≠y)
    (hG : Simple G) (hA : Simple A) (hB : Simple B)
    (dx : LeafCard G x A) (dy : LeafCard G y B)
    (fx : Iso (S.erase x) A (decorate C (S.erase x) a b p))
    (fy : Iso (S.erase y) B (decorate C (S.erase y) a b p)) :
    Equivalent S G (decorate C S a b p) := by
  let T := withoutTwo S x y
  let D := decorate C T a b p
  have hT : T⊆S := withoutTwo_subset S x y
  have hD : Simple D := decoration_simple hc g T hT
  have hR : Rigid T D := decoration_rigid hc hr g T hT
  have hTD : T⊆D.vertices := labels_mem_decorate C T a b p
  have gi := decoration_two_insertions g x y hx hy hxy
  have fx' : Iso (insert y T) A (insertEdge D (a y) (b y) (p y) y) := by
    simpa only [T, D, insert_y_withoutTwo hy hxy, ← decoration_card_x hy hxy] using fx
  have fy' : Iso (insert x T) B (insertEdge D (a x) (b x) (p x) x) := by
    simpa only [T, D, insert_x_withoutTwo hx hxy, ← decoration_card_y hx hxy] using fy
  have h := rigid_two_card_size_free hD hR hTD gi hG hA hB dx dy fx' fy'
  simpa only [T, D, restore_withoutTwo hx hy hxy, ← decoration_pair_form hx hy hxy] using h

/-- An available original edge, specified only by its literal endpoints and
its being different from the selected edges. -/
structure SpareEdge (C : Graph) (S : Finset ℕ) (a b : ℕ → ℕ) (u v : ℕ) : Prop where
  left_mem : u∈C.vertices
  right_mem : v∈C.vertices
  edge_present : C.arc u v=1
  ends_ne : u≠v
  unmarked : ∀ x∈S, ({u,v} : Finset ℕ) ≠ {a x,b x}

theorem spare_insertion {C : Graph} {S : Finset ℕ} {a b p : ℕ → ℕ}
    {x u v : ℕ} (g : DecorationGeometry C S a b p) (hx : x∈S)
    (he : SpareEdge C S a b u v) :
    EdgeInsertion (decorate C (S.erase x) a b p) u v (p x) x := by
  have hf := fresh_in_subdecoration g (S.erase x) (Finset.erase_subset x S)
    x hx (Finset.notMem_erase x S)
  refine ⟨core_mem_decorate he.left_mem, core_mem_decorate he.right_mem, ?_,
    he.ends_ne, hf.1, hf.2, (g.insertion x hx).px_ne⟩
  rw [unmarked_arc g (S.erase x) (Finset.erase_subset x S) u v
    he.left_mem he.right_mem he.ends_ne]
  · exact he.edge_present
  · intro z hz
    exact he.unmarked z (Finset.mem_of_mem_erase hz)

/-- A spare edge yields a second simple graph of the same size with exactly
the same x-card, but not isomorphic with all labels fixed. -/
theorem asymmetric_generator_one_card_fails {C : Graph} {S : Finset ℕ}
    {a b p : ℕ → ℕ} {x u v : ℕ}
    (hc : Simple C) (hr : Rigid ∅ C) (g : DecorationGeometry C S a b p)
    (hx : x∈S) (he : SpareEdge C S a b u v) :
    ∃ H : Graph, Simple H ∧
      H.vertices=(decorate C S a b p).vertices ∧
      Nonempty (LeafDeletion H x (decorate C (S.erase x) a b p)) ∧
      ¬ Equivalent S (decorate C S a b p) H := by
  let D := decorate C (S.erase x) a b p
  let H := insertEdge D u v (p x) x
  have hD : Simple D := decoration_simple hc g (S.erase x) (Finset.erase_subset x S)
  have hR : Rigid (S.erase x) D := decoration_rigid hc hr g (S.erase x) (Finset.erase_subset x S)
  have old := remaining_insertion g (S.erase x) (Finset.erase_subset x S)
    x hx (Finset.notMem_erase x S)
  have alt := spare_insertion g hx he
  refine ⟨H, insertion_simple hD alt, ?_, ⟨insertionDeletion hD.1 alt⟩, ?_⟩
  · rw [decorate_reinsert C S a b p x hx]
    rfl
  · rintro ⟨f⟩
    have ff : Iso (insert x (S.erase x)) (insertEdge D (a x) (b x) (p x) x) H := by
      simpa only [D, Finset.insert_erase hx, ← decorate_reinsert C S a b p x hx] using f
    have hm := rigid_insertion_mark hD.1 hR old alt ff
    exact he.unmarked x hx hm.symm

/-- Original unoriented simple edges, represented once by increasing endpoints. -/
def generatorEdges (C : Graph) : Finset (ℕ × ℕ) :=
  (C.vertices.product C.vertices).filter (fun e => e.1<e.2 ∧ C.arc e.1 e.2=1)

def orderedPair (u v : ℕ) : ℕ × ℕ := (min u v,max u v)

theorem orderedPair_eq_of_pair_eq {u v a b : ℕ} (huv : u≠v) (hab : a≠b)
    (h : ({u,v} : Finset ℕ)={a,b}) : orderedPair u v=orderedPair a b := by
  rcases pair_eq_cases huv hab h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rfl
  · simp [orderedPair, min_comm, max_comm]

/-- More original edges than leaves guarantees an unused edge. This counting
condition is sufficient; no chosen spare edge is hidden in the hypothesis. -/
theorem spare_edge_of_card {C : Graph} {S : Finset ℕ} {a b p : ℕ → ℕ}
    (g : DecorationGeometry C S a b p) (hcard : S.card<(generatorEdges C).card) :
    ∃ u v, SpareEdge C S a b u v := by
  let M := S.image (fun x => orderedPair (a x) (b x))
  have hm : M.card≤S.card := Finset.card_image_le
  have hn : ¬ generatorEdges C ⊆ M := by
    intro h
    have hh := Finset.card_le_card h
    omega
  obtain ⟨e,he,hem⟩ := Finset.not_subset.mp hn
  rcases e with ⟨u,v⟩
  have hc := Finset.mem_filter.mp he
  have huv := hc.2.1
  have hv := Finset.mem_product.mp hc.1
  refine ⟨u,v,hv.1,hv.2,hc.2.2,ne_of_lt huv,?_⟩
  intro x hx heq
  have ho := orderedPair_eq_of_pair_eq (ne_of_lt huv) (g.insertion x hx).ends_ne heq
  have hp : orderedPair u v=(u,v) := by simp [orderedPair, min_eq_left (le_of_lt huv), max_eq_right (le_of_lt huv)]
  apply hem
  exact Finset.mem_image.mpr ⟨x,hx,ho.symm.trans hp⟩

/-- If the generator has more edges than selected leaves, no individual card
is determining in the class of simple graphs of the same order. -/
theorem asymmetric_generator_no_single_card {C : Graph} {S : Finset ℕ}
    {a b p : ℕ → ℕ}
    (hc : Simple C) (hr : Rigid ∅ C) (g : DecorationGeometry C S a b p)
    (he : S.card<(generatorEdges C).card) :
    ∀ x∈S, ∃ H : Graph, Simple H ∧
      H.vertices=(decorate C S a b p).vertices ∧
      Nonempty (LeafDeletion H x (decorate C (S.erase x) a b p)) ∧
      ¬ Equivalent S (decorate C S a b p) H := by
  obtain ⟨u,v,hs⟩ := spare_edge_of_card g he
  intro x hx
  exact asymmetric_generator_one_card_fails hc hr g hx hs

end TwoCard
