module

public import SupportCycleSearch.Defs
import all SupportCycleSearch.Defs

public section

namespace SupportCycleSearch

private abbrev ChordStep (T C : Finset Arc) (e f : Arc) : Prop :=
  e ∈ C ∧ f ∈ C ∧ Overlap T e f

private theorem overlap_symm {T : Finset Arc} {e f : Arc} (overlap : Overlap T e f) :
    Overlap T f e := by
  obtain ⟨hne, a, he, hf⟩ := overlap
  exact ⟨hne.symm, a, hf, he⟩

private theorem enlarge_connected {T C S : Finset Arc} (hcs : C ⊆ S)
    (hC : ChordConnected T C) (hS : ChordConnected T S) (nonempty : C.Nonempty)
    (smaller : C.card < S.card) :
    ∃ y ∈ S, y ∉ C ∧ ChordConnected T (insert y C) := by
  obtain ⟨start, hstart⟩ := nonempty
  have strict : C ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hcs, fun he => by simp [he] at smaller⟩
  obtain ⟨target, htarget, outside⟩ := Finset.exists_of_ssubset strict
  have firstExit {v : Arc} (path : Relation.ReflTransGen (ChordStep T S) start v)
      (hv : v ∉ C) : ∃ x ∈ C, ∃ y ∈ S, y ∉ C ∧ Overlap T x y := by
    induction path with
    | refl => exact (hv hstart).elim
    | @tail x y path edge ih =>
      by_cases hx : x ∈ C
      · exact ⟨x, hx, y, edge.2.1, hv, edge.2.2⟩
      · exact ih hx
  obtain ⟨x, hx, y, hy, hynot, hxy⟩ := firstExit (hS start (hcs hstart) target htarget) outside
  refine ⟨y, hy, hynot, ?_⟩
  have oldConnection (u v : Arc) (hu : u ∈ C) (hv : v ∈ C) :
      Relation.ReflTransGen (ChordStep T (insert y C)) u v :=
    Relation.ReflTransGen.mono
      (fun _ _ edge =>
        ⟨Finset.mem_insert_of_mem edge.1, Finset.mem_insert_of_mem edge.2.1, edge.2.2⟩)
      u v (hC u hu v hv)
  have stepOut : ChordStep T (insert y C) x y :=
    ⟨Finset.mem_insert_of_mem hx, Finset.mem_insert_self y C, hxy⟩
  have stepIn : ChordStep T (insert y C) y x :=
    ⟨stepOut.2.1, stepOut.1, overlap_symm hxy⟩
  intro u hu v hv
  rcases Finset.mem_insert.mp hu with hue | huc <;>
    rcases Finset.mem_insert.mp hv with hve | hvc
  · rw [hue, hve]
  · rw [hue]
    exact (Relation.ReflTransGen.single stepIn).trans (oldConnection x v hx hvc)
  · rw [hve]
    exact (oldConnection u x huc hx).tail stepOut
  · exact oldConnection u v huc hvc

private theorem connected_subset_card (T S : Finset Arc) (hS : ChordConnected T S)
    (n : Nat) (hn : n ≤ S.card) :
    ∃ C ⊆ S, C.card = n ∧ ChordConnected T C := by
  induction n with
  | zero =>
    refine ⟨∅, Finset.empty_subset _, rfl, ?_⟩
    simp [ChordConnected]
  | succ n ih =>
    obtain ⟨C, hcs, hcard, hC⟩ := ih (by omega)
    by_cases hc : C.Nonempty
    · obtain ⟨y, hy, hnew, hconnected⟩ :=
        enlarge_connected hcs hC hS hc (by omega)
      refine ⟨insert y C, Finset.insert_subset hy hcs, ?_, hconnected⟩
      rw [Finset.card_insert_of_notMem hnew, hcard]
    · have hc0 : n = 0 := by
        rw [Finset.not_nonempty_iff_eq_empty.mp hc] at hcard
        simpa using hcard.symm
      obtain ⟨y, hy⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
      refine ⟨{y}, Finset.singleton_subset_iff.mpr hy, by simp [hc0], ?_⟩
      intro u hu v hv
      rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv]

/-- A bound on connected components is equivalent to forbidding connected subsets of the
first disallowed size. -/
theorem fits_iff_forbids_connected_sets (T S : Finset Arc) (k : Nat) :
    Fits T S k ↔ ¬ ∃ C ⊆ S, C.card = k + 1 ∧ ChordConnected T C := by
  constructor
  · rintro h ⟨C, hcs, hcard, hC⟩
    have := h C hcs hC
    omega
  · intro h C hcs hC
    by_contra! exceeds
    obtain ⟨D, hdc, hcard, hD⟩ := connected_subset_card T C hC (k + 1) (by omega)
    exact h ⟨D, hdc.trans hcs, hcard, hD⟩

/-- At threshold one an overlap edge is exactly a forbidden choice. -/
theorem fits_one_iff_pairwise_disjoint (T S : Finset Arc) :
    Fits T S 1 ↔ ∀ e ∈ S, ∀ f ∈ S, ¬ Overlap T e f := by
  constructor
  · intro h e he f hf hoverlap
    have hC : ChordConnected T ({e, f} : Finset Arc) := by
      intro u hu v hv
      rcases Finset.mem_insert.mp hu with hue | huf <;>
        rcases Finset.mem_insert.mp hv with hve | hvf
      · rw [hue, hve]
      · rw [hue, Finset.mem_singleton.mp hvf]
        exact Relation.ReflTransGen.single ⟨by simp, by simp, hoverlap⟩
      · rw [Finset.mem_singleton.mp huf, hve]
        exact Relation.ReflTransGen.single ⟨by simp, by simp, overlap_symm hoverlap⟩
      · rw [Finset.mem_singleton.mp huf, Finset.mem_singleton.mp hvf]
    have cap := h {e, f} (Finset.insert_subset he (Finset.singleton_subset_iff.mpr hf)) hC
    have distinct := hoverlap.1
    simp [Finset.card_insert_of_notMem, distinct] at cap
  · intro none C hcs hC
    apply Finset.card_le_one.mpr
    intro e he f hf
    have path := hC e he f hf
    induction path with
    | refl => rfl
    | tail _ edge _ => exact (none _ (hcs edge.1) _ (hcs edge.2.1) edge.2.2).elim

private theorem within_mono {A B : Finset Arc} (h : A ⊆ B) (W : Finset Nat) :
    Within A W ⊆ Within B W :=
  Finset.filter_subset_filter _ h

private theorem connected_on_mono {A B : Finset Arc} (h : A ⊆ B) (W : Finset Nat) :
    ConnectedOn A W → ConnectedOn B W := by
  intro connected u hu v hv
  refine Relation.ReflTransGen.mono ?_ u v (connected u hu v hv)
  rintro a b ⟨ha, hb, hab⟩
  exact ⟨ha, hb, hab.imp (fun he => h he) (fun he => h he)⟩

/-- Deleting arcs cannot raise the maximum block rank. -/
theorem level_mono_under_arc_deletion (vertices : Finset Nat) (A B : Finset Arc)
    (h : A ⊆ B) (k : Nat) : LevelAtMost vertices B k → LevelAtMost vertices A k := by
  intro levels W hw hconn
  have larger : TwoConnected B W :=
    ⟨hconn.1, connected_on_mono h W hconn.2.1,
      fun v hv => connected_on_mono h (W.erase v) (hconn.2.2 v hv)⟩
  have hc := Finset.card_le_card (within_mono h W)
  have hb := levels W hw larger
  omega

/-- The arborescence supplies incoming arcs and the selected chords repair missing outgoing arcs. -/
theorem selected_deficiencies_form_support (N : Network) (T S : Finset Arc)
    (tree : Arborescence N T) (selected : SelectsDeficiencies N T S) :
    IsSupport N (T ∪ S) := by
  have indeg_mono (A B : Finset Arc) (h : A ⊆ B) (u : Nat) : InDegree A u ≤ InDegree B u :=
    Finset.card_le_card (Finset.filter_subset_filter _ h)
  have outdeg_mono (A B : Finset Arc) (h : A ⊆ B) (u : Nat) : OutDegree A u ≤ OutDegree B u :=
    Finset.card_le_card (Finset.filter_subset_filter _ h)
  refine ⟨Finset.union_subset tree.1 selected.1, ?_, ?_⟩
  · intro u hu hn
    have hm := indeg_mono T (T ∪ S) Finset.subset_union_left u
    have ht := tree.2 u hu hn
    omega
  · intro u hu hn
    by_cases zero : OutDegree T u = 0
    · have hc := selected.2.2 u hu
      rw [ite_eq_left ⟨hn, zero⟩] at hc
      have hs := outdeg_mono S (T ∪ S) Finset.subset_union_right u
      omega
    · have ht := outdeg_mono T (T ∪ S) Finset.subset_union_left u
      omega

/-- A binary block with distinct degree-two entry and sink satisfies the arc budget. -/
theorem binary_block_rank_arc_budget
    (arcs vertices rank degreeTwo degreeThree : Nat)
    (rankIdentity : arcs + 1 = vertices + rank)
    (partition : vertices = degreeTwo + degreeThree)
    (handshake : 2 * arcs = 2 * degreeTwo + 3 * degreeThree)
    (entryAndSink : 2 ≤ degreeTwo) : 3 * rank ≤ arcs + 1 := by
  omega

end SupportCycleSearch
