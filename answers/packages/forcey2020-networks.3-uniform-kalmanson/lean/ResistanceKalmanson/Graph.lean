module

public import ResistanceKalmanson.Defs

@[expose] public section


/-! A pair of disjoint paths extends to a spanning forest with two components. -/
noncomputable section
open Finset SimpleGraph
namespace ResistanceKalmanson
variable {V : Type*} [Fintype V] [DecidableEq V]
attribute [local instance] Classical.propDecidable

omit [Fintype V] [DecidableEq V] in
lemma walk_exit {G : SimpleGraph V} {S : Set V} {x y : V}
    (p : G.Walk x y) (hx : x ∈ S) (hy : y ∉ S) :
    ∃ u ∈ S, ∃ v ∉ S, G.Adj u v := by
  induction p with
  | nil => exact (hy hx).elim
  | @cons u v z huv p ih =>
      by_cases hv : v ∈ S
      · exact ih hv hy
      · exact ⟨u, hx, v, hv, huv⟩

omit [Fintype V] [DecidableEq V] in
lemma connected_insert {G : SimpleGraph V} {A : Set V} {u v : V}
    (hA : (G.induce A).Connected) (hu : u ∈ A) (huv : G.Adj u v) :
    (G.induce (insert v A)).Connected := by
  have hsingle : (G.induce ({v} : Set V)).Preconnected := .of_subsingleton
  rw [show insert v A = A ∪ {v} by ext x; simp]
  exact
    (SimpleGraph.connected_induce_union hA.preconnected hsingle hu
      (by simp : v ∈ ({v} : Set V)) huv)

/-- Grow two disjoint connected sets without ever joining them. -/
theorem extend_connected_pair {G : SimpleGraph V} (hG : G.Connected)
    {A₀ B₀ : Set V} (hA₀ : (G.induce A₀).Connected)
    (hB₀ : (G.induce B₀).Connected) (hdis₀ : Disjoint A₀ B₀) :
    ∃ A B : Set V, A₀ ⊆ A ∧ B₀ ⊆ B ∧ Disjoint A B ∧
      (G.induce A).Connected ∧ (G.induce B).Connected ∧ A ∪ B = Set.univ := by
  classical
  let P : (Set V × Set V) → Prop := fun z =>
    A₀ ⊆ z.1 ∧ B₀ ⊆ z.2 ∧ Disjoint z.1 z.2 ∧
      (G.induce z.1).Connected ∧ (G.induce z.2).Connected
  let candidates : Finset (Set V × Set V) := Finset.univ.filter P
  have hn : candidates.Nonempty := by
    refine ⟨(A₀, B₀), ?_⟩
    simp only [candidates, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun _ h => h, fun _ h => h, hdis₀, hA₀, hB₀⟩
  obtain ⟨⟨A, B⟩, hab, hmax⟩ :=
    Finset.exists_max_image candidates (fun z => (z.1 ∪ z.2).ncard) hn
  have hp : P (A, B) := (Finset.mem_filter.mp hab).2
  obtain ⟨ha₀, hb₀, hdis, hA, hB⟩ := hp
  refine ⟨A, B, ha₀, hb₀, hdis, hA, hB, ?_⟩
  apply Set.eq_univ_of_forall
  intro x
  by_contra hx
  obtain ⟨⟨a, ha⟩⟩ := hA.nonempty
  obtain ⟨p⟩ := hG a x
  obtain ⟨u, hu, v, hv, huv⟩ := walk_exit p (Or.inl ha : a ∈ A ∪ B) hx
  have hva : v ∉ A := fun h => hv (Or.inl h)
  have hvb : v ∉ B := fun h => hv (Or.inr h)
  rcases hu with hu | hu
  · have hnew : (insert v A, B) ∈ candidates := by
      simp only [candidates, Finset.mem_filter, Finset.mem_univ, true_and, P]
      refine ⟨ha₀.trans (Set.subset_insert _ _), hb₀, ?_,
        connected_insert hA hu huv, hB⟩
      exact Set.disjoint_left.mpr (by
        intro z hz hzb
        rcases hz with rfl | hz
        · exact hvb hzb
        · exact Set.disjoint_left.mp hdis hz hzb)
    have hle := hmax (insert v A, B) hnew
    change (insert v A ∪ B).ncard ≤ (A ∪ B).ncard at hle
    have heq : insert v A ∪ B = insert v (A ∪ B) := by ext z; simp [or_assoc]
    rw [heq, Set.ncard_insert_of_notMem hv] at hle
    omega
  · have hnew : (A, insert v B) ∈ candidates := by
      simp only [candidates, Finset.mem_filter, Finset.mem_univ, true_and, P]
      refine ⟨ha₀, hb₀.trans (Set.subset_insert _ _), ?_, hA,
        connected_insert hB hu huv⟩
      exact Set.disjoint_left.mpr (by
        intro z hza hz
        rcases hz with rfl | hz
        · exact hva hza
        · exact Set.disjoint_left.mp hdis hza hz)
    have hle := hmax (A, insert v B) hnew
    change (A ∪ insert v B).ncard ≤ (A ∪ B).ncard at hle
    have heq : A ∪ insert v B = insert v (A ∪ B) := by ext z; simp
    rw [heq, Set.ncard_insert_of_notMem hv] at hle
    omega

omit [Fintype V] [DecidableEq V] in
lemma cut_reachable_color {G : SimpleGraph V} {s : V → Bool} {x y : V}
    (h : (cutGraph G s).Reachable x y) : s x = s y := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | cons h p ih => exact h.2.trans ih

omit [Fintype V] [DecidableEq V] in
/-- A connected spanning bipartition is exactly a two-color reachability map. -/
lemma partition_connectedCut {G : SimpleGraph V} {A B : Set V}
    (hdis : Disjoint A B) (hA : (G.induce A).Connected)
    (hB : (G.induce B).Connected) (hcover : A ∪ B = Set.univ) :
    ConnectedCut G (fun x => decide (x ∈ B)) := by
  classical
  let s : V → Bool := fun x => decide (x ∈ B)
  have hnot : ∀ {x}, x ∈ A → x ∉ B := by
    intro x hx hy
    exact Set.disjoint_left.mp hdis hx hy
  have hmemb : ∀ x, x ∉ B → x ∈ A := by
    intro x h
    have hx : x ∈ A ∪ B := by rw [hcover]; trivial
    exact hx.resolve_right h
  let fa : G.induce A →g cutGraph G s :=
    { toFun := Subtype.val
      map_rel' := by
        intro x y hxy
        exact ⟨hxy, by simp [s, hnot x.property, hnot y.property]⟩ }
  let fb : G.induce B →g cutGraph G s :=
    { toFun := Subtype.val
      map_rel' := by
        intro x y hxy
        exact ⟨hxy, by simp [s, x.property, y.property]⟩ }
  refine ⟨?_, fun x y => ⟨cut_reachable_color, ?_⟩⟩
  · intro b
    cases b
    · obtain ⟨⟨x, hx⟩⟩ := hA.nonempty
      exact ⟨x, by simp [hnot hx]⟩
    · obtain ⟨⟨x, hx⟩⟩ := hB.nonempty
      exact ⟨x, by simp [hx]⟩
  · intro hxy
    by_cases hx : x ∈ B
    · have hy : y ∈ B := by simpa [hx] using hxy.symm
      exact (hB ⟨x, hx⟩ ⟨y, hy⟩).map fb
    · have hy : y ∉ B := by simpa [hx] using hxy.symm
      exact (hA ⟨x, hmemb x hx⟩ ⟨y, hmemb y hy⟩).map fa

theorem linkage_iff_crossingCut {G : SimpleGraph V} (hG : G.Connected)
    (a b c d : V) : HasLinkage G a c b d ↔ HasCrossingCut G a b c d := by
  classical
  constructor
  · rintro ⟨p, q, hpq⟩
    let A₀ : Set V := {v | v ∈ p.support}
    let B₀ : Set V := {v | v ∈ q.support}
    have hd : Disjoint A₀ B₀ := Set.disjoint_left.mpr (by
      intro x hx hy
      exact Finset.disjoint_left.mp hpq
        (List.mem_toFinset.mpr hx) (List.mem_toFinset.mpr hy))
    obtain ⟨A, B, ha, hb, hab, hA, hB, hcover⟩ :=
      extend_connected_pair hG p.connected_induce_support q.connected_induce_support hd
    have haa := ha p.start_mem_support
    have hac := ha p.end_mem_support
    have hbb := hb q.start_mem_support
    have hbd := hb q.end_mem_support
    have hna : a ∉ B := fun h => Set.disjoint_left.mp hab haa h
    have hnc : c ∉ B := fun h => Set.disjoint_left.mp hab hac h
    refine ⟨fun x => decide (x ∈ B), partition_connectedCut hab hA hB hcover, ?_⟩
    simp [hna, hnc, hbb, hbd]
  · rintro ⟨s, hs, hac, hbd, hab⟩
    obtain ⟨p⟩ := (hs.2 a c).mpr hac
    obtain ⟨q⟩ := (hs.2 b d).mpr hbd
    have hle : cutGraph G s ≤ G := fun _ _ h => h.1
    refine ⟨p.mapLe hle, q.mapLe hle, ?_⟩
    rw [SimpleGraph.Walk.support_mapLe_eq_support,
      SimpleGraph.Walk.support_mapLe_eq_support]
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have hax := cut_reachable_color
      (SimpleGraph.Walk.reachable_of_mem_support
        (w := p) p.start_mem_support (List.mem_toFinset.mp hx))
    have hbx := cut_reachable_color
      (SimpleGraph.Walk.reachable_of_mem_support
        (w := q) q.start_mem_support (List.mem_toFinset.mp hy))
    exact hab (hax.trans hbx.symm)

lemma component_card_of_color {F : SimpleGraph V} {s : V → Bool}
    (hs : Function.Surjective s)
    (hr : ∀ x y, F.Reachable x y ↔ s x = s y) :
    Nat.card F.ConnectedComponent = 2 := by
  classical
  let f : F.ConnectedComponent → Bool :=
    Quot.lift s (fun x y h => (hr x y).mp h)
  have hi : Function.Injective f := by
    intro x y
    refine Quot.induction_on₂ x y ?_
    intro a b hab
    exact SimpleGraph.ConnectedComponent.sound ((hr a b).mpr hab)
  have hu : Function.Surjective f := by
    intro b
    obtain ⟨x, hx⟩ := hs b
    exact ⟨F.connectedComponentMk x, hx⟩
  have hc := Nat.card_congr (Equiv.ofBijective f ⟨hi, hu⟩)
  simpa using hc

lemma twoForest_color {F G : SimpleGraph V} (hF : F ∈ twoForests G) :
    ∃ s : V → Bool, ∀ x y, F.Reachable x y ↔ s x = s y := by
  classical
  have hc : Nat.card F.ConnectedComponent = 2 :=
    (Finset.mem_filter.mp hF).2.2.2
  let := Fintype.ofFinite F.ConnectedComponent
  let e : F.ConnectedComponent ≃ Bool := Fintype.equivOfCardEq (by
    simpa [Nat.card_eq_fintype_card] using hc)
  refine ⟨fun x => e (F.connectedComponentMk x), fun x y => ?_⟩
  rw [e.injective.eq_iff, SimpleGraph.ConnectedComponent.eq]

theorem crossingCut_iff_forest {G : SimpleGraph V} (a b c d : V) :
    HasCrossingCut G a b c d ↔
      ∃ F ∈ twoForests G, pairing F a c b d := by
  classical
  constructor
  · rintro ⟨s, hs, hac, hbd, hab⟩
    obtain ⟨F, hle, hacyc, hreach⟩ :=
      (cutGraph G s).exists_isAcyclic_reachable_eq_le
    have hr : ∀ x y, F.Reachable x y ↔ s x = s y := by
      intro x y
      rw [hreach]
      exact hs.2 x y
    refine ⟨F, ?_, (hr a c).mpr hac, (hr b d).mpr hbd, ?_⟩
    · simp only [twoForests, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hle.trans (fun _ _ h => h.1), hacyc, component_card_of_color hs.1 hr⟩
    · exact fun h => hab ((hr a b).mp h)
  · rintro ⟨F, hF, hac, hbd, hab⟩
    have hle : F ≤ G := (Finset.mem_filter.mp hF).2.1
    obtain ⟨s, hr⟩ := twoForest_color hF
    have hne : s a ≠ s b := fun h => hab ((hr a b).mpr h)
    have hs : Function.Surjective s := by
      intro z
      cases ha : s a <;> cases hb : s b <;> cases z
      all_goals first | exact ⟨a, ha⟩ | exact ⟨b, hb⟩ | exact (hne (ha.trans hb.symm)).elim
    have hcut : ∀ x y, (cutGraph G s).Reachable x y ↔ s x = s y := by
      intro x y
      refine ⟨cut_reachable_color, fun h => ?_⟩
      apply ((hr x y).mpr h).mono
      intro u v huv
      exact ⟨hle huv, (hr u v).mp huv.reachable⟩
    exact ⟨s, ⟨hs, hcut⟩, (hr a c).mp hac, (hr b d).mp hbd, hne⟩

theorem linkage_iff_crossingForest {G : SimpleGraph V} (hG : G.Connected)
    (a b c d : V) : HasLinkage G a c b d ↔
      ∃ F ∈ twoForests G, pairing F a c b d :=
  (linkage_iff_crossingCut hG a b c d).trans (crossingCut_iff_forest a b c d)

end ResistanceKalmanson
