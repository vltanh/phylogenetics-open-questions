module

public import GalledPlanarity.Defs

@[expose] public noncomputable section

namespace GalledPlanarity
open Finset

@[simp] theorem id_eq {k v l w : ℕ} : idOf k v = idOf l w ↔ k = l ∧ v = w :=
  Nat.pair_eq_pair

@[simp] theorem pairId_eq {e f : ℕ × ℕ} : pairId e = pairId f ↔ e = f := by
  simp [pairId, Nat.pair_eq_pair, Prod.ext_iff]

theorem fresh_not_mem (G : Graph) : fresh G ∉ G.verts := by
  intro h
  have bound : fresh G ≤ G.verts.sup id := Finset.le_sup (f := id) h
  simp only [fresh] at bound
  omega

theorem incident_fst {A : Finset (ℕ × ℕ)} {a b : ℕ} (e : (a,b) ∈ A) : a ∈ incident A :=
  mem_union_left _ (mem_image_of_mem Prod.fst e)

theorem incident_snd {A : Finset (ℕ × ℕ)} {a b : ℕ} (e : (a,b) ∈ A) : b ∈ incident A :=
  mem_union_right _ (mem_image_of_mem Prod.snd e)

theorem network_root_arc {G : Graph} {v : ℕ} (hv : v ∈ G.verts) :
    (idOf 0 0,idOf 1 v) ∈ (networkFrom G).graph.arcs := by
  simp only [networkFrom, mem_union, mem_biUnion, mem_insert, mem_singleton]
  exact Or.inl (Or.inl ⟨v,hv,Or.inl rfl⟩)

theorem network_parent_arcs {G : Graph} {e : ℕ × ℕ} (he : e ∈ G.arcs) :
    (idOf 1 e.1,idOf 4 (pairId e)) ∈ (networkFrom G).graph.arcs ∧
    (idOf 1 e.2,idOf 4 (pairId e)) ∈ (networkFrom G).graph.arcs := by
  simp only [networkFrom, mem_union, mem_biUnion, mem_insert, mem_singleton]
  exact ⟨Or.inr ⟨e,he,Or.inl rfl⟩,Or.inr ⟨e,he,Or.inr (Or.inl rfl)⟩⟩

theorem padding_arcs {D : Network} {e : ℕ × ℕ} (he : e ∈ D.graph.arcs) :
    (idOf 0 e.1,idOf 1 (pairId e)) ∈ (padded D).graph.arcs ∧
    (idOf 1 (pairId e),idOf 0 e.2) ∈ (padded D).graph.arcs := by
  simp only [padded, mem_biUnion, mem_insert, mem_singleton]
  exact ⟨⟨e,he,Or.inl rfl⟩,⟨e,he,Or.inr (Or.inl rfl)⟩⟩

/-- A branch set consists of an anchor and the midpoints attached to its outgoing edges. -/
def starBranch (G : Graph) (anchor : ℕ → ℕ) (midpoint : (ℕ × ℕ) → ℕ) (v : ℕ) : Finset ℕ :=
  insert (anchor v) ((G.arcs.filter (fun e => e.1 = v)).image midpoint)

theorem anchor_mem {G : Graph} {anchor : ℕ → ℕ} {midpoint : (ℕ × ℕ) → ℕ} (v : ℕ) :
    anchor v ∈ starBranch G anchor midpoint v := by simp [starBranch]

theorem midpoint_mem {G : Graph} {anchor : ℕ → ℕ} {midpoint : (ℕ × ℕ) → ℕ}
    {e : ℕ × ℕ} (he : e ∈ G.arcs) : midpoint e ∈ starBranch G anchor midpoint e.1 := by
  exact mem_insert_of_mem (mem_image_of_mem midpoint (mem_filter.mpr ⟨he,rfl⟩))

theorem star_mem_cases {G : Graph} {anchor : ℕ → ℕ} {midpoint : (ℕ × ℕ) → ℕ} {v a : ℕ}
    (ha : a ∈ starBranch G anchor midpoint v) :
    a = anchor v ∨ ∃ e ∈ G.arcs, e.1 = v ∧ midpoint e = a := by
  simpa only [starBranch,mem_insert,mem_image,mem_filter,and_assoc] using ha

theorem star_disjoint {G : Graph} {anchor : ℕ → ℕ} {midpoint : (ℕ × ℕ) → ℕ}
    (ia : Function.Injective anchor) (im : Function.Injective midpoint)
    (separate : ∀ v e, anchor v ≠ midpoint e) {u v : ℕ} (huv : u ≠ v) :
    Disjoint (starBranch G anchor midpoint u) (starBranch G anchor midpoint v) := by
  rw [Finset.disjoint_left]
  intro z hu hv
  rcases star_mem_cases hu with rfl | ⟨e, _, he, rfl⟩ <;>
    rcases star_mem_cases hv with eq | ⟨f, _, hf, eq⟩
  · exact huv (ia eq)
  · exact separate _ _ eq.symm
  · exact separate _ _ eq.symm
  · exact huv (he.symm.trans ((congrArg Prod.fst (im eq.symm)).trans hf))

theorem star_connected {G H : Graph} {anchor : ℕ → ℕ} {midpoint : (ℕ × ℕ) → ℕ} {v : ℕ}
    (arm : ∀ e ∈ G.arcs, adj H (anchor e.1) (midpoint e)) {a b : ℕ}
    (ha : a ∈ starBranch G anchor midpoint v) (hb : b ∈ starBranch G anchor midpoint v) :
    Relation.ReflTransGen (fun x y => x ∈ starBranch G anchor midpoint v ∧
      y ∈ starBranch G anchor midpoint v ∧ adj H x y) a b := by
  have join {x : ℕ} (hx : x ∈ starBranch G anchor midpoint v) :
      x = anchor v ∨ adj H (anchor v) x := by
    rcases star_mem_cases hx with h | ⟨e,he,rfl,rfl⟩
    · exact Or.inl h
    · exact Or.inr (arm e he)
  have left : Relation.ReflTransGen (fun x y => x ∈ starBranch G anchor midpoint v ∧
      y ∈ starBranch G anchor midpoint v ∧ adj H x y) a (anchor v) := by
    rcases join ha with h | h
    · subst a
      exact .refl
    · exact .single ⟨ha,anchor_mem v,h.symm⟩
  rcases join hb with h | h
  · subst b
    exact left
  · exact left.tail ⟨anchor_mem v,hb,h⟩

/-- The private-leaf expansion retains the original underlying graph as a minor. -/
theorem padded_minor (D : Network) : minor D.graph (padded D).graph := by
  let H := (padded D).graph
  let o := idOf 0
  let b := fun e => idOf 1 (pairId e)
  refine ⟨starBranch D.graph o b, ?_, ?_, ?_⟩
  · intro v hv
    refine ⟨⟨o v, anchor_mem v⟩, ?_, ?_⟩
    · intro a ha
      rcases star_mem_cases ha with rfl | ⟨e, he, _, rfl⟩
      · exact mem_union_left _ (mem_image_of_mem o hv)
      · exact mem_union_right _ (incident_snd (padding_arcs he).1)
    · intro a ha c hc
      exact star_connected (H := H) (fun _ he => Or.inl (padding_arcs he).1) ha hc
  · intro u _ v _ h
    exact star_disjoint (fun _ _ h => (id_eq.mp h).2)
      (fun _ _ h => pairId_eq.mp (id_eq.mp h).2) (fun _ _ h => by cases (id_eq.mp h).1) h
  · intro e he
    exact ⟨b e, midpoint_mem he, o e.2, anchor_mem e.2, Or.inl (padding_arcs he).2⟩

/-- The graph-indexed network retains the source cone by contracting incidence stars. -/
theorem cone_minor (G : Graph) (validG : valid G) (vertices : G.verts.Nonempty) :
    minor (cone G) (networkFrom G).graph := by
  let H := (networkFrom G).graph
  let r := idOf 0 0
  let u := idOf 1
  let h := fun e => idOf 4 (pairId e)
  let B := fun v => if v = fresh G then {r} else starBranch G u h v
  have notFresh {v : ℕ} (hv : v ∈ G.verts) : v ≠ fresh G := fun eq => fresh_not_mem G (eq ▸ hv)
  have donorBranch {v : ℕ} (hv : v ∈ G.verts) : B v = starBranch G u h v := by simp [B, notFresh hv]
  have rmem : r ∈ H.verts := by
    obtain ⟨w,hw⟩ := vertices
    exact incident_fst (network_root_arc hw)
  have rApart (v : ℕ) : Disjoint ({r} : Finset ℕ) (starBranch G u h v) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    have ar : a = r := mem_singleton.mp ha
    rcases star_mem_cases hb with eq | ⟨e, _, _, eq⟩
    · have er : idOf 0 0 = idOf 1 v := ar.symm.trans eq
      simp at er
    · have er : idOf 4 (pairId e) = idOf 0 0 := eq.trans ar
      simp at er
  refine ⟨B, ?_, ?_, ?_⟩
  · intro v hv
    rcases mem_insert.mp hv with rfl | hv
    · have hB : B (fresh G) = {r} := by simp [B]
      rw [hB]
      refine ⟨singleton_nonempty _, ?_, ?_⟩
      · simpa using rmem
      · intro a ha b hb
        have ar : a = r := mem_singleton.mp ha
        have br : b = r := mem_singleton.mp hb
        subst a
        subst b
        exact .refl
    · rw [donorBranch hv]
      refine ⟨⟨u v, anchor_mem v⟩, ?_, ?_⟩
      · intro a ha
        rcases star_mem_cases ha with rfl | ⟨e,he,_,rfl⟩
        · exact incident_snd (network_root_arc hv)
        · exact incident_snd (network_parent_arcs he).1
      · intro a ha b hb
        exact star_connected (H := H) (fun _ he => Or.inl (network_parent_arcs he).1) ha hb
  · intro v hv w hw different
    rcases mem_insert.mp hv with rfl | hv <;> rcases mem_insert.mp hw with rfl | hw
    · exact (different rfl).elim
    · simpa [B,notFresh hw] using rApart w
    · simpa [B,notFresh hv] using (rApart v).symm
    · rw [donorBranch hv, donorBranch hw]
      exact star_disjoint (fun _ _ h => (id_eq.mp h).2)
        (fun _ _ h => pairId_eq.mp (id_eq.mp h).2) (fun _ _ h => by cases (id_eq.mp h).1) different
  · intro e he
    rcases mem_union.mp he with he | he
    · obtain ⟨hv,hw,_⟩ := validG e he
      refine ⟨h e, donorBranch hv ▸ midpoint_mem he, u e.2, donorBranch hw ▸ anchor_mem e.2, ?_⟩
      exact Or.inr (network_parent_arcs he).2
    · obtain ⟨v,hv,rfl⟩ := mem_image.mp he
      refine ⟨r, by simp [B], u v, donorBranch hv ▸ anchor_mem v, ?_⟩
      exact Or.inl (network_root_arc hv)

/-- Every arc in the graph-indexed network goes to the next directed level. -/
def graphLevel (v : ℕ) : ℕ :=
  match (Nat.unpair v).1 with
  | 0 => 0
  | 1 => 1
  | 5 => 3
  | _ => 2

theorem graphLevel_step {G : Graph} {e : ℕ × ℕ} (he : e ∈ (networkFrom G).graph.arcs) :
    graphLevel e.2 = graphLevel e.1 + 1 := by
  simp only [networkFrom, mem_union, mem_biUnion, mem_insert, mem_singleton, mem_image] at he
  rcases he with (⟨v, _, rfl | rfl⟩ | ⟨v, _, rfl⟩) | ⟨a, _, rfl | rfl | rfl⟩ <;>
    simp [graphLevel,idOf,Nat.unpair_pair]

theorem network_acyclic (G : Graph) : acyclic (networkFrom G).graph := by
  exact ⟨graphLevel, fun _ he => by have := graphLevel_step he; omega⟩

/-- In a graph where every arc advances one level, deleting the arc removes every route
between its endpoints. -/
theorem unit_levels_no_shortcut (A : Finset (ℕ × ℕ)) (L : ℕ → ℕ)
    (step : ∀ e ∈ A, L e.2 = L e.1 + 1) (e : ℕ × ℕ) (he : e ∈ A) :
    ¬ reach (A.erase e) e.1 e.2 := by
  have inc := step e he
  have increasing {v : ℕ} (p : reach (A.erase e) e.1 v) : v = e.1 ∨ L e.1 < L v := by
    induction p with
    | refl => exact Or.inl rfl
    | @tail a b _ ab ih =>
      have h : (a,b) ∈ A := mem_of_mem_erase ab
      have hs : L b = L a + 1 := step (a,b) h
      rcases ih with rfl | ha <;> omega
  have impossible {v : ℕ} (p : reach (A.erase e) e.1 v) : v ≠ e.2 := by
    intro eq
    have el := congrArg L eq
    rcases Relation.ReflTransGen.cases_tail p with hv | ⟨a,path,last⟩
    · rw [hv] at el
      omega
    · have hs : L v = L a + 1 := step (a,v) (mem_of_mem_erase last)
      rcases increasing path with ha | ht
      · have pair : (a,v) = e := Prod.ext ha eq
        rw [pair] at last
        exact (mem_erase.mp last).1 rfl
      · omega
  exact fun p => impossible p rfl

theorem network_shortcut_free (G : Graph) (e : ℕ × ℕ) (he : e ∈ (networkFrom G).graph.arcs) :
    ¬ reach ((networkFrom G).graph.arcs.erase e) e.1 e.2 :=
  unit_levels_no_shortcut _ graphLevel (fun _ ha => graphLevel_step ha) e he

theorem network_graph_valid (G : Graph) : valid (networkFrom G).graph := by
  intro e he
  refine ⟨incident_fst he,incident_snd he,?_⟩
  intro same
  have inc := graphLevel_step he
  rw [same] at inc
  omega

theorem network_arc_cases {G : Graph} {e : ℕ × ℕ} (he : e ∈ (networkFrom G).graph.arcs) :
    ((∃ v ∈ G.verts, e = (idOf 0 0,idOf 1 v) ∨ e = (idOf 1 v,idOf 2 v)) ∨
      (∃ v ∈ G.verts, ins G v ∪ outs G v = ∅ ∧ (idOf 1 v,idOf 3 v) = e)) ∨
    (∃ f ∈ G.arcs, e = (idOf 1 f.1,idOf 4 (pairId f)) ∨
      e = (idOf 1 f.2,idOf 4 (pairId f)) ∨ e = (idOf 4 (pairId f),idOf 5 (pairId f))) := by
  simpa only [networkFrom, mem_union, mem_biUnion, mem_insert, mem_singleton,
    mem_image, mem_filter, and_assoc] using he

theorem network_leaf_arc {G : Graph} {v : ℕ} (hv : v ∈ G.verts) :
    (idOf 1 v,idOf 2 v) ∈ (networkFrom G).graph.arcs := by
  simp only [networkFrom, mem_union, mem_biUnion, mem_insert, mem_singleton]
  exact Or.inl (Or.inl ⟨v,hv,Or.inr rfl⟩)

@[simp] theorem mem_ins_iff {H : Graph} {a b : ℕ} : a ∈ ins H b ↔ (a,b) ∈ H.arcs := by
  unfold ins
  constructor
  · intro ha
    obtain ⟨⟨u,v⟩,hu,hp⟩ := mem_image.mp ha
    change u = a at hp
    obtain ⟨ha,hq⟩ := mem_filter.mp hu
    change v = b at hq
    simpa only [hp,hq] using ha
  · intro h
    exact mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨h,rfl⟩,rfl⟩

@[simp] theorem mem_outs_iff {H : Graph} {a b : ℕ} : b ∈ outs H a ↔ (a,b) ∈ H.arcs := by
  unfold outs
  constructor
  · intro ha
    obtain ⟨⟨u,v⟩,hu,hp⟩ := mem_image.mp ha
    change v = b at hp
    obtain ⟨ha,hq⟩ := mem_filter.mp hu
    change u = a at hq
    simpa only [hp,hq] using ha
  · intro h
    exact mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨h,rfl⟩,rfl⟩

theorem ordinary_parent_unique {G : Graph} {a b c : ℕ}
    (he : (a,b) ∈ (networkFrom G).graph.arcs) (hf : (c,b) ∈ (networkFrom G).graph.arcs)
    (ordinary : (Nat.unpair b).1 ≠ 4) : a = c := by
  obtain (⟨v, _, h | h⟩ | ⟨v, _, _, h⟩) | ⟨e, _, h | h | h⟩ := network_arc_cases he <;>
    cases h <;>
    simp only [idOf,Nat.unpair_pair,ne_eq] at ordinary <;> try contradiction
  all_goals
    obtain (⟨w, _, h | h⟩ | ⟨w, _, _, h⟩) | ⟨f, _, h | h | h⟩ := network_arc_cases hf <;>
    simp only [Prod.mk.injEq,id_eq] at h <;> aesop

theorem ordinary_indegree {G : Graph} {a b : ℕ} (ha : (a,b) ∈ (networkFrom G).graph.arcs)
    (ordinary : (Nat.unpair b).1 ≠ 4) : ins (networkFrom G).graph b = {a} := by
  ext c
  simp only [mem_ins_iff,mem_singleton]
  exact ⟨fun hc => (ordinary_parent_unique ha hc ordinary).symm, fun eq => eq.symm ▸ ha⟩

/-- The graph-indexed construction is tree-child and has no shortcut arcs. -/
theorem network_normal (G : Graph) (validG : valid G) : normal (networkFrom G) := by
  refine ⟨?_, network_shortcut_free G⟩
  intro a _ nonempty
  obtain ⟨b, hb⟩ := nonempty
  rw [mem_outs_iff] at hb
  have ordinary {x y : ℕ} (hxy : (x,y) ∈ (networkFrom G).graph.arcs)
      (hy : (Nat.unpair y).1 ≠ 4) : y ∈ outs (networkFrom G).graph x ∧
        (ins (networkFrom G).graph y).card = 1 := by
    rw [mem_outs_iff, ordinary_indegree hxy hy, card_singleton]
    exact ⟨hxy,rfl⟩
  obtain (⟨v, hv, h | h⟩ | ⟨v, hv, _, h⟩) | ⟨e, he, h | h | h⟩ := network_arc_cases hb
  · cases h
    exact ⟨_, ordinary hb (by simp [idOf,Nat.unpair_pair])⟩
  · cases h
    exact ⟨_, ordinary hb (by simp [idOf,Nat.unpair_pair])⟩
  · cases h
    exact ⟨_, ordinary hb (by simp [idOf,Nat.unpair_pair])⟩
  · cases h
    exact ⟨_, ordinary (network_leaf_arc (validG e he).1) (by simp [idOf,Nat.unpair_pair])⟩
  · cases h
    exact ⟨_, ordinary (network_leaf_arc (validG e he).2.1) (by simp [idOf,Nat.unpair_pair])⟩
  · cases h
    exact ⟨_, ordinary hb (by simp [idOf,Nat.unpair_pair])⟩

theorem reticulation_indegree_at_least_two {G : Graph} (validG : valid G)
    {e : ℕ × ℕ} (he : e ∈ G.arcs) : 1 < (ins (networkFrom G).graph (idOf 4 (pairId e))).card := by
  have subset : {idOf 1 e.1,idOf 1 e.2} ⊆ ins (networkFrom G).graph (idOf 4 (pairId e)) := by
    intro a ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact mem_ins_iff.mpr (network_parent_arcs he).1
    · exact mem_ins_iff.mpr (network_parent_arcs he).2
  have hcard := card_le_card subset
  have hneq : idOf 1 e.1 ≠ idOf 1 e.2 := fun h => (validG e he).2.2 (id_eq.mp h).2
  simp [hneq] at hcard
  omega

/-- The simultaneous reticulation time assignments are valid for the literal construction. -/
theorem network_temporal (G : Graph) (validG : valid G) : temporal (networkFrom G) := by
  let time := fun v => match (Nat.unpair v).1 with
    | 0 => 0
    | 1 | 4 => 1
    | _ => 2
  refine ⟨time, ?_⟩
  intro a ha
  have ordinary {u v : ℕ} (huv : (u,v) ∈ (networkFrom G).graph.arcs)
      (hv : (Nat.unpair v).1 ≠ 4) : ¬ 1 < (ins (networkFrom G).graph v).card := by
    simp [ordinary_indegree huv hv]
  rcases network_arc_cases ha with (⟨v, _, rfl | rfl⟩ | ⟨v, _, _, rfl⟩) | ⟨e, he, rfl | rfl | rfl⟩
  · rw [ite_eq_right (ordinary ha (by simp [idOf,Nat.unpair_pair]))]
    simp [time,idOf,Nat.unpair_pair]
  · rw [ite_eq_right (ordinary ha (by simp [idOf,Nat.unpair_pair]))]
    simp [time,idOf,Nat.unpair_pair]
  · rw [ite_eq_right (ordinary ha (by simp [idOf,Nat.unpair_pair]))]
    simp [time,idOf,Nat.unpair_pair]
  · rw [ite_eq_left (reticulation_indegree_at_least_two validG he)]
    simp [time,idOf,Nat.unpair_pair]
  · rw [ite_eq_left (reticulation_indegree_at_least_two validG he)]
    simp [time,idOf,Nat.unpair_pair]
  · rw [ite_eq_right (ordinary ha (by simp [idOf,Nat.unpair_pair]))]
    simp [time,idOf,Nat.unpair_pair]

theorem network_root_indegree (G : Graph) : ins (networkFrom G).graph (idOf 0 0) = ∅ := by
  ext u
  simp only [mem_ins_iff,notMem_empty,iff_false]
  intro he
  rcases network_arc_cases he with (⟨v, _, h | h⟩ | ⟨v, _, _, h⟩) | ⟨e, _, h | h | h⟩ <;>
    simp [Prod.mk.injEq,id_eq] at h

/-- Every reticulation in the graph-indexed construction has its intended gall. -/
theorem network_galled (G : Graph) (validG : valid G) : galled (networkFrom G) := by
  intro v _ high
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (ins (networkFrom G).graph v).card by omega)
  have arc := mem_ins_iff.mp ha
  have rv : (Nat.unpair v).1 = 4 := by
    by_contra h
    rw [ordinary_indegree arc h,card_singleton] at high
    omega
  have represents : ∃ e ∈ G.arcs, v = idOf 4 (pairId e) := by
    rcases network_arc_cases arc with (⟨w, _, h | h⟩ | ⟨w, _, _, h⟩) | ⟨e, he, h | h | h⟩ <;>
      cases h <;> simp only [idOf,Nat.unpair_pair] at rv <;> try omega
    all_goals exact ⟨e,he,rfl⟩
  obtain ⟨e,he,rfl⟩ := represents
  have vl := (validG e he).1
  have vr := (validG e he).2.1
  have separate := (validG e he).2.2
  let r := idOf 0 0
  let h := idOf 4 (pairId e)
  have path {i : ℕ} (hi : i ∈ G.verts) (hi' : (idOf 1 i,h) ∈ (networkFrom G).graph.arcs) :
      treePath (networkFrom G).graph r h [r,idOf 1 i,h] := by
    have rootArc := network_root_arc hi
    have inD := ordinary_indegree rootArc (by simp [idOf,Nat.unpair_pair])
    simp [treePath,r,h,rootArc,hi',network_root_indegree,inD]
  refine ⟨r,[r,idOf 1 e.1,h],[r,idOf 1 e.2,h],?_,?_,
    path vl (network_parent_arcs he).1,path vr (network_parent_arcs he).2,?_⟩
  · simp [r]
  · simpa using separate
  · simpa [Finset.disjoint_singleton] using separate

/-- An acyclic rank on the input extends across subdivision and private twigs. -/
theorem padded_acyclic {D : Network} (hD : acyclic D.graph) : acyclic (padded D).graph := by
  obtain ⟨t, ht⟩ := hD
  let t' := fun v => let (tag,num) := Nat.unpair v
    if tag = 0 then 3 * t num else 3 * t (Nat.unpair num).1 + tag
  refine ⟨t', ?_⟩
  intro e he
  simp only [padded,mem_biUnion,mem_insert,mem_singleton] at he
  obtain ⟨f,hf,rfl | rfl | rfl⟩ := he <;>
    have inc := ht f hf <;>
    simp [t',idOf,pairId,Nat.unpair_pair]; omega

theorem network_reticulation_leaf_arc {G : Graph} {e : ℕ × ℕ} (he : e ∈ G.arcs) :
    (idOf 4 (pairId e),idOf 5 (pairId e)) ∈ (networkFrom G).graph.arcs := by
  simp only [networkFrom,mem_union,mem_biUnion,mem_insert,mem_singleton]
  exact Or.inr ⟨e,he,Or.inr (Or.inr rfl)⟩

theorem network_isolate_leaf_arc {G : Graph} {v : ℕ} (hv : v ∈ G.verts)
    (hi : ins G v ∪ outs G v = ∅) : (idOf 1 v,idOf 3 v) ∈ (networkFrom G).graph.arcs := by
  simp only [networkFrom,mem_union,mem_image,mem_filter]
  exact Or.inl (Or.inr ⟨v,⟨hv,hi⟩,rfl⟩)

theorem incident_cases {A : Finset (ℕ × ℕ)} {v : ℕ} (hv : v ∈ incident A) :
    (∃ w, (v,w) ∈ A) ∨ ∃ w, (w,v) ∈ A := by
  unfold incident at hv
  rcases mem_union.mp hv with h | h
  · obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp h
    exact Or.inl ⟨b,hab⟩
  · obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp h
    exact Or.inr ⟨a,hab⟩

/-- The explicit root is the unique source and the private vertices are exactly the sinks. -/
theorem network_rooted (G : Graph) (validG : valid G) (vertices : G.verts.Nonempty) :
    rooted (networkFrom G) := by
  let N := networkFrom G
  have noIn {a b : ℕ} (h : (a,b) ∈ N.graph.arcs) : ins N.graph b ≠ ∅ :=
    (show (ins N.graph b).Nonempty from ⟨a,mem_ins_iff.mpr h⟩).ne_empty
  have noOut {a b : ℕ} (h : (a,b) ∈ N.graph.arcs) : outs N.graph a ≠ ∅ :=
    (show (outs N.graph a).Nonempty from ⟨b,mem_outs_iff.mpr h⟩).ne_empty
  refine ⟨network_graph_valid G,network_acyclic G,?_,?_⟩
  · ext v
    simp only [mem_filter,mem_singleton]
    constructor
    · rintro ⟨hv,hi⟩
      rcases incident_cases hv with ⟨w,hw⟩ | ⟨w,hw⟩
      · rcases network_arc_cases hw with (⟨j,hj,h | h⟩ | ⟨j,hj,_,h⟩) | ⟨e,he,h | h | h⟩ <;> cases h
        · rfl
        · exact (noIn (network_root_arc hj) hi).elim
        · exact (noIn (network_root_arc hj) hi).elim
        · exact (noIn (network_root_arc (validG e he).1) hi).elim
        · exact (noIn (network_root_arc (validG e he).2.1) hi).elim
        · exact (noIn (network_parent_arcs he).1 hi).elim
      · exact (noIn hw hi).elim
    · intro eq
      have r : N.root = idOf 0 0 := rfl
      rw [eq,r]
      obtain ⟨w,hw⟩ := vertices
      exact ⟨incident_fst (network_root_arc hw),network_root_indegree G⟩
  · ext v
    have leafCases : v ∈ N.leaves ↔ (∃ i ∈ G.verts, idOf 2 i = v) ∨
        (∃ i ∈ G.verts, ins G i ∪ outs G i = ∅ ∧ idOf 3 i = v) ∨
        (∃ e ∈ G.arcs, idOf 5 (pairId e) = v) := by
      change v ∈ (networkFrom G).leaves ↔ _
      simp only [networkFrom,mem_union,mem_image,mem_filter,and_assoc,or_assoc]
    simp only [mem_filter]
    constructor
    · rintro ⟨hv,ho⟩
      rcases incident_cases hv with ⟨w,hw⟩ | ⟨w,hw⟩
      · exact (noOut hw ho).elim
      · rw [leafCases]
        rcases network_arc_cases hw with (⟨i,hi,h | h⟩ | ⟨i,hi,iso,h⟩) | ⟨e,he,h | h | h⟩ <;> cases h
        · exact (noOut (network_leaf_arc hi) ho).elim
        · exact Or.inl ⟨i,hi,rfl⟩
        · exact Or.inr (Or.inl ⟨i,hi,iso,rfl⟩)
        · exact (noOut (network_reticulation_leaf_arc he) ho).elim
        · exact (noOut (network_reticulation_leaf_arc he) ho).elim
        · exact Or.inr (Or.inr ⟨e,he,rfl⟩)
    · intro hl
      rcases leafCases.mp hl with ⟨i,hi,rfl⟩ | ⟨i,hi,iso,rfl⟩ | ⟨e,he,rfl⟩
      · refine ⟨incident_snd (network_leaf_arc hi),?_⟩
        ext w
        simp only [mem_outs_iff,notMem_empty,iff_false]
        intro hh
        rcases network_arc_cases hh with (⟨j,_,h | h⟩ | ⟨j,_,_,h⟩) | ⟨e,_,h | h | h⟩ <;>
          simp [Prod.mk.injEq,id_eq] at h
      · refine ⟨incident_snd (network_isolate_leaf_arc hi iso),?_⟩
        ext w
        simp only [mem_outs_iff,notMem_empty,iff_false]
        intro hh
        rcases network_arc_cases hh with (⟨j,_,h | h⟩ | ⟨j,_,_,h⟩) | ⟨e,_,h | h | h⟩ <;>
          simp [Prod.mk.injEq,id_eq] at h
      · refine ⟨incident_snd (network_reticulation_leaf_arc he),?_⟩
        ext w
        simp only [mem_outs_iff,notMem_empty,iff_false]
        intro hh
        rcases network_arc_cases hh with (⟨j,_,h | h⟩ | ⟨j,_,_,h⟩) | ⟨f,_,h | h | h⟩ <;>
          simp [Prod.mk.injEq,id_eq] at h

/-- Choosing one parent per nonroot preserves all leaves in a tree-child network. -/
theorem treechild_support (N : Network) (root : rooted N)
    (treeChild : ∀ v ∈ N.graph.verts, (outs N.graph v).Nonempty →
      ∃ w ∈ outs N.graph v, (ins N.graph w).card = 1) : treeBased N := by
  classical
  obtain ⟨validN,acyclicN,sources,sinks⟩ := root
  let parent := fun v => if h : (ins N.graph v).Nonempty then h.choose else v
  let A := N.graph.arcs.filter (fun e => e.1 = parent e.2)
  let T : Graph := ⟨N.graph.verts,A⟩
  have source (v : ℕ) (hv : v ∈ N.graph.verts) : ins N.graph v = ∅ ↔ v = N.root := by
    have he : v ∈ N.graph.verts.filter (fun v => ins N.graph v = ∅) ↔ v = N.root := by
      rw [sources,mem_singleton]
    simpa [hv] using he
  have pick {v : ℕ} (hv : (ins N.graph v).Nonempty) : parent v ∈ ins N.graph v := by
    simp only [parent,dite_eq_left hv]
    exact hv.choose_spec
  have takes {e : ℕ × ℕ} (he : e ∈ N.graph.arcs) (hp : e.1 = parent e.2) : e ∈ A :=
    mem_filter.mpr ⟨he,hp⟩
  have subset : A ⊆ N.graph.arcs := filter_subset _ _
  have indegree {v : ℕ} (hv : (ins N.graph v).Nonempty) : ins T v = {parent v} := by
    ext a
    simp only [mem_ins_iff, mem_singleton]
    constructor
    · intro ha
      exact (mem_filter.mp ha).2
    · intro ha
      subst a
      exact takes (mem_ins_iff.mp (pick hv)) rfl
  have empty_source (v : ℕ) (hv : v ∈ N.graph.verts) : ins T v = ∅ ↔ v = N.root := by
    constructor
    · intro z
      by_contra h
      have ne := Finset.nonempty_iff_ne_empty.mpr (mt (source v hv).mp h)
      rw [indegree ne] at z
      exact singleton_ne_empty _ z
    · intro h
      have hn := (source v hv).mpr h
      rw [eq_empty_iff_forall_notMem]
      intro a ha
      have hh := mem_ins_iff.mpr (subset (mem_ins_iff.mp ha))
      simp [hn] at hh
  have empty_sink (v : ℕ) (hv : v ∈ N.graph.verts) : outs T v = ∅ ↔ outs N.graph v = ∅ := by
    constructor
    · intro ht
      by_contra hn
      obtain ⟨w,hw,degree⟩ := treeChild v hv (nonempty_iff_ne_empty.mpr hn)
      have arc : (v,w) ∈ N.graph.arcs := mem_outs_iff.mp hw
      have present := mem_ins_iff.mpr arc
      obtain ⟨a,ha⟩ := card_eq_one.mp degree
      have chosen := pick ⟨v,present⟩
      rw [ha,mem_singleton] at present chosen
      have child : w ∈ outs T v := mem_outs_iff.mpr (takes arc (present.trans chosen.symm))
      simp [ht] at child
    · intro hn
      rw [eq_empty_iff_forall_notMem]
      intro a ha
      have hh := mem_outs_iff.mpr (subset (mem_outs_iff.mp ha))
      simp [hn] at hh
  refine ⟨A,subset,⟨?_,?_,?_,?_⟩,?_⟩
  · exact fun e he => validN e (subset he)
  · obtain ⟨t,ht⟩ := acyclicN
    exact ⟨t,fun e he => ht e (subset he)⟩
  · ext v
    simp only [mem_filter, mem_singleton]
    exact ⟨fun h => (empty_source v h.1).mp h.2, fun h => by
      have belongs : N.root ∈ N.graph.verts.filter (fun w => ins N.graph w = ∅) := by simp [sources]
      have hv : v ∈ N.graph.verts := h.symm ▸ (mem_filter.mp belongs).1
      exact ⟨hv,(empty_source v hv).mpr h⟩⟩
  · rw [← sinks]
    ext v
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1,(empty_sink v h.1).mp h.2⟩, fun h => ⟨h.1,(empty_sink v h.1).mpr h.2⟩⟩
  · intro v hv h
    have ne := Finset.nonempty_iff_ne_empty.mpr (mt (source v hv).mp h)
    change (ins T v).card = 1
    simp [indegree ne]

/-- The graph-indexed family is rooted, normal, temporal, tree-based and galled. -/
theorem family_classes {G : Graph} (hg : undirected G) (hm : 2 ≤ G.verts.card) :
    let N := networkFrom G
    rooted N ∧ normal N ∧ temporal N ∧ treeBased N ∧ galled N := by
  have rootedN := network_rooted G hg.1 (card_pos.mp (by omega))
  have normalN := network_normal G hg.1
  exact ⟨rootedN,normalN,network_temporal G hg.1,treechild_support (networkFrom G) rootedN normalN.1,
    network_galled G hg.1⟩

end GalledPlanarity
