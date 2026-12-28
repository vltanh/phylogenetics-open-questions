import SwitchingPruning.Avoidance

namespace SwitchingPruning

variable {n m : ℕ} (G : CubicGraph n m)

theorem endpointSlot_spec (e : Fin m) (b : Bool) :
    G.port (endpoint G e b) (endpointSlot G e b) = e := by
  exact Classical.choose_spec ((G.incidence (endpoint G e b) e).mpr (by
    cases b <;> simp [endpoint]))

theorem port_arc (v : Fin n) (j : Fin 3) :
    Arc G (portParent v j) (.retic (G.port v j)) := by
  fin_cases j <;> simp [portParent, Arc]

theorem incidenceParent_arc (e : Fin m) (b : Bool) :
    Arc G (incidenceParent G e b) (.retic e) := by
  have h := port_arc G (endpoint G e b) (endpointSlot G e b)
  simpa only [endpointSlot_spec, incidenceParent] using h

theorem vertexTag_portParent (v : Fin n) (j : Fin 3) :
    vertexTag (portParent (m := m) v j) = some v := by
  unfold portParent
  split <;> rfl

theorem vertexTag_incidenceParent (e : Fin m) (b : Bool) :
    vertexTag (incidenceParent G e b) = some (endpoint G e b) :=
  vertexTag_portParent _ _

theorem incidenceParents_ne (e : Fin m) :
    incidenceParent G e false ≠ incidenceParent G e true := by
  intro h
  have he := congrArg vertexTag h
  simp only [vertexTag_incidenceParent, endpoint, Bool.false_eq_true, ↓reduceIte,
    Option.some.injEq] at he
  exact G.no_loop e he

theorem portParent_eq_incidenceParent (v : Fin n) (j : Fin 3) (e : Fin m) (b : Bool)
    (hj : G.port v j = e) (hv : endpoint G e b = v) :
    portParent v j = incidenceParent G e b := by
  have hslot : endpointSlot G e b = j := by
    apply G.port_injective v
    calc
      G.port v (endpointSlot G e b) = e := by simpa only [hv] using endpointSlot_spec G e b
      _ = G.port v j := hj.symm
  simp only [incidenceParent, hv, hslot]

theorem arc_retic_ports (u : Node n m) (e : Fin m) :
    Arc G u (.retic e) ↔ ∃ v j, u = portParent v j ∧ G.port v j = e := by
  constructor
  · cases u with
    | mark v => intro h; exact ⟨v, 0, by simp [portParent], h⟩
    | branch v =>
      rintro (h | h)
      · exact ⟨v, 1, by simp [portParent], h⟩
      · exact ⟨v, 2, by simp [portParent], h⟩
    | spine _ => simp [Arc]
    | retic _ => simp [Arc]
    | leaf _ => simp [Arc]
  · rintro ⟨v, j, rfl, h⟩
    simpa only [h] using port_arc G v j

theorem arc_retic_iff (u : Node n m) (e : Fin m) :
    Arc G u (.retic e) ↔
      u = incidenceParent G e false ∨ u = incidenceParent G e true := by
  constructor
  · intro h
    obtain ⟨v, j, rfl, hj⟩ := (arc_retic_ports G u e).mp h
    obtain hv | hv := (G.incidence v e).mp ⟨j, hj⟩
    · exact Or.inl (portParent_eq_incidenceParent G v j e false hj (by simpa [endpoint] using hv))
    · exact Or.inr (portParent_eq_incidenceParent G v j e true hj (by simpa [endpoint] using hv))
  · rintro (rfl | rfl) <;> exact incidenceParent_arc G e _

theorem no_arc_to_root (hn : 2 ≤ n) (u : Node n m) : ¬Arc G u (rootNode hn) := by
  cases u <;> simp [Arc, rootNode]

theorem arc_mark_parent (hn : 2 ≤ n) (u : Node n m) (v : Fin n) :
    Arc G u (.mark v) ↔ u = .spine (spineParent hn v) := by
  cases u with
  | spine i =>
    simp only [Arc, Node.spine.injEq]
    constructor
    · intro h
      apply Fin.ext
      dsimp [spineParent]
      have hi := i.isLt
      have hv := v.isLt
      omega
    · intro h
      subst i
      dsimp [spineParent]
      have hv := v.isLt
      omega
  | mark _ => simp [Arc]
  | branch _ => simp [Arc]
  | retic _ => simp [Arc]
  | leaf _ => simp [Arc]

theorem arc_branch_parent (u : Node n m) (v : Fin n) :
    Arc G u (.branch v) ↔ u = .mark v := by
  cases u <;> simp [Arc]

theorem arc_leaf_parent (u : Node n m) (e : Fin m) :
    Arc G u (.leaf e) ↔ u = .retic e := by
  cases u <;> simp [Arc]

theorem arc_spine_parent (u : Node n m) (i : Fin (n - 1)) (hi : 0 < i.val) :
    Arc G u (.spine i) ↔ u = .spine ⟨i.val - 1, by have := i.isLt; omega⟩ := by
  cases u with
  | spine j =>
    simp only [Arc, Node.spine.injEq, Fin.ext_iff]
    omega
  | mark _ => simp [Arc]
  | branch _ => simp [Arc]
  | retic _ => simp [Arc]
  | leaf _ => simp [Arc]

theorem spine_outdegree (hn : 2 ≤ n) (i : Fin (n - 1)) :
    (outNeighbors G (.spine i)).card = 2 := by
  classical
  have hi := i.isLt
  by_cases hlast : i.val + 2 = n
  · have hset : outNeighbors G (.spine i) =
        {.mark ⟨i.val, by omega⟩, .mark ⟨i.val + 1, by omega⟩} := by
      ext v
      cases v <;> simp [outNeighbors, Arc, Fin.ext_iff] <;> omega
    rw [hset]
    simp [Fin.ext_iff]
  · have hnext : i.val + 1 < n - 1 := by omega
    have hset : outNeighbors G (.spine i) =
        {.mark ⟨i.val, by omega⟩, .spine ⟨i.val + 1, hnext⟩} := by
      ext v
      cases v <;> simp [outNeighbors, Arc, Fin.ext_iff] <;> omega
    rw [hset]
    simp

/-- All source binary degree conditions are proved for the actual incidence graph. -/
theorem constructed_binary (hn : 2 ≤ n) : BinaryShape G hn := by
  classical
  have hinRoot : inNeighbors G (rootNode hn) = ∅ := by
    ext u
    simp [inNeighbors, no_arc_to_root G hn u]
  refine ⟨by rw [hinRoot]; simp, spine_outdegree G hn _, ?_, ?_, ?_, ?_, ?_⟩
  · intro e
    have hin : inNeighbors G (.leaf e) = {.retic e} := by
      ext u; simp [inNeighbors, arc_leaf_parent]
    have hout : outNeighbors G (.leaf e) = ∅ := by
      apply Finset.ext
      intro u
      simp only [outNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
      cases u <;> simp [Arc]
    simp [hin, hout]
  · intro e
    have hin : inNeighbors G (.retic e) =
        {incidenceParent G e false, incidenceParent G e true} := by
      ext u; simp [inNeighbors, arc_retic_iff]
    have hout : outNeighbors G (.retic e) = {.leaf e} := by
      apply Finset.ext
      intro u
      simp only [outNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
      cases u <;> simp [Arc, eq_comm]
    simp [hin, hout, incidenceParents_ne]
  · intro v
    have hin : inNeighbors G (.mark v) = {.spine (spineParent hn v)} := by
      ext u; simp [inNeighbors, arc_mark_parent G hn]
    have hout : outNeighbors G (.mark v) = {.branch v, .retic (G.port v 0)} := by
      ext u; cases u <;> simp [outNeighbors, Arc, eq_comm]
    simp [hin, hout]
  · intro v
    have hin : inNeighbors G (.branch v) = {.mark v} := by
      ext u; simp [inNeighbors, arc_branch_parent]
    have hout : outNeighbors G (.branch v) = {.retic (G.port v 1), .retic (G.port v 2)} := by
      ext u; cases u <;> simp [outNeighbors, Arc, eq_comm]
    have hne : G.port v 1 ≠ G.port v 2 := by
      intro he; have := G.port_injective v he; norm_num at this
    simp [hin, hout, hne]
  · intro i hroot
    have hi : 0 < i.val := by
      by_contra h
      have he : i = ⟨0, by omega⟩ := by
        apply Fin.ext
        change i.val = 0
        omega
      exact hroot (by simp [rootNode, he])
    have hin : inNeighbors G (.spine i) =
        {.spine ⟨i.val - 1, by have := i.isLt; omega⟩} := by
      ext u; simp [inNeighbors, arc_spine_parent G u i hi]
    exact ⟨by rw [hin]; simp, spine_outdegree G hn i⟩

theorem arc_increases (u v : Node n m) (h : Arc G u v) : nodeRank u < nodeRank v := by
  cases u <;> cases v <;> simp_all [Arc, nodeRank] <;> omega

theorem incoming_unique_nonretic (hn : 2 ≤ n) (v : Node n m)
    (hv : v ≠ rootNode hn) (hr : ∀ e, v ≠ .retic e) : ∃! u, Arc G u v := by
  classical
  cases v with
  | spine i =>
    have hi : 0 < i.val := by
      by_contra h
      apply hv
      simp only [rootNode, Node.spine.injEq, Fin.ext_iff]
      omega
    exact ⟨.spine ⟨i.val - 1, by have := i.isLt; omega⟩,
      (arc_spine_parent G _ i hi).mpr rfl,
      fun u hu => (arc_spine_parent G u i hi).mp hu⟩
  | mark v => exact ⟨_, (arc_mark_parent G hn _ v).mpr rfl,
      fun u hu => (arc_mark_parent G hn u v).mp hu⟩
  | branch v => exact ⟨_, (arc_branch_parent G _ v).mpr rfl,
      fun u hu => (arc_branch_parent G u v).mp hu⟩
  | leaf e => exact ⟨_, (arc_leaf_parent G _ e).mpr rfl,
      fun u hu => (arc_leaf_parent G u e).mp hu⟩
  | retic e => exact False.elim (hr e rfl)

theorem tag_portParent (f : Fin m → Bool) (v : Fin n) (j : Fin 3) :
    tag G f (portParent v j) = some v := by
  unfold portParent
  split <;> rfl

theorem tag_incidenceParent (f : Fin m → Bool) (e : Fin m) (b : Bool) :
    tag G f (incidenceParent G e b) = some (endpoint G e b) :=
  tag_portParent G f _ _

theorem selected_retic_iff (f : Fin m → Bool) (u : Node n m) (e : Fin m) :
    SelectedArc G f u (.retic e) ↔ u = incidenceParent G e (f e) := by
  constructor
  · rintro ⟨hu, ht⟩
    obtain ⟨v, j, rfl, hj⟩ := (arc_retic_ports G u e).mp hu
    have hv : endpoint G e (f e) = v := by
      simpa only [tag_portParent, owner, Option.some.injEq] using ht.symm
    exact portParent_eq_incidenceParent G v j e (f e) hj hv
  · rintro rfl
    exact ⟨incidenceParent_arc G e _, by
      simpa only [owner] using tag_incidenceParent G f e (f e)⟩

theorem selected_nonretic_iff (f : Fin m → Bool) (u v : Node n m)
    (hr : ∀ e, v ≠ .retic e) : SelectedArc G f u v ↔ Arc G u v := by
  cases v <;> simp_all [SelectedArc]

theorem selected_is_switching (hn : 2 ≤ n) (f : Fin m → Bool) :
    IsSwitching G hn (SelectedArc G f) := by
  refine ⟨fun _ _ h => h.1, fun u h => no_arc_to_root G hn u h.1, ?_⟩
  intro v hv
  by_cases hr : ∃ e, v = .retic e
  · obtain ⟨e, rfl⟩ := hr
    exact ⟨incidenceParent G e (f e), (selected_retic_iff G f _ e).mpr rfl,
      fun u hu => (selected_retic_iff G f u e).mp hu⟩
  · have hnret : ∀ e, v ≠ .retic e := by simpa only [not_exists] using hr
    simpa only [selected_nonretic_iff G f _ v hnret] using incoming_unique_nonretic G hn v hv hnret

/-- The Boolean choices enumerate ALL switchings of the literal network. -/
theorem all_switchings (hn : 2 ≤ n) (E : Node n m → Node n m → Prop) :
    IsSwitching G hn E ↔ ∃ f : Fin m → Bool, E = SelectedArc G f := by
  classical
  constructor
  · intro hE
    let f : Fin m → Bool := fun e => decide (E (incidenceParent G e true) (.retic e))
    have picked : ∀ e, E (incidenceParent G e (f e)) (.retic e) := by
      intro e
      by_cases ht : E (incidenceParent G e true) (.retic e)
      · simpa [f, ht] using ht
      · obtain ⟨u, hu, _⟩ := hE.2.2 (.retic e) (by simp [rootNode])
        obtain he | he := (arc_retic_iff G u e).mp (hE.1 _ _ hu)
        · simpa [f, ht, he] using hu
        · exact False.elim (ht (he ▸ hu))
    refine ⟨f, ?_⟩
    funext u v
    apply propext
    by_cases hroot : v = rootNode hn
    · subst v
      exact iff_of_false (hE.2.1 u) (fun h => no_arc_to_root G hn u h.1)
    by_cases hr : ∃ e, v = .retic e
    · obtain ⟨e, rfl⟩ := hr
      rw [selected_retic_iff]
      constructor
      · intro hu
        obtain ⟨z, hz, huniq⟩ := hE.2.2 (.retic e) (by simp [rootNode])
        exact (huniq u hu).trans (huniq _ (picked e)).symm
      · rintro rfl
        exact picked e
    · have hnret : ∀ e, v ≠ .retic e := by simpa only [not_exists] using hr
      rw [selected_nonretic_iff G f u v hnret]
      constructor
      · exact hE.1 u v
      · intro hu
        obtain ⟨z, hz, huniq⟩ := incoming_unique_nonretic G hn v hroot hnret
        obtain ⟨w, hw, _⟩ := hE.2.2 v hroot
        have huw : u = w := (huniq u hu).trans (huniq w (hE.1 _ _ hw)).symm
        simpa only [huw] using hw
  · rintro ⟨f, rfl⟩
    exact selected_is_switching G hn f

theorem switching_root_connected (hn : 2 ≤ n) (E : Node n m → Node n m → Prop)
    (hE : IsSwitching G hn E) (v : Node n m) : Walk E (rootNode hn) v := by
  classical
  have h : ∀ k, ∀ v : Node n m, nodeRank v = k → Walk E (rootNode hn) v := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro v hv
      by_cases hr : v = rootNode hn
      · subst v; exact .nil _
      · obtain ⟨u, hu, _⟩ := hE.2.2 v hr
        have hlt : nodeRank u < k := by
          have := arc_increases G u v (hE.1 _ _ hu)
          omega
        exact (ih (nodeRank u) hlt u rfl).trans (.cons hu (.nil v))
  exact h (nodeRank v) v rfl

theorem constructed_root_connected (hn : 2 ≤ n) (v : Node n m) :
    Walk (Arc G) (rootNode hn) v := by
  exact (switching_root_connected G hn (SelectedArc G (fun _ => false))
    (selected_is_switching G hn _) v).mono (fun _ _ h => h.1)

/-- Every reticulation has its own taxon leaf child, proving visibility and
excluding reticulation stacks directly, without a network-class oracle. -/
theorem reticulation_leaf_child (e : Fin m) (u : Node n m) :
    Arc G (.retic e) u ↔ u = .leaf e := by
  cases u <;> simp [Arc, eq_comm]

end SwitchingPruning
