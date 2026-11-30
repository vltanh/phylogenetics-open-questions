import BlockParsimony.Defs

namespace BlockParsimony
variable {V E B C : Type*} [DecidableEq E] [DecidableEq B] [DecidableEq C]
variable {N : Incidence V E} {S T : Finset E} {label : E → B}

namespace Walk

/-- Take a simple suffix starting at a vertex on a path. -/
theorem simple_suffix {u v z : V} (p : Walk N u v) (hp : p.IsPath)
    (hz : z ∈ p.vertices) :
    ∃ q : Walk N z v, q.IsPath ∧ q.edges ⊆ p.edges := by
  induction p with
  | nil u =>
      have heq : z = u := by simpa [vertices] using hz
      subst z
      exact ⟨.nil u, by simp [IsPath, vertices], by simp [edges]⟩
  | @cons u v w e hj p ih =>
      have hh : u ∉ p.vertices ∧ p.vertices.Nodup := by
        simpa [IsPath, vertices] using hp
      by_cases heq : z = u
      · subst z
        exact ⟨.cons e hj p, hp, Finset.Subset.refl _⟩
      · have htail : z ∈ p.vertices := by simpa [vertices, heq] using hz
        obtain ⟨q, hq, hsub⟩ := ih hh.2 htail
        refine ⟨q, hq, ?_⟩
        intro f hf
        exact Finset.mem_insert_of_mem (hsub hf)

/-- Finite loop erasure, preserving the two endpoints and using no new edge. -/
theorem exists_path {u v : V} (p : Walk N u v) :
    ∃ q : Walk N u v, q.IsPath ∧ q.edges ⊆ p.edges := by
  induction p with
  | nil u => exact ⟨.nil u, by simp [IsPath, vertices], Finset.Subset.refl _⟩
  | @cons u v w e hj p ih =>
      obtain ⟨q, hq, hsub⟩ := ih
      by_cases hu : u ∈ q.vertices
      · obtain ⟨r, hr, hrs⟩ := simple_suffix q hq hu
        refine ⟨r, hr, ?_⟩
        intro f hf
        exact Finset.mem_insert_of_mem (hsub (hrs hf))
      · refine ⟨.cons e hj q, ?_, ?_⟩
        · simpa [IsPath, vertices] using And.intro hu hq
        · intro f hf
          rcases Finset.mem_insert.mp hf with hfe | hfq
          · exact Finset.mem_insert.mpr (Or.inl hfe)
          · exact Finset.mem_insert_of_mem (hsub hfq)

def append {u v w : V} : Walk N u v → Walk N v w → Walk N u w
  | .nil _, q => q
  | .cons e h p, q => .cons e h (append p q)

@[simp] theorem edges_append {u v w : V} (p : Walk N u v) (q : Walk N v w) :
    (p.append q).edges = p.edges ∪ q.edges := by
  induction p with
  | nil => simp [append, edges]
  | cons e h p ih => simp [append, edges, ih, Finset.insert_union]

def reverse {u v : V} : Walk N u v → Walk N v u
  | .nil u => .nil u
  | .cons e h p => (reverse p).append
      (.cons e (h.elim Or.inr Or.inl) (.nil _))

@[simp] theorem edges_reverse {u v : V} (p : Walk N u v) :
    p.reverse.edges = p.edges := by
  induction p with
  | nil => rfl
  | cons e h p ih => simp [reverse, edges, ih, Finset.union_comm]

end Walk

/-- Connectivity may be established by giving one walk to a common root. -/
theorem spans_of_root_walks (root : V) (path : ∀ v, Walk N v root)
    (hpath : ∀ v, (path v).edges ⊆ S) : Spans N S := by
  intro u v
  refine ⟨(path u).append (path v).reverse, ?_⟩
  rw [Walk.edges_append, Walk.edges_reverse]
  exact Finset.union_subset (hpath u) (hpath v)

/-- A walk with no changing edge has equal endpoint states. -/
theorem walk_equal_of_unchanged {u v : V} (p : Walk N u v) (x : V → C)
    (h : ∀ e ∈ p.edges, x (N.tail e) = x (N.head e)) : x u = x v := by
  induction p with
  | nil u => rfl
  | @cons u v w e hj p ih =>
      have he : x (N.tail e) = x (N.head e) := h e (by simp [Walk.edges])
      have hp : x v = x w := ih (fun f hf => h f (by simp [Walk.edges, hf]))
      rcases hj with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have h' : x u = x v := by simpa [ha, hb] using he
        exact h'.trans hp
      · have h' : x u = x v := by simpa [ha, hb] using he.symm
        exact h'.trans hp

/-- The fundamental-cycle argument: a spanning connected edge set connects
both endpoints of each graph edge inside that edge's own cycle piece. -/
theorem edge_connected_in_piece (hspan : Spans N S)
    (hcycle : CycleRespecting N label) (e : E) :
    ∃ p : Walk N (N.tail e) (N.head e), p.edges ⊆ piece S label (label e) := by
  classical
  by_cases he : e ∈ S
  · refine ⟨Walk.cons e (Or.inl ⟨rfl, rfl⟩) (Walk.nil (N.head e)), ?_⟩
    intro f hf
    have hfe : f = e := by simpa [Walk.edges] using hf
    subst f
    simpa [piece] using he
  · obtain ⟨p₀, hp₀⟩ := hspan (N.tail e) (N.head e)
    obtain ⟨p, hp, hpp⟩ := p₀.exists_path
    have hps : p.edges ⊆ S := hpp.trans hp₀
    refine ⟨p, ?_⟩
    have havoid : e ∉ p.edges := fun h => he (hps h)
    intro f hf
    exact Finset.mem_filter.mpr ⟨hps hf, hcycle e p hp havoid f hf⟩

/-- Replace every edge of a walk inside one piece by a reference-subgraph
walk in that same piece.  This is the explicit spanning-block restriction
lemma; acyclicity is inherited whenever the reference graph is a tree. -/
theorem lift_piece_walk (hspan : Spans N S) (hcycle : CycleRespecting N label)
    {u v : V} (p : Walk N u v) (b : B)
    (hp : ∀ e ∈ p.edges, label e = b) :
    ∃ q : Walk N u v, q.edges ⊆ piece S label b := by
  induction p with
  | nil u => exact ⟨.nil u, by simp [Walk.edges]⟩
  | @cons u v w e hj p ih =>
      have he : label e = b := hp e (by simp [Walk.edges])
      obtain ⟨q, hq⟩ := ih (fun f hf => hp f (by simp [Walk.edges, hf]))
      obtain ⟨r, hr⟩ := edge_connected_in_piece hspan hcycle e
      rw [he] at hr
      rcases hj with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · cases ha
        cases hb
        refine ⟨r.append q, ?_⟩
        rw [Walk.edges_append]
        exact Finset.union_subset hr hq
      · cases ha
        cases hb
        refine ⟨r.reverse.append q, ?_⟩
        rw [Walk.edges_append, Walk.edges_reverse]
        exact Finset.union_subset hr hq

/-- Every changing graph edge forces a changing reference edge in its piece.
This proves that inactive pieces stay inactive for every target subgraph. -/
theorem changed_piece_nonempty (hspan : Spans N S)
    (hcycle : CycleRespecting N label) (x : V → C) (e : E)
    (he : x (N.tail e) ≠ x (N.head e)) :
    (changes N (piece S label (label e)) x).Nonempty := by
  classical
  obtain ⟨p, hp⟩ := edge_connected_in_piece hspan hcycle e
  by_contra hnone
  apply he
  apply walk_equal_of_unchanged p x
  intro f hf
  by_contra hchange
  exact hnone ⟨f, Finset.mem_filter.mpr ⟨hp hf, hchange⟩⟩

/-- A zero reference score on one piece forces zero score there on any target. -/
theorem zero_piece_transfer (hspan : Spans N S)
    (hcycle : CycleRespecting N label) (x : V → C) (b : B)
    (hzero : localScore N S label b x = 0) : localScore N T label b x = 0 := by
  classical
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_not_mem.mpr
  intro e he
  obtain ⟨heT, hchange⟩ := Finset.mem_filter.mp he
  obtain ⟨_, hb⟩ := Finset.mem_filter.mp heT
  have hpos := Finset.card_pos.mpr (changed_piece_nonempty hspan hcycle x e hchange)
  have hz : (changes N (piece S label (label e)) x).card = 0 := by
    simpa [localScore, score, hb] using hzero
  omega

end BlockParsimony
