import MSTCertificates.Defs

namespace MSTCertificates

variable {α : Type*} [DecidableEq α] {d : α → α → ℝ}

@[simp] theorem Tree.root_mem (t : Tree α) : t.root ∈ t.nodes := by
  induction t with
  | tip a => simp [Tree.root, Tree.nodes]
  | graft t u ih _ => exact Finset.mem_union_left _ ih

theorem Tree.cost_nonneg (hd : DistanceLaw d) (t : Tree α) : 0 ≤ t.cost d := by
  induction t with
  | tip a => simp [Tree.cost]
  | graft t u ih₁ ih₂ =>
      exact add_nonneg (add_nonneg ih₁ ih₂) (hd.nonneg _ _)

@[simp] theorem Route.start_mem {a b : α} (p : Route a b) : a ∈ p.nodes := by
  cases p <;> simp [Route.nodes]

@[simp] theorem Route.end_mem {a b : α} (p : Route a b) : b ∈ p.nodes := by
  induction p with
  | nil a => simp [Route.nodes]
  | step p ih => exact Finset.mem_insert_of_mem ih

@[simp] theorem Route.append_cost {a b c : α} (p : Route a b) (q : Route b c) :
    (p.append q).cost d = p.cost d + q.cost d := by
  induction p with
  | nil a => simp [Route.append, Route.cost]
  | step p ih => simp [Route.append, Route.cost, ih, add_assoc]

@[simp] theorem Route.append_nodes {a b c : α} (p : Route a b) (q : Route b c) :
    (p.append q).nodes = p.nodes ∪ q.nodes := by
  induction p with
  | nil a => simp [Route.append, Route.nodes]
  | step p ih =>
      ext x
      simp [Route.append, Route.nodes, ih, or_assoc]

@[simp] theorem Route.edge_cost (a b : α) : (Route.edge a b).cost d = d a b := by
  simp [Route.edge, Route.cost]

@[simp] theorem Route.edge_nodes (a b : α) : (Route.edge a b).nodes = {a, b} := by
  rfl

@[simp] theorem Route.reverse_cost (hd : DistanceLaw d) {a b : α} (p : Route a b) :
    p.reverse.cost d = p.cost d := by
  induction p with
  | nil a => rfl
  | @step a b c p ih =>
      simp [Route.reverse, Route.cost, ih, hd.symm b a, add_comm]

@[simp] theorem Route.reverse_nodes {a b : α} (p : Route a b) :
    p.reverse.nodes = p.nodes := by
  induction p with
  | nil a => rfl
  | @step a b c p ih =>
      have hb := p.start_mem
      ext x
      simp only [Route.reverse, Route.append_nodes, ih, Route.edge_nodes,
        Route.nodes, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (h | h | h)
        · exact Or.inr h
        · subst x; exact Or.inr hb
        · exact Or.inl h
      · rintro (h | h)
        · exact Or.inr (Or.inr h)
        · exact Or.inl h

@[simp] theorem Route.asTree_root {a b : α} (p : Route a b) : p.asTree.root = a := by
  cases p <;> rfl

@[simp] theorem Route.asTree_nodes {a b : α} (p : Route a b) : p.asTree.nodes = p.nodes := by
  induction p with
  | nil a => rfl
  | step p ih =>
      simp [Route.asTree, Tree.nodes, Route.nodes, ih]

@[simp] theorem Route.asTree_cost {a b : α} (p : Route a b) :
    p.asTree.cost d = p.cost d := by
  induction p with
  | nil a => rfl
  | step p ih =>
      simp [Route.asTree, Tree.cost, Tree.root, Route.cost, ih, add_comm]

/-- Insert a genuine closed walk at a vertex encountered by another walk. -/
theorem Route.insert_loop {a b v : α} (p : Route a b) (hv : v ∈ p.nodes)
    (q : Route v v) : ∃ r : Route a b,
      r.nodes = p.nodes ∪ q.nodes ∧ r.cost d = p.cost d + q.cost d := by
  revert hv q
  induction p with
  | nil a =>
      intro hv q
      have he : v = a := by simpa [Route.nodes] using hv
      subst v
      exact ⟨q, by simp [Route.nodes], by simp [Route.cost]⟩
  | @step a b c p ih =>
      intro hv q
      rcases Finset.mem_insert.mp hv with he | hv'
      · subst v
        refine ⟨q.append (Route.step p), ?_, ?_⟩
        · rw [Route.append_nodes, Finset.union_comm]
        · rw [Route.append_cost, add_comm]
      · rcases ih hv' q with ⟨r, hn, hc⟩
        refine ⟨Route.step r, ?_, ?_⟩
        · ext z
          simp [Route.nodes, hn, or_assoc]
        · simp [Route.cost, hc, add_assoc]

/-- Shortcut all nonterminal vertices. This proof constructs the new walk and
uses the triangle inequality at each removed vertex. -/
theorem Route.shortcut_aux (hd : DistanceLaw d) {x y : α} (p : Route x y)
    (S : Finset α) (hy : y ∈ S) :
    ∀ a : α, a ∈ S → ∃ q : Route a y,
      q.nodes = insert a (p.nodes ∩ S) ∧ q.cost d ≤ d a x + p.cost d := by
  induction p with
  | nil x =>
      intro a ha
      refine ⟨Route.edge a x, ?_, ?_⟩
      · ext z
        simp [Route.nodes, hy]
      · simp [Route.cost]
  | @step x z y p ih =>
      intro a ha
      by_cases hx : x ∈ S
      · rcases ih hy x hx with ⟨q, hn, hc⟩
        refine ⟨(Route.edge a x).append q, ?_, ?_⟩
        · ext v
          simp only [Route.append_nodes, Route.edge_nodes, hn, Route.nodes,
            Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_inter]
          aesop
        · simpa [Route.cost, add_assoc] using add_le_add_right hc (d a x)
      · rcases ih hy a ha with ⟨q, hn, hc⟩
        refine ⟨q, ?_, ?_⟩
        · ext v
          simp only [hn, Route.nodes, Finset.mem_insert, Finset.mem_inter]
          aesop
        · have ht := hd.triangle a x z
          simp only [Route.cost]
          linarith

theorem Route.shortcut (hd : DistanceLaw d) {a b : α} (p : Route a b)
    (S : Finset α) (ha : a ∈ S) (hb : b ∈ S) (hS : S ⊆ p.nodes) :
    ∃ q : Route a b, q.nodes = S ∧ q.cost d ≤ p.cost d := by
  rcases p.shortcut_aux hd S hb a ha with ⟨q, hn, hc⟩
  refine ⟨q, ?_, ?_⟩
  · simpa [Finset.inter_eq_right.mpr hS, Finset.insert_eq_of_mem ha] using hn
  · simpa [hd.self] using hc

end MSTCertificates
