import MSTCertificates.Routes

namespace MSTCertificates

variable {α : Type*} [DecidableEq α] {d : α → α → ℝ}

/-- Construct a closed traversal, rather than assuming a traversal certificate. -/
theorem Tree.closed_walk (hd : DistanceLaw d) (t : Tree α) :
    ∃ p : Route t.root t.root, t.nodes ⊆ p.nodes ∧ p.cost d = 2 * t.cost d := by
  induction t with
  | tip a =>
      exact ⟨Route.nil a, by simp [Tree.nodes, Route.nodes], by simp [Route.cost, Tree.cost]⟩
  | graft t u ih₁ ih₂ =>
      rcases ih₁ with ⟨p, hp, hc⟩
      rcases ih₂ with ⟨q, hq, he⟩
      let r := ((p.append (Route.edge t.root u.root)).append q).append
        (Route.edge u.root t.root)
      refine ⟨r, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_union.mp hx with hx | hx
        · simp only [r, Route.append_nodes, Finset.mem_union]
          exact Or.inl (Or.inl (Or.inl (hp hx)))
        · simp only [r, Route.append_nodes, Finset.mem_union]
          exact Or.inl (Or.inr (hq hx))
      · simp only [r, Route.append_cost, Route.edge_cost, hc, he, Tree.cost]
        rw [hd.symm u.root t.root]
        ring

theorem Tree.excursion (hd : DistanceLaw d) (t : Tree α) (a : α) :
    ∃ p : Route a a, t.nodes ⊆ p.nodes ∧
      p.cost d = 2 * (t.cost d + d a t.root) := by
  rcases t.closed_walk hd with ⟨q, hq, hc⟩
  let p := ((Route.edge a t.root).append q).append (Route.edge t.root a)
  refine ⟨p, ?_, ?_⟩
  · intro x hx
    simp only [p, Route.append_nodes, Finset.mem_union]
    exact Or.inl (Or.inr (hq hx))
  · simp only [p, Route.append_cost, Route.edge_cost, hc]
    rw [hd.symm t.root a]
    ring

theorem Tree.open_from_root (hd : DistanceLaw d) (t : Tree α) :
    ∀ z ∈ t.nodes, ∃ p : Route t.root z, t.nodes ⊆ p.nodes ∧
      p.cost d ≤ 2 * t.cost d - d t.root z := by
  induction t with
  | tip a =>
      intro z hz
      have he : z = a := by simpa [Tree.nodes] using hz
      subst z
      exact ⟨Route.nil a, by simp [Tree.nodes, Route.nodes], by simp [Tree.cost, Route.cost, hd.self, Tree.root]⟩
  | graft t u ih₁ ih₂ =>
      intro z hz
      rcases Finset.mem_union.mp hz with hz | hz
      · rcases ih₁ z hz with ⟨p, hp, hc⟩
        rcases u.excursion hd t.root with ⟨q, hq, he⟩
        refine ⟨q.append p, ?_, ?_⟩
        · intro x hx
          rw [Route.append_nodes]
          rcases Finset.mem_union.mp hx with hx | hx
          · exact Finset.mem_union_right _ (hp hx)
          · exact Finset.mem_union_left _ (hq hx)
        · simp only [Route.append_cost, he, Tree.cost, Tree.root]
          linarith
      · rcases ih₂ z hz with ⟨q, hq, he⟩
        rcases t.closed_walk hd with ⟨p, hp, hc⟩
        let r := (p.append (Route.edge t.root u.root)).append q
        refine ⟨r, ?_, ?_⟩
        · intro x hx
          rcases Finset.mem_union.mp hx with hx | hx
          · simp only [r, Route.append_nodes, Finset.mem_union]
            exact Or.inl (Or.inl (hp hx))
          · simp only [r, Route.append_nodes, Finset.mem_union]
            exact Or.inr (hq hx)
        · have ht := hd.triangle t.root u.root z
          simp only [r, Route.append_cost, Route.edge_cost, hc, Tree.cost, Tree.root]
          linarith

theorem Tree.cross_walk (hd : DistanceLaw d) (t u : Tree α)
    (a b : α) (ha : a ∈ t.nodes) (hb : b ∈ u.nodes) :
    ∃ p : Route a b, t.nodes ∪ u.nodes ⊆ p.nodes ∧
      p.cost d ≤ 2 * (t.cost d + u.cost d + d t.root u.root) - d a b := by
  rcases t.open_from_root hd a ha with ⟨p, hp, hc⟩
  rcases u.open_from_root hd b hb with ⟨q, hq, he⟩
  let r := (p.reverse.append (Route.edge t.root u.root)).append q
  refine ⟨r, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · simp only [r, Route.append_nodes, Route.reverse_nodes, Finset.mem_union]
      exact Or.inl (Or.inl (hp hx))
    · simp only [r, Route.append_nodes, Finset.mem_union]
      exact Or.inr (hq hx)
  · have ht₁ := hd.triangle a t.root b
    have ht₂ := hd.triangle t.root u.root b
    rw [hd.symm a t.root] at ht₁
    simp only [r, Route.append_cost, Route.reverse_cost hd, Route.edge_cost]
    linarith

/-- Paper Theorem 1: a covering walk between any two vertices of an arbitrary
labelled finite tree. Repeated labels and zero-cost edges are allowed. -/
theorem Tree.open_walk (hd : DistanceLaw d) (t : Tree α) :
    ∀ a ∈ t.nodes, ∀ b ∈ t.nodes, ∃ p : Route a b,
      t.nodes ⊆ p.nodes ∧ p.cost d ≤ 2 * t.cost d - d a b := by
  induction t with
  | tip x =>
      intro a ha b hb
      have ha' : a = x := by simpa [Tree.nodes] using ha
      have hb' : b = x := by simpa [Tree.nodes] using hb
      subst a; subst b
      exact ⟨Route.nil x, by simp [Tree.nodes, Route.nodes], by simp [Tree.cost, Route.cost, hd.self]⟩
  | graft t u ih₁ ih₂ =>
      intro a ha b hb
      rcases Finset.mem_union.mp ha with ha | ha
      · rcases Finset.mem_union.mp hb with hb | hb
        · rcases ih₁ a ha b hb with ⟨p, hp, hc⟩
          rcases u.excursion hd t.root with ⟨q, hq, he⟩
          rcases p.insert_loop (hp t.root_mem) q with ⟨r, hn, hr⟩
          refine ⟨r, ?_, ?_⟩
          · intro x hx
            rw [hn]
            rcases Finset.mem_union.mp hx with hx | hx
            · exact Finset.mem_union_left _ (hp hx)
            · exact Finset.mem_union_right _ (hq hx)
          · rw [hr, he]
            simp only [Tree.cost]
            linarith
        · simpa only [Tree.nodes, Tree.cost] using t.cross_walk hd u a b ha hb
      · rcases Finset.mem_union.mp hb with hb | hb
        · rcases u.cross_walk hd t a b ha hb with ⟨p, hp, hc⟩
          refine ⟨p, ?_, ?_⟩
          · simpa only [Tree.nodes, Finset.union_comm] using hp
          · simpa only [Tree.cost, hd.symm u.root t.root, add_comm (u.cost d) (t.cost d)] using hc
        · rcases ih₂ a ha b hb with ⟨p, hp, hc⟩
          rcases t.excursion hd u.root with ⟨q, hq, he⟩
          rcases p.insert_loop (hp u.root_mem) q with ⟨r, hn, hr⟩
          refine ⟨r, ?_, ?_⟩
          · intro x hx
            rw [hn]
            rcases Finset.mem_union.mp hx with hx | hx
            · exact Finset.mem_union_right _ (hq hx)
            · exact Finset.mem_union_left _ (hp hx)
          · rw [hr, he, hd.symm u.root t.root]
            simp only [Tree.cost]
            linarith

end MSTCertificates
