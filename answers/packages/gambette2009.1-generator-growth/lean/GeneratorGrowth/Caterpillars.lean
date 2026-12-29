module

public import GeneratorGrowth.Graphs

@[expose] public section
noncomputable section

namespace GeneratorGrowth
attribute [local instance] Classical.propDecidable
open Finset

def nodeEquiv (q : ℕ) : Node q ≃ Unit ⊕ ((Bool × Fin (q + 1)) ⊕ Fin (q + 2)) where
  toFun
    | .root => .inl ()
    | .stem side i => .inr (.inl (side, i))
    | .sink i => .inr (.inr i)
  invFun
    | .inl _ => .root
    | .inr (.inl (side, i)) => .stem side i
    | .inr (.inr i) => .sink i
  left_inv := by intro v; cases v <;> rfl
  right_inv := by
    intro x
    rcases x with u | x
    · cases u; rfl
    · rcases x with ⟨s, i⟩ | i <;> rfl

theorem node_card (q : ℕ) : Fintype.card (Node q) = 3 * q + 5 := by
  rw [Fintype.card_congr (nodeEquiv q)]
  simp
  omega

theorem sum_nodes {q : ℕ} (f : Node q → ℕ) :
    (∑ v, f v) = f .root + (∑ i, f (.stem false i)) +
      (∑ i, f (.stem true i)) + ∑ i, f (.sink i) := by
  have h := Equiv.sum_comp (nodeEquiv q).symm f
  simpa [nodeEquiv, Fintype.sum_sum_type, Fintype.sum_prod_type,
    add_assoc, add_comm, add_left_comm] using h.symm

theorem matching_edge_iff {q : ℕ} (π : Equiv.Perm (Fin (q + 2))) (u v : Node q) :
    Edge (matching π) u v ↔ MatchEdge π u v := by
  classical
  unfold Edge matching
  split <;> simp_all

private theorem matching_value {q : ℕ} (π : Equiv.Perm (Fin (q + 2))) (u v : Node q) :
    (matching π u v).val = if MatchEdge π u v then (1 : ℕ) else 0 := by
  classical
  unfold matching
  split <;> rfl

private theorem matching_value_of_edge {q : ℕ} (π : Equiv.Perm (Fin (q + 2)))
    (u v : Node q) {p : Prop} [Decidable p] (h : MatchEdge π u v = p) :
    (matching π u v).val = if p then (1 : ℕ) else 0 :=
  (matching_value π u v).trans (ite_cond_congr h)

theorem attach_small {q : ℕ} (i : Fin (q + 1)) :
    attach (⟨i.val, by have := i.isLt; omega⟩ : Fin (q + 2)) = i := by
  apply Fin.ext
  dsimp [attach]
  exact min_eq_left (by have := i.isLt; omega)

theorem attach_fibre {q : ℕ} (i : Fin (q + 1)) :
    (univ.filter (fun j : Fin (q + 2) => attach j = i)).card =
      if i.val < q then 1 else 2 := by
  classical
  by_cases hi : i.val < q
  · have he : univ.filter (fun j : Fin (q + 2) => attach j = i) =
        {⟨i.val, by omega⟩} := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff, attach]
      have := j.isLt
      omega
    simp [he, hi]
  · have hie : i.val = q := by have := i.isLt; omega
    have he : univ.filter (fun j : Fin (q + 2) => attach j = i) =
        {⟨q, by omega⟩, ⟨q + 1, by omega⟩} := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Fin.ext_iff, attach]
      have := j.isLt
      omega
    rw [he, ite_eq_right hi, card_pair]
    intro h
    have heq : q = q + 1 := congrArg Fin.val h
    omega

theorem predecessor_count {q : ℕ} (j : Fin (q + 1)) :
    (∑ i : Fin (q + 1), if j.val = i.val + 1 then 1 else 0) =
      if j.val = 0 then 0 else 1 := by
  classical
  by_cases hj : j.val = 0
  · simp [hj]
  · let p : Fin (q + 1) := ⟨j.val - 1, by have := j.isLt; omega⟩
    have he : ∀ i : Fin (q + 1), j.val = i.val + 1 ↔ i = p := by
      intro i
      simp only [Fin.ext_iff, p]
      omega
    simp [he, hj]

theorem successor_count {q : ℕ} (i : Fin (q + 1)) :
    (∑ j : Fin (q + 1), if j.val = i.val + 1 then 1 else 0) =
      if i.val < q then 1 else 0 := by
  classical
  by_cases hi : i.val < q
  · let j : Fin (q + 1) := ⟨i.val + 1, by omega⟩
    have he : ∀ x : Fin (q + 1), x.val = i.val + 1 ↔ x = j := by
      intro x
      simp only [Fin.ext_iff, j]
    simp [he, hi]
  · have he : ∀ x : Fin (q + 1), x.val ≠ i.val + 1 := by
      intro x
      have := x.isLt
      have := i.isLt
      omega
    simp [he, hi]

theorem matching_root_degrees {q : ℕ} (π : Equiv.Perm (Fin (q + 2))) :
    indegree (matching π) .root = 0 ∧ outdegree (matching π) .root = 2 := by
  classical
  constructor
  · simp [indegree, matching, MatchEdge]
  · rw [outdegree, sum_nodes]
    have hz (j : Fin (q + 1)) : j.val = 0 ↔ j = 0 :=
      ⟨fun h => Fin.ext (by simpa using h), fun h => by simp [h]⟩
    simp only [matching_value]
    simp [MatchEdge, hz, -sum_boole]

theorem matching_sink_degrees {q : ℕ} (π : Equiv.Perm (Fin (q + 2))) (j : Fin (q + 2)) :
    indegree (matching π) (.sink j) = 2 ∧ outdegree (matching π) (.sink j) = 0 := by
  classical
  constructor
  · rw [indegree, sum_nodes]
    have hleft (i : Fin (q + 1)) := matching_value_of_edge π (.stem false i) (.sink j)
      (p := i = attach j) rfl
    have hright (i : Fin (q + 1)) := matching_value_of_edge π (.stem true i) (.sink j)
      (p := i = attach (π j)) rfl
    simp only [hleft, hright, matching_value]
    simp [MatchEdge, -sum_boole]
  · simp [outdegree, matching, MatchEdge]

theorem matching_stem_degrees {q : ℕ} (π : Equiv.Perm (Fin (q + 2)))
    (side : Bool) (i : Fin (q + 1)) :
    indegree (matching π) (.stem side i) = 1 ∧
      outdegree (matching π) (.stem side i) = 2 := by
  classical
  have hperm : (∑ j : Fin (q + 2), if i = attach (π j) then (1 : ℕ) else 0) =
      ∑ j : Fin (q + 2), if i = attach j then (1 : ℕ) else 0 :=
    Equiv.sum_comp π (fun j => if i = attach j then (1 : ℕ) else 0)
  have hattach : (∑ j : Fin (q + 2), if i = attach j then (1 : ℕ) else 0) =
      if i.val < q then 1 else 2 := by
    calc
      _ = (∑ j : Fin (q + 2), if attach j = i then (1 : ℕ) else 0) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : i = attach j <;> simp [h, eq_comm]
      _ = (univ.filter (fun j : Fin (q + 2) => attach j = i)).card :=
        Finset.sum_boole _ _
      _ = _ := attach_fibre i
  constructor
  · rw [indegree, sum_nodes]
    simp only [matching_value]
    cases side <;>
      simp [MatchEdge, predecessor_count, -sum_boole] <;>
      split_ifs <;> simp
  · rw [outdegree, sum_nodes]
    cases side
    · have hleft (j : Fin (q + 2)) := matching_value_of_edge π (.stem false i) (.sink j)
        (p := i = attach j) rfl
      simp only [hleft, matching_value]
      simp [MatchEdge, successor_count, hattach, -sum_boole]
      split_ifs <;> norm_num
    · have hright (j : Fin (q + 2)) := matching_value_of_edge π (.stem true i) (.sink j)
        (p := i = attach (π j)) rfl
      simp only [hright, matching_value]
      simp [MatchEdge, successor_count, hperm, hattach, -sum_boole]
      split_ifs <;> norm_num

theorem matching_root_pattern {q : ℕ} (π : Equiv.Perm (Fin (q + 2))) :
    RootPattern (matching π) Node.root := by
  refine ⟨(matching_root_degrees π).1, (matching_root_degrees π).2, ?_⟩
  intro v hv
  cases v with
  | root => exact False.elim (hv rfl)
  | stem side i => exact Or.inl (matching_stem_degrees π side i)
  | sink j =>
    have h := matching_sink_degrees π j
    exact Or.inr (Or.inl ⟨h.1, by omega⟩)

theorem matching_ranked {q : ℕ} (π : Equiv.Perm (Fin (q + 2))) : Ranked (matching π) := by
  let rank : Node q → ℕ
    | .root => 0
    | .stem _ i => i.val + 1
    | .sink _ => q + 2
  refine ⟨rank, ?_⟩
  intro u v huv
  have he := (matching_edge_iff π u v).mp huv
  cases u <;> cases v <;> simp_all [MatchEdge, rank]
  omega

theorem matching_reticulations {q : ℕ} (π : Equiv.Perm (Fin (q + 2))) :
    (univ.filter (fun v => indegree (matching π) v = 2)).card = q + 2 := by
  classical
  have hs : univ.filter (fun v => indegree (matching π) v = 2) =
      (univ : Finset (Fin (q + 2))).image Node.sink := by
    ext v
    cases v with
    | root => simp [matching_root_degrees]
    | stem side i => simp [(matching_stem_degrees π side i).1]
    | sink j => simp [(matching_sink_degrees π j).1]
  rw [hs, card_image_of_injective _ (by intro i j h; exact Node.sink.inj h)]
  simp

def sideParent {q : ℕ} (π : Equiv.Perm (Fin (q + 2))) (side : Bool)
    (j : Fin (q + 2)) : Fin (q + 1) := if side then attach (π j) else attach j

def sideTip {q : ℕ} (π : Equiv.Perm (Fin (q + 2))) (side : Bool)
    (i : Fin (q + 1)) : Fin (q + 2) :=
  let j : Fin (q + 2) := ⟨i.val, by have := i.isLt; omega⟩
  if side then π.symm j else j

theorem sideParent_tip {q : ℕ} (π : Equiv.Perm (Fin (q + 2)))
    (side : Bool) (i : Fin (q + 1)) : sideParent π side (sideTip π side i) = i := by
  cases side <;> simpa [sideParent, sideTip] using attach_small i

theorem pendant_edge {q : ℕ} (π : Equiv.Perm (Fin (q + 2))) (side : Bool)
    (j : Fin (q + 2)) : Edge (matching π) (.stem side (sideParent π side j)) (.sink j) := by
  apply (matching_edge_iff π _ _).mpr
  cases side <;> simp [MatchEdge, sideParent]

theorem stem_walk {q : ℕ} (π : Equiv.Perm (Fin (q + 2))) (c : Node q) (side : Bool)
    (hc : ∀ i, Node.stem side i ≠ c) (i j : Fin (q + 1)) :
    Walk (AwayEdge (matching π) c) (.stem side i) (.stem side j) := by
  have from_zero : ∀ d, ∀ i : Fin (q + 1), i.val = d →
      Walk (AwayEdge (matching π) c) (.stem side 0) (.stem side i) := by
    intro d
    induction d with
    | zero =>
      intro i hi
      have he : i = 0 := Fin.ext hi
      subst i
      exact .refl _
    | succ d ih =>
      intro i hi
      let p : Fin (q + 1) := ⟨d, by have := i.isLt; omega⟩
      have hedge : Edge (matching π) (.stem side p) (.stem side i) := by
        apply (matching_edge_iff π _ _).mpr
        exact ⟨rfl, hi⟩
      exact (ih p rfl).append ⟨hc p, hc i, Or.inl hedge⟩
  exact ((from_zero i.val i rfl).reverse (away_symmetric _ _)).trans (from_zero j.val j rfl)

theorem root_stem_walk {q : ℕ} (π : Equiv.Perm (Fin (q + 2))) (c : Node q) (side : Bool)
    (hr : Node.root ≠ c) (hc : ∀ i, Node.stem side i ≠ c) (i : Fin (q + 1)) :
    Walk (AwayEdge (matching π) c) .root (.stem side i) := by
  have hedge : Edge (matching π) .root (.stem side 0) := by
    apply (matching_edge_iff π _ _).mpr
    rfl
  exact ((Walk.refl _).append ⟨hr, hc 0, Or.inl hedge⟩).trans (stem_walk π c side hc 0 i)

/-- Deleting any one vertex leaves the explicit two-caterpillar graph connected. -/
theorem matching_biconnected {q : ℕ} (π : Equiv.Perm (Fin (q + 2))) :
    Biconnected (matching π) := by
  intro c
  have hub : ∃ h : Node q, ∀ u, u ≠ c → Walk (AwayEdge (matching π) c) u h := by
    cases c with
    | root =>
      let j₀ : Fin (q + 2) := 0
      refine ⟨.sink j₀, ?_⟩
      intro u hu
      cases u with
      | root => exact False.elim (hu rfl)
      | stem side i =>
        have hp := stem_walk π .root side (by intro j; simp) i (sideParent π side j₀)
        exact hp.append ⟨by simp, by simp, Or.inl (pendant_edge π side j₀)⟩
      | sink j =>
        have hp : Walk (AwayEdge (matching π) .root) (.sink j)
            (.stem false (sideParent π false j)) :=
          (Walk.refl _).append ⟨by simp, by simp, Or.inr (pendant_edge π false j)⟩
        exact (hp.trans (stem_walk π .root false (by intro i; simp)
          (sideParent π false j) (sideParent π false j₀))).append
            ⟨by simp, by simp, Or.inl (pendant_edge π false j₀)⟩
    | stem deleted d =>
      let other := !deleted
      have hother : other ≠ deleted := by cases deleted <;> decide
      have hintact : ∀ i, Node.stem other i ≠ Node.stem deleted d := by
        intro i he
        exact hother (Node.stem.inj he).1
      have hroot : Node.root ≠ Node.stem deleted d := by simp
      refine ⟨.root, ?_⟩
      intro u hu
      cases u with
      | root => exact .refl _
      | sink j =>
        have hp : Walk (AwayEdge (matching π) (.stem deleted d)) (.sink j)
            (.stem other (sideParent π other j)) :=
          (Walk.refl _).append ⟨by simp, hintact _, Or.inr (pendant_edge π other j)⟩
        exact hp.trans ((root_stem_walk π (.stem deleted d) other hroot hintact _).reverse
          (away_symmetric _ _))
      | stem side i =>
        by_cases hs : side = other
        · subst side
          exact (root_stem_walk π (.stem deleted d) other hroot hintact i).reverse
            (away_symmetric _ _)
        · let j := sideTip π side i
          have hpend : Edge (matching π) (.stem side i) (.sink j) := by
            simpa only [j, sideParent_tip] using pendant_edge π side j
          have hp : Walk (AwayEdge (matching π) (.stem deleted d)) (.stem side i)
              (.stem other (sideParent π other j)) :=
            ((Walk.refl _).append ⟨hu, by simp, Or.inl hpend⟩).append
              ⟨by simp, hintact _, Or.inr (pendant_edge π other j)⟩
          exact hp.trans ((root_stem_walk π (.stem deleted d) other hroot hintact _).reverse
            (away_symmetric _ _))
    | sink deleted =>
      have hintact (side : Bool) : ∀ i, Node.stem side i ≠ Node.sink deleted := by
        intro i; simp
      refine ⟨.root, ?_⟩
      intro u hu
      cases u with
      | root => exact .refl _
      | stem side i =>
        exact (root_stem_walk π (.sink deleted) side (by simp) (hintact side) i).reverse
          (away_symmetric _ _)
      | sink j =>
        have hp : Walk (AwayEdge (matching π) (.sink deleted)) (.sink j)
            (.stem false (sideParent π false j)) :=
          (Walk.refl _).append ⟨hu, by simp, Or.inr (pendant_edge π false j)⟩
        exact hp.trans ((root_stem_walk π (.sink deleted) false (by simp)
          (hintact false) _).reverse (away_symmetric _ _))
  obtain ⟨h, hh⟩ := hub
  intro u v hu hv
  exact (hh u hu).trans ((hh v hv).reverse (away_symmetric _ _))

theorem matching_source_good {q : ℕ} (π : Equiv.Perm (Fin (q + 2))) :
    SourceGood (q + 2) (matching π) := by
  exact ⟨⟨.root, matching_root_pattern π⟩, matching_ranked π,
    matching_biconnected π, matching_reticulations π⟩

end GeneratorGrowth
