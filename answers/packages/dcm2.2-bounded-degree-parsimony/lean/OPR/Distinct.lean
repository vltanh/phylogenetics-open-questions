module

public import OPR.Cut

@[expose] public section

namespace OPR

variable {α : Type} [DecidableEq α]

omit [DecidableEq α] in
private theorem cherry_present (vars : List α) (v : α) (s c : Bool) :
    Taxon.cherry v s c ∈ (skeleton vars).leaves ↔ v ∈ vars := by
  simp [skeleton, Skeleton.leaves, skeletonComb_cherry_mem]

private theorem active_support (e : Edge α) (v : α) :
    active (character (edgeClause e)) v = true ↔ v ∈ support e := by
  by_cases h : v ∈ support e <;> simp [active, character, edgeClause, h]

/-- `lem:distinct` The character vectors distinguish all edges. -/
theorem distinct_characters (vars : List α) (edges : List (Edge α))
    (g : SignedGraph vars edges) : (outputMatrix vars (cutClauses edges)).Nodup := by
  unfold outputMatrix cutClauses
  rw [List.map_map]
  refine List.Nodup.map_on ?_ (List.Nodup.of_map support g.simple)
  intro e he f hf h
  apply List.inj_on_of_nodup_map g.simple he hf
  have hp := (List.map_eq_map_iff (f := character (edgeClause e))
    (g := character (edgeClause f)) (l := (skeleton vars).leaves)).mp h
  obtain ⟨hu,hv,hne⟩ := g.valid e he
  apply Finset.eq_of_subset_of_card_le
  · intro v hm
    have hm' := (active_support e v).mpr hm
    have hvars : v ∈ vars := by
      simp [support] at hm
      rcases hm with rfl | rfl <;> assumption
    have hh (s c : Bool) := hp _ ((cherry_present vars v s c).mpr hvars)
    apply (active_support f v).mp
    simpa only [active, hh] using hm'
  · simp only [support, Finset.card_pair hne, Finset.card_pair (g.valid f hf).2.2, le_refl]

private theorem error_sign (v : α) (s c : Bool) (e : Edge α) :
    difference (edgeClause e) (.cherry v s c) = atSign v (s != c) e := by
  by_cases h : v ∈ support e
  · cases s <;> cases c <;> cases hs : e.sign <;>
      simp [difference, background, character, edgeClause, h, atSign, hs]
  · simp [difference, background, character, edgeClause, h, atSign]

/-- `lem:distinct` Each cherry taxon differs from its reference state at exactly two sites. -/
theorem column_errors (vars : List α) (edges : List (Edge α)) (g : SignedGraph vars edges)
    (t : Taxon α) (ht : t ∈ (skeleton vars).leaves) :
    errors edges t = match t with
      | .left | .right => 0
      | .cherry .. => 2 := by
  cases t with
  | left | right => simp [errors, difference, character, background]
  | cherry v s c =>
    simp only [errors, error_sign]
    exact g.degree v ((cherry_present vars v s c).mp ht) _

private theorem opposite_errors (x y : Taxon α) (hb : background x ≠ background y)
    (edges : List (Edge α)) (h : sequenceOf edges x = sequenceOf edges y) :
    errors edges x + errors edges y = edges.length := by
  induction edges with
  | nil => rfl
  | cons e es ih =>
    simp only [sequenceOf, List.map_cons, List.cons.injEq] at h
    have hi := ih h.2
    have hxy : difference (edgeClause e) x = !difference (edgeClause e) y := by
      unfold difference
      rw [h.1]
      cases h₁ : background x <;> cases h₂ : background y <;>
        cases character (edgeClause e) y <;> simp_all
    simp only [errors, List.filter_cons, List.length_cons, hxy] at hi ⊢
    cases difference (edgeClause e) y <;> simp <;> omega

private theorem edge_recovered (e : Edge α) (v w : α)
    (h : v ≠ w) (hv : v ∈ support e) (hw : w ∈ support e) :
    support e = {v, w} := by
  apply Eq.symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    simp at hx
    rcases hx with rfl | rfl <;> assumption
  · rw [Finset.card_pair h]
    exact Finset.card_le_two

private theorem incident_recovery {vars : List α} {edges : List (Edge α)}
    (g : SignedGraph vars edges) (v w : α) (hv : v ∈ vars) (b d : Bool)
    (h : edges.filter (atSign v b) = edges.filter (atSign w d)) : v = w ∧ b = d := by
  obtain ⟨e,f,hef⟩ := List.length_eq_two.mp (g.degree v hv b)
  have he : (edges.filter (atSign v b)).map support |>.Nodup :=
    g.simple.sublist (List.filter_sublist.map support)
  rw [hef] at he
  have hn : support e ≠ support f := by simpa using he
  have get (u : Edge α) (hu : u ∈ [e,f]) :
      (v ∈ support u ∧ u.sign = b) ∧ (w ∈ support u ∧ u.sign = d) := by
    rw [← hef] at hu
    have hw := h ▸ hu
    have htest := (List.mem_filter.mp hu).2
    have htest' := (List.mem_filter.mp hw).2
    exact ⟨of_decide_eq_true htest, of_decide_eq_true htest'⟩
  obtain ⟨⟨he₁,hb⟩,⟨he₂,hd⟩⟩ := get e (by simp)
  obtain ⟨⟨hf₁,_⟩,⟨hf₂,_⟩⟩ := get f (by simp)
  refine ⟨?_,hb.symm.trans hd⟩
  by_contra hne
  exact hn ((edge_recovered e v w hne he₁ he₂).trans (edge_recovered f v w hne hf₁ hf₂).symm)

/-- `lem:distinct` The observed sequences distinguish all input taxa. -/
theorem distinct_taxa (vars : List α) (edges : List (Edge α)) (g : SignedGraph vars edges) :
    ((skeleton vars).leaves.map (sequenceOf edges)).Nodup := by
  refine List.Nodup.map_on ?_ (skeleton_leaves_nodup vars g.vertices)
  intro x hx y hy h
  have ex := column_errors vars edges g x hx
  have ey := column_errors vars edges g y hy
  have hb : background x = background y := by
    by_contra hne
    have hh := opposite_errors x y hne edges h
    have hl := edge_count vars edges g
    have hs := g.size
    have hxl : errors edges x ≤ 2 := by rw [ex]; split <;> decide
    have hyl : errors edges y ≤ 2 := by rw [ey]; split <;> decide
    omega
  have herr : edges.filter (fun e => difference (edgeClause e) x) =
      edges.filter (fun e => difference (edgeClause e) y) := by
    refine List.filter_congr ?_
    intro e he
    have heq : character (edgeClause e) x = character (edgeClause e) y :=
      List.map_eq_map_iff.mp h e he
    simp only [difference, hb, heq]
  have heq : errors edges x = errors edges y := congrArg List.length herr
  rw [ex, ey] at heq
  cases x <;> cases y <;> try rfl
  all_goals try contradiction
  case cherry.cherry v s c w p q =>
    change c = q at hb
    subst q
    simp only [error_sign] at herr
    have hv := (cherry_present vars v s c).mp hx
    obtain ⟨rfl, hsign⟩ := incident_recovery g v w hv (s != c) (p != c) herr
    cases s <;> cases p <;> cases c <;> simp at hsign ⊢

end OPR
