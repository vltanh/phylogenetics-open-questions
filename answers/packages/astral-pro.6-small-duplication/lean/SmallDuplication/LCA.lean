module
public import SmallDuplication.Clade

@[expose] public noncomputable section

namespace SmallDuplication
open scoped Classical

variable {v n : ℕ} {G : GeneTree v n}

private lemma common_ancestor (g : IsBinaryTree G) (e : Edge G)
    {ι : Type} (f : ι → Fin v) (i₀ : ι) :
    ∃ u, (∀ i, Ancestor e u (some (f i))) ∧
      ∀ w, (∀ i, Ancestor e w (some (f i))) → Ancestor e w u := by
  let A := Finset.univ.filter fun u => ∀ i, Ancestor e u (some (f i))
  have root : A.Nonempty :=
    ⟨none, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => .inl rfl⟩⟩
  obtain ⟨u,hu,minimal⟩ := Finset.exists_min_image A (fun z => (coneSet e z).card) root
  have anc := (Finset.mem_filter.mp hu).2
  refine ⟨u, anc, ?_⟩
  intro w hw
  rcases g.compare (hw i₀) (anc i₀) with h | h
  · exact h
  · have eq := Finset.eq_of_subset_of_card_le (g.contains.mp h)
      (minimal w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩))
    exact g.contains.mpr eq.ge

lemma IsBinaryTree.lca (g : IsBinaryTree G) (e : Edge G) (a b : Fin v) :
    ∃! u, AnchorLCA e a b u := by
  obtain ⟨u, anc, below⟩ := common_ancestor g e (fun j : Bool => if j then a else b) true
  have least : AnchorLCA e a b u := by
    refine ⟨anc true, anc false, ?_⟩
    intro w ha hb
    apply below
    rintro (_|_)
    · exact hb
    · exact ha
  exact ⟨u, least, fun _ h =>
    g.anti (least.2.2 _ h.1 h.2.1) (h.2.2 _ least.1 least.2.1)⟩

private lemma cost_zero (single : ∀ u v x, G.label u = some x → G.label v = some x → u = v)
    {a b c d : Fin v} (sep : ∀ x, Side G a b x → Side G c d x → False) :
    rootCostTerm (sideSpecies G a b) (sideSpecies G c d) = 0 := by
  have hd : Disjoint (sideSpecies G a b) (sideSpecies G c d) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨u,hu,lu⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨w,hw,lw⟩ := (Finset.mem_filter.mp hy).2
    cases single u w x hu hw
    exact sep u lu lw
  simp [rootCostTerm, hd]

lemma IsBinaryTree.speciation (g : IsBinaryTree G) (e : Edge G)
    (single : ∀ u v x, G.label u = some x → G.label v = some x → u = v)
    (a : Option (Fin v)) : RootSpeciation e a := by
  cases a with
  | none => exact cost_zero single fun _ => g.excl e.property
  | some u =>
    change persistCost e u = 0
    unfold persistCost
    apply Finset.sum_eq_zero
    rintro ⟨p,q⟩ h
    obtain ⟨ne, ep, eq, _⟩ := (Finset.mem_filter.mp h).2.2
    exact cost_zero single fun _ hp hq => ne (g.port_unique ep eq hp hq)

lemma IsBinaryTree.admit (g : IsBinaryTree G) (e : Edge G)
    (single : ∀ u v x, G.label u = some x → G.label v = some x → u = v)
    {Q : Quartet n} {q : Fin 4 → Fin v} (lab : ∀ i, G.label (q i) = some (Q i)) :
    Admitted e Q q := by
  refine ⟨lab, ?_⟩
  intro trip
  obtain ⟨u,h⟩ := common_ancestor g e (fun i => q (trip i)) 0
  exact ⟨u, h, g.speciation e single u⟩

end SmallDuplication
