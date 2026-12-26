import MinSGTGap.Assembly

namespace MinSGTGap
variable {V C : Type*} [DecidableEq V] [DecidableEq C]

theorem colorPiece_mem (halves : C → Bool → Tree V) (c : C) (v : V) (b : Bool) :
    (v,b) ∈ leaves (colorPiece halves c) ↔ v ∈ leaves (halves c b) := by
  cases b <;> simp [colorPiece,leaves,leaves_map_iff]

theorem valid_colorPiece (halves : C → Bool → Tree V) (c : C)
    (h : ∀ b, Valid (halves c b)) : Valid (colorPiece halves c) := by
  have hinj (b : Bool) : Function.Injective (fun v : V => (v,b)) := by
    intro v w heq; exact (Prod.mk.inj heq).1
  refine ⟨valid_map _ (hinj false) _ (h false),valid_map _ (hinj true) _ (h true),?_⟩
  apply Finset.disjoint_left.mpr
  intro a ha hb
  rcases (leaves_map_iff _ _ a).mp ha with ⟨v,_,hv⟩
  rcases (leaves_map_iff _ _ a).mp hb with ⟨w,_,hw⟩
  have : (false : Bool) = true := (Prod.mk.inj (hv.trans hw.symm)).2
  cases this

theorem colorPiece_profile (address : V × Bool → Path)
    (hhead : ∀ v b, (address (v,b)).head? = some b)
    (halves : C → Bool → Tree V) (c : C) :
    lca address (colorPiece halves c) = [] ∧ (frontier address (colorPiece halves c)).length = 2 := by
  have hh (b : Bool) :
      (lca address (mapLeaves (fun v => (v,b)) (halves c b))).head? = some b := by
    rw [lca_map]
    exact lca_constant_head _ _ b (fun v _ => hhead v b)
  have hn (b : Bool) : lca address (mapLeaves (fun v => (v,b)) (halves c b)) ≠ [] := by
    intro heq
    have h := hh b
    rw [heq] at h
    cases h
  have hroot : lca address (colorPiece halves c) = [] := lcp_different_heads (hh false) (hh true)
  refine ⟨hroot,?_⟩
  change (frontier address (.fork _ _)).length = 2
  change lca address (.fork _ _) = [] at hroot
  rw [frontier,if_pos hroot,frontier_singleton _ _ (hn false),frontier_singleton _ _ (hn true)]
  rfl

/-- Replace each color leaf by a mixed clade containing exactly that color's
genes, one pure subtree per species-root side. All tree validity, displayed
triples, and the exact frontier size follow from this concrete assembly. -/
theorem color_witness (H : SimpleGraph V) (address : V × Bool → Path)
    (hhead : ∀ v b, (address (v,b)).head? = some b)
    (color : V → C) (hcolor : ProperColoring H color)
    (skeleton : Tree C) (hs : Valid skeleton)
    (hcover : ∀ v, color v ∈ leaves skeleton)
    (halves : C → Bool → Tree V)
    (hhalf : ∀ c ∈ leaves skeleton, ∀ b,
      Valid (halves c b) ∧ ∀ v, v ∈ leaves (halves c b) ↔ color v = c) :
    Valid (colorWitness skeleton halves) ∧
    (∀ v b, (v,b) ∈ leaves (colorWitness skeleton halves)) ∧
    GraphConsistent H (colorWitness skeleton halves) ∧
    lca address (colorWitness skeleton halves) = [] ∧
    (frontier address (colorWitness skeleton halves)).length = 2 * (leaves skeleton).card := by
  have hmem (c : C) (hc : c ∈ leaves skeleton) (v : V) (b : Bool) :
      (v,b) ∈ leaves (colorPiece halves c) ↔ color v = c :=
    (colorPiece_mem halves c v b).trans ((hhalf c hc b).2 v)
  have hv : Valid (colorWitness skeleton halves) := by
    apply valid_bind skeleton (colorPiece halves) hs
    · intro c hc; exact valid_colorPiece halves c (fun b => (hhalf c hc b).1)
    · intro c hc d hd hcd
      apply Finset.disjoint_left.mpr
      intro a hac had
      have heqc := (hmem c hc a.1 a.2).mp hac
      have heqd := (hmem d hd a.1 a.2).mp had
      exact hcd (heqc.symm.trans heqd)
  have hfull : ∀ v b, (v,b) ∈ leaves (colorWitness skeleton halves) := by
    intro v b
    exact (leaves_bind_iff skeleton (colorPiece halves) (v,b)).mpr
      ⟨color v,hcover v,(hmem (color v) (hcover v) v b).mpr rfl⟩
  have hg : GraphConsistent H (colorWitness skeleton halves) := by
    intro v w hedge b
    refine ⟨colorPiece halves (color v),bind_subtree skeleton _ (hcover v),
      (hmem (color v) (hcover v) v false).mpr rfl,
      (hmem (color v) (hcover v) v true).mpr rfl,?_⟩
    intro hw
    exact hcolor v w hedge ((hmem (color v) (hcover v) w b).mp hw).symm
  have hp := fun c => colorPiece_profile address hhead halves c
  have hr := lca_bind_root address skeleton (colorPiece halves) (fun c _ => (hp c).1)
  have hf := frontier_bind_length address skeleton (colorPiece halves) 2
    (fun c _ => (hp c).1) (fun c _ => (hp c).2)
  rw [leaf_count skeleton hs] at hf
  exact ⟨hv,hfull,hg,hr,by simpa [colorWitness, Nat.mul_comm] using hf⟩

/-- Every proper k-coloring yields an actual feasible old-gene tree with at
most 2k frontier clades. Finite class trees are constructed inside the proof. -/
theorem exists_color_witness [Fintype V] [Nonempty V]
    (H : SimpleGraph V) (address : V × Bool → Path)
    (hhead : ∀ v b, (address (v,b)).head? = some b)
    (k : ℕ) (color : V → Fin k) (hcolor : ProperColoring H color) :
    ∃ t : Tree (V × Bool), Valid t ∧ (∀ v b, (v,b) ∈ leaves t) ∧
      GraphConsistent H t ∧ lca address t = [] ∧ (frontier address t).length ≤ 2*k := by
  classical
  let used : Finset (Fin k) := Finset.univ.image color
  have hcused (v : V) : color v ∈ used := Finset.mem_image.mpr ⟨v,Finset.mem_univ v,rfl⟩
  let v₀ : V := Classical.choice inferInstance
  have hu : used.Nonempty := ⟨color v₀,hcused v₀⟩
  rcases exists_tree_on used hu with ⟨s,hs,hleaves⟩
  have hpieces : ∀ c : Fin k, ∃ t : Tree V,
      c ∈ used → Valid t ∧ ∀ v, v ∈ leaves t ↔ color v = c := by
    intro c
    by_cases hc : c ∈ used
    · let fiber : Finset V := Finset.univ.filter (fun v => color v = c)
      have hn : fiber.Nonempty := by
        rcases Finset.mem_image.mp hc with ⟨v,_,hvc⟩
        exact ⟨v,by simp [fiber,hvc]⟩
      rcases exists_tree_on fiber hn with ⟨t,ht,hleaves⟩
      exact ⟨t,fun _ => ⟨ht,by intro v; simp [hleaves,fiber]⟩⟩
    · exact ⟨.leaf v₀,fun h => False.elim (hc h)⟩
  choose pieces hp using hpieces
  let halves : Fin k → Bool → Tree V := fun c _ => pieces c
  have hhalf : ∀ c ∈ leaves s, ∀ b,
      Valid (halves c b) ∧ ∀ v, v ∈ leaves (halves c b) ↔ color v = c := by
    intro c hc b
    exact hp c (by simpa [hleaves] using hc)
  have hcov : ∀ v, color v ∈ leaves s := by intro v; simpa [hleaves] using hcused v
  have hw := color_witness H address hhead color hcolor s hs hcov halves hhalf
  have hcard : used.card ≤ k := by
    simpa using (Finset.card_le_univ used)
  refine ⟨colorWitness s halves,hw.1,hw.2.1,hw.2.2.1,hw.2.2.2.1,?_⟩
  rw [hw.2.2.2.2,hleaves]
  omega

end MinSGTGap
