module

public import GeneratorGrowth.Bridge

public section
noncomputable section
namespace GeneratorGrowth
open Finset
attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Raw V} {r x y : V} {S : Finset V}

omit [DecidableEq V] in
private theorem sum_inside (S : Finset V) (f : V → ℕ) (zero : ∀ u ∉ S, f u = 0) :
    (∑ u : S, f u.1) = ∑ u, f u := by
  rw [← sum_subtype S (fun _ => Iff.rfl) f]
  exact sum_subset (subset_univ S) (fun u _ => zero u)

omit [DecidableEq V] in
theorem inside_out (h : Pendant G S x y) (v : S) :
    outdegree (inside G S) v = outdegree G v.1 := by
  refine sum_inside S (fun u => (G v.1 u).val) ?_
  intro u hu
  exact Nat.eq_zero_of_not_pos (fun pos => hu (h.stays _ _ v.2 pos))

omit [DecidableEq V] in
theorem inside_in (h : Pendant G S x y) (v : S) (ne : v.1 ≠ y) :
    indegree (inside G S) v = indegree G v.1 := by
  refine sum_inside S (fun u => (G u v.1).val) ?_
  intro u hu
  apply Nat.eq_zero_of_not_pos
  intro pos
  rcases h.2.2.2 u v pos with e | ⟨_,eq⟩
  · exact hu (e.mpr v.2)
  · exact ne eq

omit [Fintype V] [DecidableEq V] in
private theorem inside_dag (ha : Ranked G) (S : Finset V) : Ranked (inside G S) := by
  obtain ⟨p,hp⟩ := ha
  exact ⟨fun v => p v.1,fun u v => hp u.1 v.1⟩

theorem inside_root (hr : RootPattern G r) (ha : Ranked G)
    (hleaf : ∀ v, ¬(indegree G v = 1 ∧ outdegree G v = 0))
    (h : Pendant G S x y) :
    indegree G y = 1 ∧ RootPattern (inside G S) ⟨y,h.2.1⟩ := by
  have bad (v) (mem : v ∈ S) : (G v y).val = 0 := by
    have w := h.descends hr ha mem
    obtain ⟨p,hp⟩ := ha
    have le := w.preserves (fun u => p y ≤ p u)
      (fun u z hle edge => hle.trans (hp u z edge).le) le_rfl
    exact Nat.eq_zero_of_not_pos (fun pos => le.not_gt (hp v y pos))
  have input : indegree G y = 1 := by
    unfold indegree
    rw [sum_eq_single x _ (by simp),h.2.2.1]
    intro v _ ne
    by_cases mem : v ∈ S
    · exact bad v mem
    apply Nat.eq_zero_of_not_pos
    intro pos
    rcases h.2.2.2 v y pos with e | ⟨eq,_⟩
    · exact mem (e.mpr h.2.1)
    · exact ne eq
  refine ⟨input,?_,?_,?_⟩
  · exact sum_eq_zero (fun v _ => bad v.1 v.2)
  · rw [inside_out h]
    have ne : y ≠ r := fun e => h.outside hr ha (e ▸ h.2.1)
    change outdegree G y = 2
    have hno := hleaf y
    rcases hr.2.2 y ne with m|m|m <;> omega
  · intro v hv
    have ne : v.1 ≠ y := fun eq => hv (Subtype.ext eq)
    rw [inside_in h v ne,inside_out h]
    exact hr.2.2 v.1 (fun e => h.outside hr ha (e ▸ v.2))

omit [Fintype V] in
private theorem lift_branch (h : Pendant G S x y)
    {T : Finset S} (br : Branch (inside G S) T) (ny : (⟨y,h.2.1⟩ : S) ∉ T) :
    ∃ U, Branch G U ∧ U ⊆ S ∧ y ∉ U := by
  obtain ⟨a,b,g⟩ := br
  let U := T.image Subtype.val
  have sub : U ⊆ S := by
    intro u hu
    obtain ⟨v,_,rfl⟩ := mem_image.mp hu
    exact v.2
  have test (v : S) : v.1 ∈ U ↔ v ∈ T := by simp [U]
  have miss := mt (test ⟨y,h.2.1⟩).mp ny
  refine ⟨U,⟨a.1,b.1,mt (test _).mp g.1,(test _).mpr g.2.1,g.2.2.1,?_⟩,sub,miss⟩
  intro u v e
  rcases h.2.2.2 _ _ e with i|⟨rfl,rfl⟩
  · by_cases hu : u ∈ S
    · let p : S := ⟨u,hu⟩
      let q : S := ⟨v,i.mp hu⟩
      rcases g.2.2.2 p q e with same|⟨ha,hb⟩
      · exact Or.inl ((test p).trans (same.trans (test q).symm))
      · exact Or.inr ⟨congrArg Subtype.val ha,congrArg Subtype.val hb⟩
    · exact Or.inl ⟨fun m => (hu (sub m)).elim,fun m => (hu (i.mpr (sub m))).elim⟩
  · exact Or.inl ⟨fun m => (h.1 (sub m)).elim,fun m => (miss m).elim⟩

theorem terminal_inside (hr : RootPattern G r) (ha : Ranked G)
    (hleaf : ∀ v, ¬(indegree G v = 1 ∧ outdegree G v = 0))
    (h : Pendant G S x y) :
    Terminal G S ↔ Biconnected (inside G S) := by
  have root := (inside_root hr ha hleaf h).2
  have dag := inside_dag ha S
  constructor
  · intro ter
    by_contra bad
    obtain ⟨T,a,b,m⟩ := branch_of_cut root dag bad
    obtain ⟨U,bu,sub,miss⟩ := lift_branch h ⟨a,b,m⟩ (m.outside root dag)
    exact miss (ter.2 U bu sub h.2.1)
  · intro good
    refine ⟨⟨x,y,h⟩,?_⟩
    intro U hu sub
    obtain ⟨a,b,g⟩ := hu
    by_cases hy : y ∈ U
    · exact fun z hz => (h.descends hr ha hz).preserves (· ∈ U) g.stays hy
    have bs : b ∈ S := sub g.2.1
    have edge : Edge G a b := lt_of_lt_of_le (by decide : 0 < 1) g.2.2.1.ge
    have mem : a ∈ S := by
      rcases h.2.2.2 _ _ edge with i|⟨_,rfl⟩
      · exact i.mpr bs
      · exact (hy g.2.1).elim
    let T := univ.filter (fun z : S => z.1 ∈ U)
    exfalso
    apply excludes_branch root dag good T
    refine ⟨⟨a,mem⟩,⟨b,bs⟩,by simp [T,g.1],by simp [T,g.2.1],g.2.2.1,?_⟩
    intro u v e
    rcases g.2.2.2 u.1 v.1 e with eq|⟨e₁,e₂⟩
    · exact Or.inl (by simpa [T] using eq)
    · exact Or.inr ⟨Subtype.ext e₁,Subtype.ext e₂⟩

theorem terminal_generator {k : ℕ} (hc : Candidate k G) (ht : Terminal G S) :
    ∃ j, 0 < j ∧ SourceGood j (inside G S) := by
  obtain ⟨r,hr⟩ := hc.1
  obtain ⟨x,y,h⟩ := ht.1
  have root := (inside_root hr hc.2.1 hc.2.2.1 h).2
  have hb := (terminal_inside hr hc.2.1 hc.2.2.1 h).mp ht
  let j := (univ.filter (fun v => indegree (inside G S) v = 2)).card
  have src : SourceGood j (inside G S) := ⟨⟨_,root⟩,inside_dag hc.2.1 _,hb,rfl⟩
  have pos := (source_dimensions src).2
  exact ⟨j,by omega,src⟩

end GeneratorGrowth
