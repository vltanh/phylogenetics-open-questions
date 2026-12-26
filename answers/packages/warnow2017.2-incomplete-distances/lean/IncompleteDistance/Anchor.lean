module

public import IncompleteDistance.Hierarchy

@[expose] public section

namespace IncompleteDistance

open Finset
variable {n : ℕ} {a : Fin n} {T : Tree n a} {E : Mask n} {D : Distance n} {g ε : ℝ} {x y z : Fin n}

abbrev Step (a : Fin n) (E : Mask n) (D : Distance n) (θ : ℝ) (u v : Fin n) :=
  u ≠ a ∧ v ≠ a ∧ u ≠ v ∧ observed E u v ∧ θ ≤ similarity D a u v

abbrev Path (a : Fin n) (E : Mask n) (D : Distance n) (θ : ℝ) :=
  Relation.ReflTransGen (Step a E D θ)

private theorem reverse (symD : symmetric D) {θ : ℝ} (s : Step a E D θ x y) :
    Step a E D θ y x := by
  obtain ⟨h,k,d,o,e⟩ := s
  refine ⟨k,h,Ne.symm d,observed_comm.mp o,?_⟩
  unfold similarity at *
  rwa [symD y x,add_comm]

theorem similarity_bound (seen : ∀ i ≠ a, observed E a i) (acc : noise E D T.distance ε)
    (hx : x ≠ a) (hy : y ≠ a) (hd : x ≠ y) (o : observed E x y) :
    |similarity D a x y - T.height (T.lca x y)| ≤ 3*ε/2 := by
  have h1 := abs_le.mp (acc a x (Ne.symm hx) (seen x hx))
  have h2 := abs_le.mp (acc a y (Ne.symm hy) (seen y hy))
  have h3 := abs_le.mp (acc x y hd o)
  simp only [Tree.distance,hx,hy,Ne.symm hx,Ne.symm hy,hd,ite_false,ite_true] at h1 h2 h3
  unfold similarity
  rw [abs_le]
  constructor <;> linarith

variable {C : Clade n} {θ : ℝ}

private theorem joined {L R : Clade n}
    (hL : ∀ i ∈ L, ∀ j ∈ L, Path a E D θ i j)
    (hR : ∀ i ∈ R, ∀ j ∈ R, Path a E D θ i j)
    (hl : x ∈ L) (hr : y ∈ R) (s : Step a E D θ x y) (symD : symmetric D) :
    ∀ i ∈ L ∪ R, ∀ j ∈ L ∪ R, Path a E D θ i j := by
  intro i hi j hj
  rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj
  · exact hL i hi j hj
  · exact ((hL i hi x hl).tail s).trans (hR y hr j hj)
  · exact ((hR i hi y hr).tail (reverse symD s)).trans (hL x hl j hj)
  · exact hR i hi j hj

private theorem inChildren {L R : Clade n}
    (v : T.Valid g) (hL : L ∈ T.clades) (hR : R ∈ T.clades)
    (dis : Disjoint L R) (hx : x ∈ L ∪ R) (hy : y ∈ L ∪ R)
    (eq : T.lca x y = L ∪ R) : x ∈ L ∧ y ∈ R ∨ x ∈ R ∧ y ∈ L := by
  rcases mem_union.mp hx with hl|hr <;> rcases mem_union.mp hy with hl'|hr'
  · have hs := Tree.Valid.below hL hl hl'
    rw [eq] at hs
    obtain ⟨i,hi⟩ := (v.mem hR).1
    exact False.elim (disjoint_left.mp dis (hs (mem_union_right _ hi)) hi)
  · exact .inl ⟨hl,hr'⟩
  · exact .inr ⟨hr,hl'⟩
  · have hs := Tree.Valid.below hR hr hr'
    rw [eq] at hs
    obtain ⟨i,hi⟩ := (v.mem hL).1
    exact False.elim (disjoint_left.mp dis hi (hs (mem_union_left _ hi)))

private theorem joinWitness (v : T.Valid g) (symD : symmetric D) (hc : C ∈ T.clades)
    (hx : x ∈ C) (hy : y ∈ C) (eq : T.lca x y = C) (s : Step a E D θ x y)
    (ih : ∀ B ⊂ C, B ∈ T.clades → ∀ i ∈ B, ∀ j ∈ B, Path a E D θ i j) :
    ∀ i ∈ C, ∀ j ∈ C, Path a E D θ i j := by
  have hd := s.2.2.1
  obtain ⟨L,hL,R,hR,he,dis⟩ := v.binary hc (one_lt_card.mpr ⟨x,hx,y,hy,hd⟩)
  rw [← he] at hx hy eq ih ⊢
  have sl : L ⊂ L ∪ R := by
    obtain ⟨i,hi⟩ := (v.mem hR).1
    exact ⟨subset_union_left,fun e => disjoint_left.mp dis (e (mem_union_right _ hi)) hi⟩
  have sr : R ⊂ L ∪ R := by
    obtain ⟨i,hi⟩ := (v.mem hL).1
    exact ⟨subset_union_right,fun e => disjoint_left.mp dis hi (e (mem_union_left _ hi))⟩
  rcases inChildren v hL hR dis hx hy eq with h|h
  · exact joined (ih L sl hL) (ih R sr hR) h.1 h.2 s symD
  · exact joined (ih L sl hL) (ih R sr hR) h.2 h.1 (reverse symD s) symD

theorem connected (v : T.Valid g) (symD : symmetric D)
    (cov : anchorCover E T) (acc : noise E D T.distance ε)
    (hc : C ∈ T.clades) (b : 1 < C.card → θ ≤ T.height C - 3*ε/2) :
    ∀ i ∈ C, ∀ j ∈ C, Path a E D θ i j := by
  induction C using Finset.strongInductionOn with
  | _ C ih =>
    by_cases nn : 1 < C.card
    · obtain ⟨i,hi,j,hj,ne,o,eq⟩ := cov.2 C hc nn
      have ea := v.off hc hi
      have eb := v.off hc hj
      have he := abs_le.mp (similarity_bound cov.1 acc ea eb ne o)
      rw [eq] at he
      specialize b nn
      apply joinWitness v symD hc hi hj eq ⟨ea,eb,ne,o,by linarith⟩
      intro B ss hB
      exact ih B ss hB fun _ => by linarith [(v.depth hB hc ss).1]
    · intro i hi j hj
      rw [card_le_one.mp (le_of_not_gt nn) i hi j hj]

private theorem closed (v : T.Valid g) (symD : symmetric D) (cov : anchorCover E T)
    (acc : noise E D T.distance ε) (sm : ε < g/3) (s : Step a E D θ x y) :
    ∀ i ∈ T.lca x y, ∀ j ∈ T.lca x y, Path a E D θ i j := by
  obtain ⟨hc,hx,hy⟩ := v.ancestor s.1 s.2.1
  apply joinWitness v symD hc hx hy rfl s
  intro B ss hB
  apply connected v symD cov acc hB
  intro nn
  have h := abs_le.mp (similarity_bound cov.1 acc s.1 s.2.1 s.2.2.1 s.2.2.2.1)
  linarith [(v.depth hB hc ss).2 nn,s.2.2.2.2]

theorem componentIsClade (v : T.Valid g) (symD : symmetric D) (cov : anchorCover E T)
    (acc : noise E D T.distance ε) (sm : ε < g/3) (hx : x ≠ a) (t : ℝ) :
    mergeComponent a E D t x ∈ T.clades := by
  classical
  let M := mergeComponent a E D t x
  let F := T.clades.filter (fun B => x ∈ B ∧ B ⊆ M)
  have xm : x ∈ M := mem_filter.mpr ⟨mem_rest.mpr hx,.refl⟩
  have single : {x} ∈ F := mem_filter.mpr ⟨v.2.2.1 x hx,
      mem_singleton_self _, singleton_subset_iff.mpr xm⟩
  obtain ⟨B,hB,maxB⟩ := exists_max_image F Finset.card ⟨_,single⟩
  obtain ⟨hb,bx,bs⟩ := mem_filter.mp hB
  suffices M = B by change M ∈ _; rwa [this]
  refine Subset.antisymm ?_ bs
  intro z hz
  have hp : Path a E D t x z := (mem_filter.mp hz).2
  clear hz
  induction hp with
  | refl => exact bx
  | @tail i j hi s ih =>
    obtain ⟨ha,hu,hw⟩ := v.ancestor s.1 s.2.1
    rcases v.nested hb ha ih hu with hs|hs
    · have hh : T.lca i j ∈ F := by
        refine mem_filter.mpr ⟨ha,hs bx,?_⟩
        intro k hk
        exact mem_filter.mpr ⟨(v.mem ha).2 hk, hi.trans (closed v symD cov acc sm s i hu k hk)⟩
      exact (eq_of_subset_of_card_le hs (maxB _ hh)).symm ▸ hw
    · exact hs hw

theorem cladeIsComponent (v : T.Valid g) (symD : symmetric D) (cov : anchorCover E T)
    (acc : noise E D T.distance ε) (sm : ε < g/3) (hc : C ∈ T.clades) :
    ∃ x ≠ a, ∃ θ : ℝ, C = mergeComponent a E D θ x := by
  classical
  obtain ⟨u,hu⟩ := (v.mem hc).1
  let t := if 1 < C.card then T.height C - 3*ε/2 else T.height C + 3*ε/2
  have ht : 1 < C.card → t ≤ T.height C - 3*ε/2 := by intro h; simp [t,h]
  refine ⟨u,v.off hc hu,t,Subset.antisymm ?_ ?_⟩
  · intro i hi
    exact mem_filter.mpr ⟨(v.mem hc).2 hi, connected v symD cov acc hc ht u hu i hi⟩
  · intro j hj
    have hp : Path a E D t u j := (mem_filter.mp hj).2
    clear hj
    induction hp with
    | refl => exact hu
    | @tail i k hi s ih =>
      obtain ⟨ha,hx,hy⟩ := v.ancestor s.1 s.2.1
      by_contra h
      have hn : ¬ T.lca i k ⊆ C := fun sub => h (sub hy)
      have hs := v.depth hc ha ⟨(v.nested hc ha ih hx).resolve_right hn,hn⟩
      have he := abs_le.mp (similarity_bound cov.1 acc s.1 s.2.1 s.2.2.1 s.2.2.2.1)
      have ge := s.2.2.2.2
      unfold t at ge
      split at ge
      next nn => linarith [hs.2 nn]
      next => linarith [hs.1]

end IncompleteDistance
