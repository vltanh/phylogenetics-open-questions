module

public import IncompleteDistance.Anchor

@[expose] public section

namespace IncompleteDistance

open Finset
variable {n : ℕ} {a : Fin n} {T : Tree n a} {E : Mask n} {U : Tree n a} {B C L R : Clade n} {g ε : ℝ} {x y z : Fin n}

private theorem shallow (w : U.Valid 0) (hb : B ∈ U.clades) (hc : C ∈ U.clades)
    (s : B ⊆ C) : U.height C ≤ U.height B := by
  by_cases k : C ⊆ B
  · rw [Subset.antisymm s k]
  exact (w.depth hb hc ⟨s,k⟩).1.le

private theorem path_side (w : U.Valid 0) (hl : L ∈ U.clades) (hr : R ∈ U.clades)
    (hc : C ∈ U.clades) (eq : L ∪ R = C) (dis : Disjoint L R)
    (seen : ∀ i ≠ a, observed E a i) {θ : ℝ} (cut : U.height C < θ)
    (hx : x ∈ L) (path : Path a E U.distance θ x y) : y ∈ L := by
  induction path with
  | refl => exact hx
  | @tail i j _ s ih =>
    obtain ⟨ia,ja,ne,o,h⟩ := s
    have he := abs_le.mp (similarity_bound seen
      (show noise E U.distance U.distance 0 by intro u v _ _; simp) ia ja ne o)
    obtain ⟨ha,hu,hv⟩ := w.ancestor ia ja
    by_contra out
    have sub : U.lca i j ⊆ C := by
      have ic : i ∈ C := eq ▸ mem_union_left R ih
      rcases w.nested ha hc hu ic with k|k
      · exact k
      · linarith [shallow w hc ha k]
    have jr : j ∈ R := (mem_union.mp (eq.symm ▸ sub hv)).resolve_left out
    have k := w.span hl hr (eq.symm ▸ hc) dis ih jr
    rw [eq] at k
    rw [k] at he
    linarith

private theorem single_side (v : T.Valid g) (w : U.Valid 0)
    (cov : anchorCover E T) (acc : noise E U.distance T.distance (2*ε))
    (hl : L ∈ U.clades) (hr : R ∈ U.clades) (hc : C ∈ U.clades)
    (eq : L ∪ R = C) (dis : Disjoint L R) (ht : C ∈ T.clades)
    (cut : U.height C < T.height C + g - 3*ε)
    (hb : B ∈ T.clades) (ss : B ⊂ C) : B ⊆ L ∨ B ⊆ R := by
  obtain ⟨i,hi⟩ := (v.mem hb).1
  have p := connected v U.distance_symm cov acc hb
    (θ := T.height C + g - 3*ε) (fun h => by linarith [(v.depth hb ht ss).2 h])
  rcases mem_union.mp (eq.symm ▸ ss.1 hi) with k|k
  · exact .inl (fun {j} hj => path_side w hl hr hc eq dis cov.1 cut k (p i hi j hj))
  · exact .inr (fun {j} hj => path_side w hr hl hc (by rw [union_comm,eq]) dis.symm
      cov.1 cut k (p i hi j hj))

private theorem shared_children {P Q : Clade n} (hl : L ∈ U.clades) (hr : R ∈ U.clades)
    (w : U.Valid 0) (h1 : L ∪ R = C) (h2 : P ∪ Q = C)
    (dis : Disjoint L R) (p : P ⊆ L ∨ P ⊆ R) (q : Q ⊆ L ∨ Q ⊆ R) :
    P ∈ U.clades ∧ Q ∈ U.clades := by
  obtain ⟨i,hi⟩ := (w.mem hl).1
  obtain ⟨j,hj⟩ := (w.mem hr).1
  have ni := disjoint_left.mp dis hi
  have nj := disjoint_left.mp dis.symm hj
  have dis' (k : Fin n) : k ∈ L → k ∉ R := fun e => disjoint_left.mp dis e
  have eq (k : Fin n) : k ∈ L ∨ k ∈ R ↔ k ∈ P ∨ k ∈ Q := by
    rw [← mem_union,← mem_union,h1,h2]
  rcases p with p|p <;> rcases q with q|q
  · rcases (eq j).mp (.inr hj) with k|k
    · exact False.elim (nj (p k))
    · exact False.elim (nj (q k))
  · have ep : P = L := Subset.antisymm p (fun {k} h =>
      ((eq k).mp (.inl h)).resolve_right (fun u => dis' _ h (q u)))
    have eq' : Q = R := Subset.antisymm q (fun {k} h =>
      ((eq k).mp (.inr h)).resolve_left (fun u => dis' _ (p u) h))
    rwa [ep,eq',and_iff_right hl]
  · have ep : P = R := Subset.antisymm p (fun {k} h =>
      ((eq k).mp (.inr h)).resolve_right (fun u => dis' _ (q u) h))
    have eq' : Q = L := Subset.antisymm q (fun {k} h =>
      ((eq k).mp (.inl h)).resolve_left (fun u => dis' _ h (p u)))
    rwa [ep,eq',and_iff_right hr]
  · rcases (eq i).mp (.inl hi) with k|k
    · exact False.elim (ni (p k))
    · exact False.elim (ni (q k))

private theorem descend (v : T.Valid g) (w : U.Valid 0)
    (cov : anchorCover E T) (acc : noise E U.distance T.distance (2*ε))
    (small : ε < g/6) (ht : C ∈ T.clades) (hc : C ∈ U.clades) :
    ∀ K ∈ T.clades, K ⊆ C → K ∈ U.clades := by
  induction C using Finset.strongInductionOn with
  | _ C ih =>
    intro K hk sub
    by_cases h : C ⊆ K
    · rwa [Subset.antisymm sub h]
    have nn : 1 < C.card := lt_of_le_of_lt (card_pos.mpr (v.mem hk).1)
      (card_lt_card (show K ⊂ C from ⟨sub,h⟩))
    obtain ⟨P,hp,Q,hq,eq,dis⟩ := v.binary ht nn
    obtain ⟨L,hl,R,hr,eq',dis'⟩ := w.binary hc nn
    obtain ⟨i,hi,j,hj,d,o,e⟩ := cov.2 C ht nn
    have ia := v.off ht hi
    have ja := v.off ht hj
    have ht1 := abs_le.mp (similarity_bound cov.1 acc ia ja d o)
    have hu1 := abs_le.mp (similarity_bound cov.1
      (show noise E U.distance U.distance 0 by intro _ _ _ _; simp) ia ja d o)
    rw [e] at ht1
    have cut : U.height C < T.height C + g - 3*ε := by
      linarith [shallow w (w.ancestor ia ja).1 hc (Tree.Valid.below hc hi hj)]
    have sp : P ⊂ C := by
      rw [← eq]
      obtain ⟨u,hu⟩ := (v.mem hq).1
      exact ⟨subset_union_left,fun k => disjoint_left.mp dis (k (mem_union_right _ hu)) hu⟩
    have sq : Q ⊂ C := by
      rw [← eq]
      obtain ⟨u,hu⟩ := (v.mem hp).1
      exact ⟨subset_union_right,fun k => disjoint_left.mp dis hu (k (mem_union_left _ hu))⟩
    obtain ⟨up,uq⟩ := shared_children hl hr w eq' eq dis'
      (single_side v w cov acc hl hr hc eq' dis' ht cut hp sp)
      (single_side v w cov acc hl hr hc eq' dis' ht cut hq sq)
    by_cases p : K ⊆ P
    · exact ih _ sp hp up _ hk p
    by_cases q : K ⊆ Q
    · exact ih _ sq hq uq _ hk q
    obtain ⟨u,hu,hu'⟩ := not_subset.mp p
    obtain ⟨t,ht',ht''⟩ := not_subset.mp q
    have h1 := (mem_union.mp (eq.symm ▸ sub hu)).resolve_left hu'
    have h2 := (mem_union.mp (eq.symm ▸ sub ht')).resolve_right ht''
    apply False.elim
    apply h
    rw [← eq]
    exact union_subset ((v.nested hk hp ht' h2).resolve_left p)
      ((v.nested hk hq hu h1).resolve_left q)

theorem Tree.Valid.positive (v : T.Valid g) : T.Valid 0 := by
  refine ⟨v.1,v.2.1,v.2.2.1,v.2.2.2.1,v.2.2.2.2.1,v.2.2.2.2.2.1,?_⟩
  intro C hc K hk ss
  have h := (v.depth hc hk ss).1
  exact ⟨h,fun _ => sub_nonneg.mpr h.le⟩

private theorem no_refinement (v : T.Valid g) (w : U.Valid 0) (sub : T.clades ⊆ U.clades) :
    T.clades = U.clades := by
  refine Subset.antisymm sub (w.subclades v.positive ?_)
  intro i j k hd h
  simp at hd
  obtain ⟨⟨ai,aj,ak⟩,⟨ij,_⟩,_⟩ := hd
  have ia := Ne.symm ai
  have ja := Ne.symm aj
  have ka := Ne.symm ak
  obtain ⟨_,hi,hj⟩ := w.ancestor ia ja
  rcases v.triple ia ja ka ij with e|e|e
  · exact e
  · obtain ⟨ha,h1,h2⟩ := v.ancestor ia ka
    exact False.elim (e (Tree.Valid.below (sub ha) h1 h2 ((w.apart ia ja ka h).1 hj)))
  · obtain ⟨ha,h1,h2⟩ := v.ancestor ja ka
    rw [U.lca_comm i j] at h hi
    exact False.elim (e (Tree.Valid.below (sub ha) h1 h2 ((w.apart ja ia ka h).1 hi)))

theorem anchorCompetitor {n : ℕ} {a : Fin n} (T U : Tree n a) (E : Mask n)
    (D : Distance n) (gap ε : ℝ) (valid : T.Valid gap) (candidate : U.Valid 0)
    (covered : anchorCover E T) (small : ε < gap/6)
    (acc : noise E D T.distance ε) (other : noise E D U.distance ε) :
    T.clades = U.clades := by
  have near : noise E U.distance T.distance (2*ε) := by
    intro i j d o
    rw [abs_le]
    have ht := abs_le.mp (acc i j d o)
    have hu := abs_le.mp (other i j d o)
    constructor <;> linarith
  exact no_refinement valid candidate fun {C} hc =>
    descend valid candidate covered near small valid.1 candidate.1 C hc (valid.mem hc).2

private def liftTips (U : Tree n a) (c : ℝ) : Tree n a :=
  ⟨U.clades,fun C => U.height C + c + if C.card = 1 then c else 0⟩

private lemma lift_valid (w : U.Valid 0) {c : ℝ} (hc : 0 ≤ c) : (liftTips U c).Valid 0 := by
  refine ⟨w.1,?_,w.2.2.1,w.2.2.2.1,w.2.2.2.2.1,w.2.2.2.2.2.1,?_⟩
  · simp only [liftTips]
    split <;> linarith [w.2.1]
  intro C hC B hB ss
  have smaller := card_lt_card ss
  have nonempty := card_pos.mpr (w.mem hC).1
  have h : B.card ≠ 1 := by omega
  have d := (w.depth hC hB ss).1
  simp only [liftTips, ite_eq_right h]
  split <;> constructor <;> intros <;> linarith

private lemma lift_distance (w : U.Valid 0) (c : ℝ) (hne : x ≠ y) :
    (liftTips U c).distance x y = U.distance x y + 2*c := by
  by_cases xa : x = a
  · simp [Tree.distance,xa,liftTips,show a ≠ y from xa ▸ hne]; ring
  by_cases ya : y = a
  · simp [Tree.distance,xa,ya,liftTips]; ring
  obtain ⟨_,hx,hy⟩ := w.ancestor xa ya
  have h := one_lt_card.mpr ⟨x,hx,y,hy,hne⟩
  have same : (liftTips U c).lca x y = U.lca x y := rfl
  simp only [Tree.distance, ite_eq_right hne, ite_eq_right xa, ite_eq_right ya, same]
  simp [liftTips,ne_of_gt h]
  ring

/-- Corollary 4. An exact fit on a covered submask after a uniform
    pendant extension certifies topology for the entire input. -/
theorem anchorCertificate {n : ℕ} {a : Fin n} (T U : Tree n a) (F E : Mask n)
    (D : Distance n) (gap ε c : ℝ) (valid : T.Valid gap) (candidate : U.Valid 0)
    (sub : F ⊆ E) (covered : anchorCover F T) (shift : 0 ≤ c) (small : 3*ε < gap)
    (fit : ∀ x y, x ≠ y → observed F x y → T.distance x y = D x y + 2*c)
    (other : noise E D U.distance ε) : T.clades = U.clades := by
  have w := lift_valid candidate shift
  have near : noise F (liftTips U c).distance T.distance (2*(ε/2)) := by
    intro i j ne o
    have o' : observed E i j := o.imp (fun h => sub h) (fun h => sub h)
    rw [fit i j ne o,lift_distance candidate c ne,add_sub_add_right_eq_sub,abs_sub_comm]
    linarith [other i j ne o']
  exact no_refinement (U := liftTips U c) valid w fun {C} hc =>
    descend valid w covered near (by linarith) valid.1 w.1 C hc (valid.mem hc).2

end IncompleteDistance
