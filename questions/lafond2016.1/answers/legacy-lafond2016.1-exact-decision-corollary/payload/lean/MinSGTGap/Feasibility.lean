import MinSGTGap.Normalization

namespace MinSGTGap
variable {A : Type*} [DecidableEq A]

theorem dummyChain_valid (n : ℕ) : Valid (dummyChain n) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨valid_map (fun p : Path => false :: p) (by intro p q h; exact (List.cons.inj h).2) _ ih,
      trivial,?_⟩
    apply Finset.disjoint_left.mpr
    intro p hp hleaf
    have heq : p = [true] := by simpa [leaves] using hleaf
    subst p
    rcases (leaves_map_iff _ _ [true]).mp hp with ⟨q,_,hbad⟩
    cases hbad

theorem dummyTree_valid (n : ℕ) : Valid (dummyTree n) := by
  have hinj (b : Bool) : Function.Injective (fun p : Path => b :: p) := by
    intro p q h; exact (List.cons.inj h).2
  refine ⟨valid_map _ (hinj false) _ (dummyChain_valid n),
    valid_map _ (hinj true) _ (dummyChain_valid n),?_⟩
  apply Finset.disjoint_left.mpr
  intro p hp hq
  rcases (leaves_map_iff _ _ p).mp hp with ⟨r,_,hr⟩
  rcases (leaves_map_iff _ _ p).mp hq with ⟨s,_,hs⟩
  have hbad : (false : Bool) = true := (List.cons.inj (hr.trans hs.symm)).1
  cases hbad

theorem dummyChain_anchor (n : ℕ) : [true] ∈ leaves (dummyChain n) := by
  cases n with
  | zero => simp [dummyChain,leaves]
  | succ n => exact Finset.mem_union.mpr (Or.inr (by simp [leaves]))

theorem dummy_anchor (n : ℕ) : dummyAnchor ∈ leaves (dummyTree n) := by
  apply Finset.mem_union.mpr
  apply Or.inl
  exact (leaves_map_iff _ _ dummyAnchor).mpr ⟨[true],dummyChain_anchor n,rfl⟩

theorem internalCount_map {B : Type*} (f : A → B) (t : Tree A) :
    internalCount (mapLeaves f t) = internalCount t := by
  induction t with
  | leaf a => rfl
  | fork l r ihl ihr => simp [mapLeaves,internalCount,ihl,ihr]

theorem dummyChain_size (n : ℕ) : internalCount (dummyChain n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [dummyChain,internalCount,internalCount_map,ih]

theorem dummyTree_size (n : ℕ) : (leaves (dummyTree n)).card = 2*(n+1) := by
  rw [← leaf_count (dummyTree n) (dummyTree_valid n)]
  simp only [dummyTree,internalCount,internalCount_map,dummyChain_size]
  omega

theorem completedTree_valid (n : ℕ) (t : Tree A) (ht : Valid t) : Valid (completedTree n t) := by
  refine ⟨valid_map Sum.inl Sum.inl_injective t ht,
    valid_map Sum.inr Sum.inr_injective (dummyTree n) (dummyTree_valid n),?_⟩
  apply Finset.disjoint_left.mpr
  intro x hx hy
  rcases (leaves_map_iff Sum.inl t x).mp hx with ⟨a,_,ha⟩
  rcases (leaves_map_iff Sum.inr (dummyTree n) x).mp hy with ⟨p,_,hp⟩
  have hbad := ha.trans hp.symm
  cases hbad

theorem completedTree_dummy (n : ℕ) (t : Tree A) : DisplaysDummy (completedTree n t) (dummyTree n) := by
  exact ⟨dummyTree n,by simp only [completedTree,prune,prune_left,prune_right],sameTree_refl _⟩

variable {V : Type*} [DecidableEq V] [Fintype V]

theorem full_leaves_eq_univ (t : Tree (V × Bool)) (h : ∀ v b, (v,b) ∈ leaves t) :
    leaves t = Finset.univ := by
  apply Finset.ext
  intro a
  simp [h a.1 a.2]

theorem completedTree_feasible (H : SimpleGraph V) (n : ℕ) (v₀ : V)
    (t : Tree (V × Bool)) (ht : Valid t) (hfull : ∀ v b, (v,b) ∈ leaves t)
    (hg : GraphConsistent H t) : FullFeasible H n v₀ (completedTree n t) := by
  have hleaves := full_leaves_eq_univ t hfull
  have hv := completedTree_valid n t ht
  have hleaf : leaves (completedTree n t) = (Finset.univ : Finset (V × Bool)).image Sum.inl ∪
      (leaves (dummyTree n)).image Sum.inr := by
    simp only [completedTree,leaves,leaves_map,hleaves]
  have hdis : Disjoint ((Finset.univ : Finset (V × Bool)).image (Sum.inl : V × Bool → Sum (V × Bool) Path))
      ((leaves (dummyTree n)).image Sum.inr) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    rcases Finset.mem_image.mp hx with ⟨a,_,ha⟩
    rcases Finset.mem_image.mp hy with ⟨p,_,hp⟩
    have hbad := ha.trans hp.symm
    cases hbad
  have ha : Sum.inl (v₀,false) ∈ (Finset.univ : Finset (V × Bool)).image (Sum.inl : V × Bool → Sum (V × Bool) Path) :=
    Finset.mem_image.mpr ⟨(v₀,false),Finset.mem_univ _,rfl⟩
  have hz : Sum.inr dummyAnchor ∈ (leaves (dummyTree n)).image (Sum.inr : Path → Sum (V × Bool) Path) :=
    Finset.mem_image.mpr ⟨dummyAnchor,dummy_anchor n,rfl⟩
  have hsplit : RootSplit (completedTree n t)
      ((Finset.univ : Finset (V × Bool)).image Sum.inl) ((leaves (dummyTree n)).image Sum.inr) :=
    ⟨mapLeaves Sum.inl t,mapLeaves Sum.inr (dummyTree n),rfl,
      Or.inl ⟨by rw [leaves_map,hleaves],by rw [leaves_map]⟩⟩
  refine ⟨hv,hleaf,(anchors_iff_rootSplit _ _ _ _ _ hv hleaf hdis ha hz).mpr hsplit,
    completedTree_dummy n t,?_⟩
  intro v w hedge b
  exact (displays_join_left t (dummyTree n) (v,false) (v,true) (w,b)).mpr (hg v w hedge b)

/-- Full forest semantics imply a concrete old-gene tree with exactly the
same candidate cost. This includes rooted-triplet and fixed-dummy inputs. -/
theorem feasible_normalization (H : SimpleGraph V) (n : ℕ) (v₀ : V)
    (address : V × Bool → Path) (u : Tree (Sum (V × Bool) Path))
    (hu : FullFeasible H n v₀ u) :
    ∃ t : Tree (V × Bool), Valid t ∧ (∀ v b, (v,b) ∈ leaves t) ∧ GraphConsistent H t ∧
      dlCost (fullAddress (n+1) address) u = dlCost (fullAddress (n+1) address) (completedTree n t) := by
  rcases candidate_normalization (fullAddress (n+1) address) Finset.univ n u (v₀,false) dummyAnchor
    hu.1 hu.2.1 (Finset.mem_univ _) (dummy_anchor n) hu.2.2.1 hu.2.2.2.1 with
    ⟨t,ht,hleaves,hcost,htriples⟩
  refine ⟨t,ht,(by intro v b; rw [hleaves]; exact Finset.mem_univ _),?_,hcost⟩
  intro v w hedge b
  exact (htriples (v,false) (v,true) (w,b)).mp (hu.2.2.2.2 v w hedge b)

end MinSGTGap
