module

public import HybridIndegree.Unknown

@[expose] public section

namespace HybridIndegree

variable {n : ℕ}

namespace Network

lemma normal_children_incomparable (N : Network n) {s a b : Vertex n}
    (ha : N.parents a = {s}) (hb : N.parents b = {s}) (hab : a ≠ b) :
    ¬N.Ancestor a b := by
  intro h
  obtain he | hs := N.ancestor_normal_end hb h
  · exact hab he
  · exact (not_le_of_gt (N.earlier a s (by simp [ha]))) (N.ancestor_le hs)

end Network

namespace PrivateForkFamily

variable {G : NormalNetwork n} {h : Vertex n} (F : PrivateForkFamily G h)

lemma fork_parent (i : ParentIndex G.toNetwork h) :
    G.toNetwork.NormalPath (F.fork i) i.val :=
  (F.parentPath i).head (F.parentEdge i)

lemma fork_side (i : ParentIndex G.toNetwork h) :
    G.toNetwork.NormalPath (F.fork i) (F.side i) :=
  (F.sidePath i).head (F.sideEdge i)

lemma forks_incomparable (i j : ParentIndex G.toNetwork h) (hij : i ≠ j) :
    ¬G.toNetwork.Ancestor (F.fork i) (F.fork j) := by
  intro he
  exact F.exclusive i j hij (he.trans (G.toNetwork.normalPath_ancestor (F.fork_parent j)))

/-- The exclusive normal forks imply that the side observations are external;
this property is derived from the graph hypotheses, not postulated. -/
lemma parent_not_ancestor_side (i j : ParentIndex G.toNetwork h) :
    ¬G.toNetwork.Ancestor j.val (F.side i) := by
  by_cases hji : j = i
  · subst j
    have hab := G.toNetwork.normal_children_incomparable
      (F.parentEdge i) (F.sideEdge i) (F.distinct i)
    have hba := G.toNetwork.normal_children_incomparable
      (F.sideEdge i) (F.parentEdge i) (F.distinct i).symm
    have hpb : ¬G.toNetwork.Ancestor i.val (F.sideChild i) := by
      intro he
      exact hab ((G.toNetwork.normalPath_ancestor (F.parentPath i)).trans he)
    have hbp : ¬G.toNetwork.Ancestor (F.sideChild i) i.val :=
      G.toNetwork.normalPath_incomparable (F.parentPath i) hba hab
    exact G.toNetwork.normalPath_incomparable (F.sidePath i) hpb hbp
  · have hjs : ¬G.toNetwork.Ancestor j.val (F.fork i) := by
      intro he
      have hne : j.val ≠ i.val := fun he => hji (Subtype.ext he)
      exact G.noShortcut h j.val i.val j.property i.property hne
        (he.trans (G.toNetwork.normalPath_ancestor (F.fork_parent i)))
    exact G.toNetwork.normalPath_incomparable (F.fork_side i) hjs
      (F.exclusive i j (Ne.symm hji))

/-- Graph-derived observed rows, with automatically existing normal witnesses
for the parents and hybrid. Every row is an actual external observation. -/
noncomputable def observationSystem : ObservationSystem G h where
  parentWitness p := G.witness p.val
  parentObserved p := G.witness_observed p.val
  parentPath p := G.witness_path p.val
  descendant := G.witness h
  descendantObserved := G.witness_observed h
  descendantPath := G.witness_path h
  row i := some (F.side i)
  rowObserved i z hz := by
    have he : F.side i = z := Option.some.inj hz
    rw [← he]
    exact F.sideObserved i
  external i z hz p hp := by
    have he : F.side i = z := Option.some.inj hz
    rw [← he]
    exact F.parent_not_ancestor_side i ⟨p, hp⟩

/-- The entirely observed coefficient matrix is exactly the covariance Gram
matrix of the exclusive fork vertices. -/
theorem matrix_eq {A : ParentLaw G.toNetwork} {w : Vertex n → ℝ}
    {K : KernelMatrix n} (C : Covariance G.toNetwork A w K) (hw0 : w 0 = 0) :
    F.observationSystem.matrix (distance K) = Matrix.of (fun i j => K (F.fork i) (F.fork j)) := by
  funext i j
  change observedCovariance (distance K) (F.side i) (G.witness j.val) = _
  rw [observedCovariance_eq C hw0]
  by_cases hij : i = j
  · subst j
    rw [C.symmetric]
    exact C.fork (F.distinct i) (F.parentEdge i) (F.sideEdge i)
      ((F.parentPath i).trans (G.witness_path i.val)) (F.sidePath i)
  · exact C.normal_paths_cross (F.fork_side i)
      ((F.fork_parent j).trans (G.witness_path j.val))
      (F.forks_incomparable i j hij) (F.forks_incomparable j i (Ne.symm hij))

/-- Positive private incoming weights force the observed matrix to be
positive definite and hence invertible, without an assumed rank condition. -/
theorem matrix_det_pos (A : ParentLaw G.toNetwork) {w : Vertex n → ℝ}
    (hw : AdmissibleWeight G.toNetwork w) (hpos : ∀ i, 0 < w (F.fork i)) :
    (F.observationSystem.matrix (treeAverageDistance G.toNetwork A w)).det > 0 := by
  have hd : treeAverageDistance G.toNetwork A w = distance (kernel G.toNetwork A w) := by
    funext x y
    exact treeAverageDistance_eq G.toNetwork A w hw.root x y
  rw [hd, F.matrix_eq (kernel_covariance G.toNetwork A w) hw.root]
  exact (incomparable_kernel_posDef G.toNetwork A w hw.nonnegative hw.root
    F.fork F.forks_incomparable hpos).det_pos

end PrivateForkFamily

/-- Joint recovery of all inheritance probabilities and arc lengths for
arbitrary-degree normal networks with an exclusive positive private fork
on every incoming hybrid branch. No numerical rank assumption occurs. -/
theorem unknown_inheritance_from_private_forks {n : ℕ} (G : NormalNetwork n)
    (A A' : ParentLaw G.toNetwork) {w w' : Vertex n → ℝ}
    (hw : AdmissibleWeight G.toNetwork w) (hw' : AdmissibleWeight G.toNetwork w')
    (F : ∀ h, 2 ≤ (G.parents h).card → PrivateForkFamily G h)
    (hpos : ∀ h hh i, 0 < w ((F h hh).fork i))
    (hobs : ∀ x ∈ G.observed, ∀ y ∈ G.observed,
      treeAverageDistance G.toNetwork A w x y = treeAverageDistance G.toNetwork A' w' x y) :
    w = w' ∧ ∀ h p, p ∈ G.parents h → A.probability h p = A'.probability h p := by
  apply unknown_inheritance_from_observed_rank G A A' hw hw'
    (fun h hh => (F h hh).observationSystem)
  · intro h hh
    exact ne_of_gt ((F h hh).matrix_det_pos A hw (hpos h hh))
  · exact hobs

end HybridIndegree
