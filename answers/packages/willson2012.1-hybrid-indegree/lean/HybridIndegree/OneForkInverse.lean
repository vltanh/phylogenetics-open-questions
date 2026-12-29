module

public import HybridIndegree.OneForkKernel
public import HybridIndegree.Unknown

@[expose] public section

noncomputable section

namespace HybridIndegree.OneFork

variable {A : ParentLaw graph} {w : V → ℝ} {K : KernelMatrix 10}

lemma last_row (C : Covariance graph A w K) (i : V) (hi : i < 9) :
    K i 10 = A.probability 9 2 * K i 2 + A.probability 9 3 * K i 3 +
      A.probability 9 4 * K i 4 := by
  rw [C.normal_parent_average (v := 10) (p := 9) rfl
        (fun h => (not_le_of_gt (lt_trans hi (by decide))) (graph.ancestor_le h)),
      C.earlier i 9 hi]
  rw [show graph.parents 9 = {2, 3, 4} from rfl]
  norm_num [← add_assoc]

lemma parameters (C : Covariance graph A w K)
    (pos : ∀ v, graph.Normal v → 0 < w v)
    (obs : ∀ i ∈ oneForkObserved, ∀ j ∈ oneForkObserved,
      K i j = table (1 / 4) i j) :
    A.probability 9 2 = 1 / 2 ∧ 1 / 8 < A.probability 9 3 ∧ 1 / 8 < A.probability 9 4 ∧
    A.probability 9 4 = 1 / 2 - A.probability 9 3 := by
  have leaf {i j p : V} (hi : i = 5 ∨ i = 7 ∨ i = 8) (hne : j ≠ i)
      (hp : graph.parents j = {p}) (hj : 5 ≤ j) : K i p = K i j := by
    apply (C.normal_parent_average hp (blocked hne ?_)).symm
    have small : ∀ u : V, u = 5 ∨ u = 7 ∨ u = 8 → ∀ a ∈ oneForkParents u, a < 5 := by
      decide
    exact fun a ha => lt_of_lt_of_le (small i hi a ha) hj
  have ha := last_row C 5 (by decide)
  rw [leaf (i := 5) (j := 6) (p := 2) (by decide) (by decide) rfl (by decide),
      leaf (i := 5) (j := 7) (p := 3) (by decide) (by decide) rfl (by decide),
      leaf (i := 5) (j := 8) (p := 4) (by decide) (by decide) rfl (by decide)] at ha
  have hb := last_row C 7 (by decide)
  rw [leaf (i := 7) (j := 6) (p := 2) (by decide) (by decide) rfl (by decide),
      C.symmetric 7 3, C.normal_path_self (a := 3) (x := 7) (.tail .refl rfl),
      leaf (i := 7) (j := 8) (p := 4) (by decide) (by decide) rfl (by decide)] at hb
  have hc := last_row C 8 (by decide)
  rw [leaf (i := 8) (j := 6) (p := 2) (by decide) (by decide) rfl (by decide),
      leaf (i := 8) (j := 7) (p := 3) (by decide) (by decide) rfl (by decide),
      C.symmetric 8 4, C.normal_path_self (a := 4) (x := 8) (.tail .refl rfl)] at hc
  have h7 := C.normal_weight (v := 7) (p := 3) rfl
  have h8 := C.normal_weight (v := 8) (p := 4) rfl
  have h7p := pos 7 (by unfold Network.Normal; decide)
  have h8p := pos 8 (by unfold Network.Normal; decide)
  have hsum := A.normalized 9 (by decide)
  rw [show graph.parents 9 = {2, 3, 4} from rfl] at hsum
  norm_num at hsum
  simp only [oneForkObserved, Finset.mem_insert, Finset.mem_singleton] at obs
  norm_num [obs, table, min_def, max_def, entry] at ha hb hc h7 h8
  have hbp := A.positive 9 3 (by decide)
  have hcp := A.positive 9 4 (by decide)
  refine ⟨by linarith, ?_, ?_, by linarith⟩
  · linarith [mul_pos hbp (show 0 < 2 - K 3 3 by linarith)]
  · linarith [mul_pos hcp (show 0 < 2 - K 4 4 by linarith)]

lemma complete (s : ForkInterval) (hw : AdmissibleWeight graph w)
    (hpos : ∀ v, graph.Normal v → 0 < w v)
    (hobs : ∀ i ∈ oneForkObserved, ∀ j ∈ oneForkObserved,
      treeAverageDistance graph A w i j =
      treeAverageDistance graph (law s) (oneForkWeight s.val) i j) :
    ∃! t : ForkInterval, w = oneForkWeight t.val ∧
      ∀ v p, p ∈ graph.parents v → A.probability v p = oneForkProbability t.val v p := by
  let k := kernel graph A w
  let o : ForkInterval := ⟨1 / 4, by norm_num⟩
  have ck : Covariance graph A w k := kernel_covariance _ _ _
  have hd : ∀ i ∈ oneForkObserved, ∀ j ∈ oneForkObserved,
      distance k i j = distance (table o.val) i j := by
    intro i hi j hj
    rw [← displayed, ← unchanged s o i hi j hj, ← hobs i hi j hj,
      treeAverageDistance_eq graph A w hw.root]
  have hk : ∀ i ∈ oneForkObserved, ∀ j ∈ oneForkObserved, k i j = table o.val i j := by
    intro i hi j hj
    rw [ck.covariance_from_distance hw.root, (certificate o).covariance_from_distance
      (admissible o).root, hd 0 (by decide) i hi, hd 0 (by decide) j hj, hd i hi j hj]
  obtain ⟨ha, hb, hc, hs⟩ := parameters ck hpos hk
  let t : ForkInterval := ⟨A.probability 9 3, hb, by linarith⟩
  have he : ∀ v p, p ∈ graph.parents v → A.probability v p = (law t).probability v p := by
    intro v p hp
    by_cases hv : v = 9
    · subst v
      rw [show graph.parents 9 = {2, 3, 4} from rfl] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact ha
      · exact rfl
      · exact hs
    · have single : ∀ u r, u ≠ 9 → r ∈ graph.parents u → graph.parents u = {r} := by
        decide
      rw [ParentLaw.singleton graph A (single v p hv hp),
        ParentLaw.singleton graph (law t) (single v p hv hp)]
  refine ⟨t, ⟨?_, he⟩, ?_⟩
  · apply normal.weights_identifiable A hw (admissible t) ck
      ((certificate t).change_parent_law (fun v p hp => (he v p hp).symm))
    intro i hi j hj
    rw [hd i hi j hj, distance, distance, observed o t i hi i hi,
      observed o t j hj j hj, observed o t i hi j hj]
  · intro u hu
    exact Subtype.ext (hu.2 9 3 (by decide)).symm

end HybridIndegree.OneFork
