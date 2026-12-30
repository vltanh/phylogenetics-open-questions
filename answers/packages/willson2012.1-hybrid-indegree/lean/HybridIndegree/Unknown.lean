module

public import HybridIndegree.UnknownDefs
public import HybridIndegree.Positive

@[expose] public section

namespace HybridIndegree

open Finset
open scoped Matrix

variable {n : ℕ}

lemma observedCovariance_eq {N : Network n} {A : ParentLaw N}
    {w : Vertex n → ℝ} {K : KernelMatrix n}
    (C : Covariance N A w K) (hw0 : w 0 = 0) (u v : Vertex n) :
    observedCovariance (distance K) u v = K u v :=
  (C.covariance_from_distance hw0 u v).symm

namespace ObservationSystem

variable {G : NormalNetwork n} {h : Vertex n} (S : ObservationSystem G h)

/-- Every external observation gives an observable linear equation in the
inheritance probabilities. A none row gives their normalization. -/
theorem moment_equation {A : ParentLaw G.toNetwork} {w : Vertex n → ℝ}
    {K : KernelMatrix n} (C : Covariance G.toNetwork A w K)
    (hw0 : w 0 = 0) (hh : 2 ≤ (G.parents h).card) :
    S.matrix (distance K) *ᵥ (fun p => A.probability h p.val) =
      S.target (distance K) := by
  have hnonempty : (G.parents h).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p₀, hp₀⟩ := hnonempty
  have hh0 := G.toNetwork.parent_ne_root hp₀
  funext i
  cases hr : S.row i with
  | none =>
    simp only [matrix, Matrix.of_apply, target, hr, Matrix.mulVec, dotProduct, one_mul]
    rw [Finset.sum_coe_sort (G.parents h) (fun p => A.probability h p)]
    exact A.normalized h hh0
  | some z =>
    have hz := S.external i z hr
    have hnot : ¬G.toNetwork.Ancestor h z :=
      fun hh => hz p₀ hp₀ ((G.toNetwork.ancestor_of_parent hp₀).trans hh)
    simp only [matrix, Matrix.of_apply, target, hr, Matrix.mulVec, dotProduct,
      observedCovariance_eq C hw0]
    rw [C.normal_path_other S.descendantPath hnot, C.parent_average hnot]
    trans ∑ p : ParentIndex G.toNetwork h, A.probability h p.val * K z p.val
    · apply Finset.sum_congr rfl
      intro p hp
      rw [C.normal_path_other (S.parentPath p) (hz p.val p.property)]
      ring
    · exact Finset.sum_coe_sort (G.parents h)
        (fun p => A.probability h p * K z p)

theorem recover_eq {A : ParentLaw G.toNetwork} {w : Vertex n → ℝ}
    {K : KernelMatrix n} (C : Covariance G.toNetwork A w K)
    (hw0 : w 0 = 0) (hh : 2 ≤ (G.parents h).card)
    (hdet : (S.matrix (distance K)).det ≠ 0) :
    S.recover (distance K) = fun p => A.probability h p.val := by
  rw [recover, ← S.moment_equation C hw0 hh, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]

lemma matrix_congr {d d' : Vertex n → Vertex n → ℝ}
    (he : ∀ x ∈ G.observed, ∀ y ∈ G.observed, d x y = d' x y) :
    S.matrix d = S.matrix d' := by
  funext i j
  cases hr : S.row i with
  | none => simp [matrix, hr]
  | some z =>
    simp only [matrix, Matrix.of_apply, hr, observedCovariance]
    rw [he 0 G.rootObserved z (S.rowObserved i z hr),
      he 0 G.rootObserved _ (S.parentObserved j),
      he z (S.rowObserved i z hr) _ (S.parentObserved j)]

lemma target_congr {d d' : Vertex n → Vertex n → ℝ}
    (he : ∀ x ∈ G.observed, ∀ y ∈ G.observed, d x y = d' x y) :
    S.target d = S.target d' := by
  funext i
  cases hr : S.row i with
  | none => simp [target, hr]
  | some z =>
    simp only [target, hr, observedCovariance]
    rw [he 0 G.rootObserved z (S.rowObserved i z hr),
      he 0 G.rootObserved _ S.descendantObserved,
      he z (S.rowObserved i z hr) _ S.descendantObserved]

lemma recover_congr {d d' : Vertex n → Vertex n → ℝ}
    (he : ∀ x ∈ G.observed, ∀ y ∈ G.observed, d x y = d' x y) :
    S.recover d = S.recover d' := by
  rw [recover, recover, S.matrix_congr he, S.target_congr he]

end ObservationSystem

namespace Covariance

lemma change_parent_law {N : Network n} {A A' : ParentLaw N}
    {w : Vertex n → ℝ} {K : KernelMatrix n} (C : Covariance N A w K)
    (he : ∀ v p, p ∈ N.parents v → A.probability v p = A'.probability v p) :
    Covariance N A' w K where
  symmetric := C.symmetric
  diagonal v := by
    rw [C.diagonal]
    congr 1
    apply Finset.sum_congr rfl
    intro p hp
    rw [he v p hp]
  earlier u v huv := by
    rw [C.earlier u v huv]
    apply Finset.sum_congr rfl
    intro p hp
    rw [he v p hp]

end Covariance

namespace NormalNetwork

theorem parameters_identifiable_of_observed_rank (G : NormalNetwork n)
    (A A' : ParentLaw G.toNetwork) {w w' : Vertex n → ℝ}
    {K K' : KernelMatrix n}
    (hw : AdmissibleWeight G.toNetwork w) (hw' : AdmissibleWeight G.toNetwork w')
    (C : Covariance G.toNetwork A w K) (C' : Covariance G.toNetwork A' w' K')
    (S : ∀ h, 2 ≤ (G.parents h).card → ObservationSystem G h)
    (hdet : ∀ h hh, ((S h hh).matrix (distance K)).det ≠ 0)
    (hobs : ∀ x ∈ G.observed, ∀ y ∈ G.observed, distance K x y = distance K' x y) :
    w = w' ∧ ∀ h p, p ∈ G.parents h → A.probability h p = A'.probability h p := by
  have hprob : ∀ h p, p ∈ G.parents h → A.probability h p = A'.probability h p := by
    intro h p hp
    by_cases hsingle : (G.parents h).card = 1
    · obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hsingle
      have hpq : p = q := by simpa [hq] using hp
      subst p
      rw [ParentLaw.singleton G.toNetwork A hq, ParentLaw.singleton G.toNetwork A' hq]
    · have hcard : 0 < (G.parents h).card := Finset.card_pos.mpr ⟨p, hp⟩
      have hh : 2 ≤ (G.parents h).card := by omega
      have hdet' : ((S h hh).matrix (distance K')).det ≠ 0 := by
        rw [← (S h hh).matrix_congr hobs]
        exact hdet h hh
      have he := (S h hh).recover_congr hobs
      rw [(S h hh).recover_eq C hw.root hh (hdet h hh),
        (S h hh).recover_eq C' hw'.root hh hdet'] at he
      exact congrFun he ⟨p, hp⟩
  refine ⟨?_, hprob⟩
  exact G.weights_identifiable A hw hw' C
    (C'.change_parent_law (fun v p hp => (hprob v p hp).symm)) hobs

end NormalNetwork

/-- Joint identifiability from a nonsingular matrix calculated only from
observed tree-average distances and graph-certified external witnesses. -/
theorem unknown_inheritance_from_observed_rank {n : ℕ} (G : NormalNetwork n)
    (A A' : ParentLaw G.toNetwork) {w w' : Vertex n → ℝ}
    (hw : AdmissibleWeight G.toNetwork w) (hw' : AdmissibleWeight G.toNetwork w')
    (S : ∀ h, 2 ≤ (G.parents h).card → ObservationSystem G h)
    (hdet : ∀ h hh, ((S h hh).matrix (treeAverageDistance G.toNetwork A w)).det ≠ 0)
    (hobs : ∀ x ∈ G.observed, ∀ y ∈ G.observed,
      treeAverageDistance G.toNetwork A w x y = treeAverageDistance G.toNetwork A' w' x y) :
    w = w' ∧ ∀ h p, p ∈ G.parents h → A.probability h p = A'.probability h p := by
  have hd : treeAverageDistance G.toNetwork A w = distance (kernel G.toNetwork A w) := by
    funext x y
    exact treeAverageDistance_eq G.toNetwork A w hw.root x y
  have hd' : treeAverageDistance G.toNetwork A' w' = distance (kernel G.toNetwork A' w') := by
    funext x y
    exact treeAverageDistance_eq G.toNetwork A' w' hw'.root x y
  apply G.parameters_identifiable_of_observed_rank A A' hw hw'
    (kernel_covariance G.toNetwork A w) (kernel_covariance G.toNetwork A' w') S
  · simpa only [hd] using hdet
  · simpa only [hd, hd'] using hobs

/-- The explicit inverse recovers inheritance from the actual displayed-tree
distance map whenever its observable determinant is nonzero. -/
theorem external_rows_recover_inheritance {n : ℕ} {G : NormalNetwork n} {h : Vertex n}
    (A : ParentLaw G.toNetwork) {w : Vertex n → ℝ}
    (hw : AdmissibleWeight G.toNetwork w) (hh : 2 ≤ (G.parents h).card)
    (S : ObservationSystem G h)
    (hdet : (S.matrix (treeAverageDistance G.toNetwork A w)).det ≠ 0) :
    S.recover (treeAverageDistance G.toNetwork A w) = fun p => A.probability h p.val := by
  have hd : treeAverageDistance G.toNetwork A w = distance (kernel G.toNetwork A w) := by
    funext x y
    exact treeAverageDistance_eq G.toNetwork A w hw.root x y
  rw [hd] at hdet ⊢
  exact S.recover_eq (kernel_covariance G.toNetwork A w) hw.root hh hdet

end HybridIndegree
