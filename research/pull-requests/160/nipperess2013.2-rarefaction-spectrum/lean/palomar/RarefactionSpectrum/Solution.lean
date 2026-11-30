import RarefactionSpectrum.Main


namespace RarefactionSpectrumChallenge
open Finset RarefactionSpectrum RarefactionSpectrum.Shape

theorem expected_rooted {α ε : Type*} [DecidableEq α]
    (U : Finset α) (E : Finset ε) (A : ε → Finset α) (length : ε → ℝ)
    (hA : ∀ e ∈ E, A e ⊆ U) (m : ℕ) (hm : m ≤ U.card) :
    sampleMean U m (rootedPD E A length) =
      ∑ e ∈ E, length e * rootedKernel U.card (A e).card m := by
  exact RarefactionSpectrum.expected_rooted U E A length hA m hm

theorem expected_unrooted {α ε : Type*} [DecidableEq α]
    (U : Finset α) (E : Finset ε) (A : ε → Finset α) (length : ε → ℝ)
    (hA : ∀ e ∈ E, A e ⊆ U) (m : ℕ) (hm0 : 0 < m) (hm : m ≤ U.card) :
    sampleMean U m (unrootedPD U E A length) =
      ∑ e ∈ E, length e * unrootedKernel U.card (A e).card m := by
  exact RarefactionSpectrum.expected_unrooted U E A length hA m hm0 hm

theorem rooted_sample_spectrum {α ε : Type*} [DecidableEq α]
    (U : Finset α) (E : Finset ε) (A : ε → Finset α) (length : ε → ℝ)
    (hA : ∀ e ∈ E, A e ⊆ U ∧ (A e).Nonempty)
    (m : ℕ) (hm : m ≤ U.card) :
    sampleMean U m (rootedPD E A length) =
      rootedCurve U.card (rootedSpectrum U E A length) m := by
  exact RarefactionSpectrum.rooted_sample_spectrum U E A length hA m hm

theorem unrooted_sample_spectrum {α ε : Type*} [DecidableEq α]
    (U : Finset α) (E : Finset ε) (A : ε → Finset α) (length : ε → ℝ)
    (h : ℕ) (hA : ∀ e ∈ E, A e ⊆ U ∧ (A e).Nonempty ∧ (U \ A e).Nonempty)
    (hbound : ∀ e ∈ E, min (A e).card (U.card-(A e).card) ≤ h)
    (m : ℕ) (hm0 : 0 < m) (hm : m ≤ U.card) :
    sampleMean U m (unrootedPD U E A length) =
      unrootedCurve U.card h (unrootedSpectrum U E A length) m := by
  exact RarefactionSpectrum.unrooted_sample_spectrum U E A length h hA hbound m hm0 hm

theorem recover_transform (n : ℕ) (w : ℕ → ℝ) :
    ∀ c < n, recover n (binomialTransform n w) c = w c := by
  exact RarefactionSpectrum.recover_transform n w

theorem transform_injective (n : ℕ) (u v : ℕ → ℝ)
    (hg : ∀ m < n, binomialTransform n u m = binomialTransform n v m) :
    ∀ c < n, u c = v c := by
  exact RarefactionSpectrum.transform_injective n u v hg

theorem rooted_curve_equivalence (N : ℕ) (u v : ℕ → ℝ) :
    (∀ m, 0 < m → m ≤ N → rootedCurve N u m = rootedCurve N v m) ↔
      (∀ c < N, u c = v c) := by
  exact RarefactionSpectrum.rooted_curve_equivalence N u v

theorem recover_rooted_curve (N : ℕ) (w : ℕ → ℝ) :
    ∀ c < N,
      recover N (fun m => (N.choose m : ℝ) *
        (rootedCurve N w N - rootedCurve N w m)) c = w c := by
  exact RarefactionSpectrum.recover_rooted_curve N w

theorem unrooted_deficit_step (N h j : ℕ) (w : ℕ → ℝ)
    (hhalf : 2*h ≤ N) (hj : j+1 < h) :
    unrootedDeficit N h w (N-(j+1)) =
      (∑ c ∈ range j, w c * ((N-(c+1)).choose (N-(j+1)) : ℝ)) + w j := by
  exact RarefactionSpectrum.unrooted_deficit_step N h j w hhalf hj

theorem unrooted_tail_equivalence (N h : ℕ) (u v : ℕ → ℝ)
    (hN : 0 < N) (hhalf : 2*h ≤ N) :
    (∀ m, N-h < m → m ≤ N → unrootedCurve N h u m = unrootedCurve N h v m) ↔
      (∀ c < h, u c = v c) := by
  exact RarefactionSpectrum.unrooted_tail_equivalence N h u v hN hhalf

theorem unrooted_curve_equivalence (N h : ℕ) (u v : ℕ → ℝ)
    (hN : 0 < N) (hhalf : 2*h ≤ N) :
    (∀ m, 0 < m → m ≤ N → unrootedCurve N h u m = unrootedCurve N h v m) ↔
      (∀ c < h, u c = v c) := by
  exact RarefactionSpectrum.unrooted_curve_equivalence N h u v hN hhalf

theorem positive_linear_collision (h M : ℕ) (hM : M < h)
    (F : (Fin h → ℝ) →ₗ[ℝ] (Fin M → ℝ)) :
    ∃ u v : Fin h → ℝ, (∀ i, 0 < u i) ∧ (∀ i, 0 < v i) ∧ u ≠ v ∧ F u = F v := by
  exact RarefactionSpectrum.positive_linear_collision h M hM F

theorem insufficient_depths (N h M : ℕ) (hM : M < h) (depth : Fin M → ℕ) :
    ∃ u v : Fin h → ℝ, (∀ i, 0 < u i) ∧ (∀ i, 0 < v i) ∧ u ≠ v ∧
      observe N h M depth u = observe N h M depth v := by
  exact RarefactionSpectrum.insufficient_depths N h M hM depth

theorem marked_path_curve (N h : ℕ) (w : ℕ → ℝ) (hN : h ≤ N)
    (m : ℕ) (hm0 : 0 < m) (hm : m ≤ N) :
    sampleMean (range N) m
      (unrootedPD (range N) (range h) (fun c => range (c+1)) w) =
      unrootedCurve N h w m := by
  exact RarefactionSpectrum.marked_path_curve N h w hN m hm0 hm

theorem marked_path_collision (N h M : ℕ) (hhalf : 2*h ≤ N) (hM : M < h)
    (depth : Fin M → ℕ) (hdepth : ∀ j, 0 < depth j ∧ depth j ≤ N) :
    ∃ u v : Fin h → ℝ, (∀ i, 0 < u i) ∧ (∀ i, 0 < v i) ∧ u ≠ v ∧
      ∀ j, sampleMean (range N) (depth j)
        (unrootedPD (range N) (range h) (fun c => range (c+1)) (extend h u)) =
        sampleMean (range N) (depth j)
        (unrootedPD (range N) (range h) (fun c => range (c+1)) (extend h v)) := by
  exact RarefactionSpectrum.marked_path_collision N h M hhalf hM depth hdepth

theorem cutList_sizes (t : Shape) (offset : ℕ) :
    ((cutList t offset).map Finset.card : Multiset ℕ) = sizes t := by
  exact RarefactionSpectrum.Shape.cutList_sizes t offset

theorem rootedMean_is_sampleMean (t : Shape) (m : ℕ) (hm : m ≤ leaves t) :
    sampleMean (range (leaves t)) m (rootedListPD (cutList t 0)) = rootedMean t m := by
  exact RarefactionSpectrum.Shape.rootedMean_is_sampleMean t m hm

theorem unrootedMean_is_sampleMean (t : Shape) (m : ℕ) (hm0 : 0 < m)
    (hm : m ≤ leaves t) :
    sampleMean (range (leaves t)) m
      (unrootedListPD (range (leaves t)) (cutList t 0)) = unrootedMean t m := by
  exact RarefactionSpectrum.Shape.unrootedMean_is_sampleMean t m hm0 hm

theorem growing_ambiguity (k : ℕ) :
    leaves (grow k firstGadget) = 9+k ∧ leaves (grow k secondGadget) = 9+k ∧
    sizes (grow k firstGadget) = sizes (grow k secondGadget) ∧
    (∀ m, rootedMean (grow k firstGadget) m = rootedMean (grow k secondGadget) m ∧
      unrootedMean (grow k firstGadget) m = unrootedMean (grow k secondGadget) m) ∧
    ¬Iso (grow k firstGadget) (grow k secondGadget) := by
  exact RarefactionSpectrum.Shape.growing_ambiguity k

theorem growing_actual_ambiguity (k m : ℕ) (hm0 : 0 < m) (hm : m ≤ 9+k) :
    sampleMean (Finset.range (9+k)) m (rootedListPD (cutList (grow k firstGadget) 0)) =
      sampleMean (Finset.range (9+k)) m (rootedListPD (cutList (grow k secondGadget) 0)) ∧
    sampleMean (Finset.range (9+k)) m
      (unrootedListPD (Finset.range (9+k)) (cutList (grow k firstGadget) 0)) =
      sampleMean (Finset.range (9+k)) m
      (unrootedListPD (Finset.range (9+k)) (cutList (grow k secondGadget) 0)) := by
  exact RarefactionSpectrum.Shape.growing_actual_ambiguity k m hm0 hm

end RarefactionSpectrumChallenge
