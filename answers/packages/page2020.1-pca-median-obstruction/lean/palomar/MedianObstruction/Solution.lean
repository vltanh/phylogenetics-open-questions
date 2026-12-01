import MedianObstruction.Canonical

namespace MedianObstructionChallenge
open MedianObstruction

theorem full_median_lower (H k h r s : ℝ) (x : Dissimilarity) (d : Fin 5 → ℝ)
    (hd : ∀ i, MetricUpper (fullSample H k h r s i) x (d i)) :
    2 * r + 2 * s + d 0 ≤ total d := by
  exact MedianObstruction.full_median_lower H k h r s x d hd

theorem full_median_attained {h r s : ℝ} (hh : 0 ≤ h) (hr : h ≤ r) (hs : h ≤ s)
    (H k : ℝ) (i : Fin 5) :
    MetricUpper (fullSample H k h r s i) (embed H k (center h))
      ((![0, r, s, r, s] : Fin 5 → ℝ) i) := by
  exact MedianObstruction.full_median_attained hh hr hs H k i

theorem full_unique_median (H k h r s : ℝ) (x : Dissimilarity) (d : Fin 5 → ℝ)
    (hd : ∀ i, MetricUpper (fullSample H k h r s i) x (d i))
    (hopt : total d ≤ 2 * r + 2 * s) :
    ProjectivelyEqual x (embed H k (center h)) := by
  exact MedianObstruction.full_unique_median H k h r s x d hd hopt

theorem full_fit_lower {h r s : ℝ} (hh : 0 ≤ h) (hr : h ≤ r)
    (H k : ℝ) (u v : Dissimilarity) (z : Fin 5 → Dissimilarity) (d : Fin 5 → ℝ)
    (hz : ∀ i, OnFullSegment u v (z i))
    (hd : ∀ i, MetricUpper (fullSample H k h r s i) (z i) (d i)) :
    h ≤ total d := by
  exact MedianObstruction.full_fit_lower hh hr H k u v z d hz hd

theorem full_centered_fit_lower {h r s : ℝ} (hh : 0 ≤ h) (hr : h ≤ r) (hs : h ≤ s)
    (H k : ℝ) (u v : Dissimilarity) (z : Fin 5 → Dissimilarity) (d : Fin 5 → ℝ)
    (hz : ∀ i, OnFullSegment u v (z i))
    (hd : ∀ i, MetricUpper (fullSample H k h r s i) (z i) (d i))
    (hc : OnFullSegment u v (embed H k (center h))) :
    2 * h ≤ total d := by
  exact MedianObstruction.full_centered_fit_lower hh hr hs H k u v z d hz hd hc

theorem full_best_fit_attained {h r s : ℝ} (hh : 0 ≤ h) (hr : h ≤ r) (hrs : r ≤ s)
    (H k : ℝ) :
    (∀ i, OnFullSegment (embed H k (down s)) (embed H k (left s))
      (embed H k (bestFit r s i))) ∧
    (∀ i, MetricUpper (fullSample H k h r s i) (embed H k (bestFit r s i))
      ((![h, 0, 0, 0, 0] : Fin 5 → ℝ) i)) ∧
    total (![h, 0, 0, 0, 0] : Fin 5 → ℝ) = h := by
  exact MedianObstruction.full_best_fit_attained hh hr hrs H k

theorem full_centered_fit_attained {h r s : ℝ} (hh : 0 ≤ h) (hr : h ≤ r) (hrs : r ≤ s)
    (H k : ℝ) :
    (∀ i, OnFullSegment (embed H k (down s)) (embed H k (-s, -h))
      (embed H k (centeredFit h r s i))) ∧
    OnFullSegment (embed H k (down s)) (embed H k (-s, -h)) (embed H k (center h)) ∧
    (∀ i, MetricUpper (fullSample H k h r s i) (embed H k (centeredFit h r s i))
      ((![0, 0, 0, h, h] : Fin 5 → ℝ) i)) ∧
    total (![0, 0, 0, h, h] : Fin 5 → ℝ) = 2 * h := by
  exact MedianObstruction.full_centered_fit_attained hh hr hrs H k

theorem no_optimal_segment_contains_median {h r s : ℝ} (hh : 0 < h) (hr : h ≤ r) (hs : h ≤ s)
    (H k : ℝ) (u v : Dissimilarity) (z : Fin 5 → Dissimilarity) (d : Fin 5 → ℝ)
    (hz : ∀ i, OnFullSegment u v (z i))
    (hd : ∀ i, MetricUpper (fullSample H k h r s i) (z i) (d i))
    (hopt : total d ≤ h) :
    ¬ OnFullSegment u v (embed H k (center h)) := by
  exact MedianObstruction.no_optimal_segment_contains_median hh hr hs H k u v z d hz hd hopt

theorem all_same_binary_topology {H k h r s : ℝ} (hh : 0 < h) (hk : 0 < k)
    (hr : h ≤ r) (hrs : r ≤ s) (hH : k + s < H) (i : Fin 5) :
    BalancedFourTree (fullSample H k h r s i) := by
  exact MedianObstruction.all_same_binary_topology hh hk hr hrs hH i

theorem extended_fit_lower {ι : Type*} {h r s : ℝ} (hh : 0 ≤ h) (hr : h ≤ r)
    (H k : ℝ) (b : ι → ℝ) (u v : Extended ι) (z : Fin 5 → Extended ι) (d : Fin 5 → ℝ)
    (hz : ∀ i, OnExtendedSegment u v (z i))
    (hd : ∀ i, ExtendedUpper (extend (fullSample H k h r s i) b) (z i) (d i)) :
    h ≤ total d := by
  exact MedianObstruction.extended_fit_lower hh hr H k b u v z d hz hd

theorem extended_centered_fit_lower {ι : Type*} {h r s : ℝ}
    (hh : 0 ≤ h) (hr : h ≤ r) (hs : h ≤ s)
    (H k : ℝ) (b : ι → ℝ) (u v : Extended ι) (z : Fin 5 → Extended ι) (d : Fin 5 → ℝ)
    (hz : ∀ i, OnExtendedSegment u v (z i))
    (hd : ∀ i, ExtendedUpper (extend (fullSample H k h r s i) b) (z i) (d i))
    (hc : OnExtendedSegment u v (extend (embed H k (center h)) b)) :
    2 * h ≤ total d := by
  exact MedianObstruction.extended_centered_fit_lower hh hr hs H k b u v z d hz hd hc

theorem extended_unique_median {ι : Type*} (H k h r s : ℝ) (b : ι → ℝ)
    (x : Extended ι) (d : Fin 5 → ℝ)
    (hd : ∀ i, ExtendedUpper (extend (fullSample H k h r s i) b) x (d i))
    (hopt : total d ≤ 2 * r + 2 * s) :
    ExtendedEqual x (extend (embed H k (center h)) b) := by
  exact MedianObstruction.extended_unique_median H k h r s b x d hd hopt

theorem extended_median_attained {ι : Type*} {h r s : ℝ}
    (hh : 0 ≤ h) (hr : h ≤ r) (hs : h ≤ s) (H k : ℝ) (b : ι → ℝ) (i : Fin 5) :
    ExtendedUpper (extend (fullSample H k h r s i) b) (extend (embed H k (center h)) b)
      ((![0, r, s, r, s] : Fin 5 → ℝ) i) := by
  exact MedianObstruction.extended_median_attained hh hr hs H k b i

theorem extended_best_fit_attained {ι : Type*} {h r s : ℝ}
    (hh : 0 ≤ h) (hr : h ≤ r) (hrs : r ≤ s) (H k : ℝ) (b : ι → ℝ) :
    (∀ i, OnExtendedSegment (extend (embed H k (down s)) b) (extend (embed H k (left s)) b)
      (extend (embed H k (bestFit r s i)) b)) ∧
    (∀ i, ExtendedUpper (extend (fullSample H k h r s i) b)
      (extend (embed H k (bestFit r s i)) b) ((![h, 0, 0, 0, 0] : Fin 5 → ℝ) i)) ∧
    total (![h, 0, 0, 0, 0] : Fin 5 → ℝ) = h := by
  exact MedianObstruction.extended_best_fit_attained hh hr hrs H k b

theorem extended_centered_fit_attained {ι : Type*} {h r s : ℝ}
    (hh : 0 ≤ h) (hr : h ≤ r) (hrs : r ≤ s) (H k : ℝ) (b : ι → ℝ) :
    (∀ i, OnExtendedSegment (extend (embed H k (down s)) b) (extend (embed H k (-s, -h)) b)
      (extend (embed H k (centeredFit h r s i)) b)) ∧
    OnExtendedSegment (extend (embed H k (down s)) b) (extend (embed H k (-s, -h)) b)
      (extend (embed H k (center h)) b) ∧
    (∀ i, ExtendedUpper (extend (fullSample H k h r s i) b)
      (extend (embed H k (centeredFit h r s i)) b) ((![0, 0, 0, h, h] : Fin 5 → ℝ) i)) ∧
    total (![0, 0, 0, h, h] : Fin 5 → ℝ) = 2 * h := by
  exact MedianObstruction.extended_centered_fit_attained hh hr hrs H k b

theorem graft_new_triple {H : ℝ} {core : ℕ → ℕ → ℝ}
    (hcore : ∀ i j, i < 4 → j < 4 → core i j ≤ H)
    {i j k : ℕ} (hij : i < j) (hjk : j < k) (hk : 4 ≤ k) :
    graftDistance H core i k = graftDistance H core j k ∧
    graftDistance H core i j < graftDistance H core i k := by
  exact MedianObstruction.graft_new_triple hcore hij hjk hk

theorem extended_best_fit_canonical {ι : Type*} {h r s : ℝ}
    (hh : 0 ≤ h) (hr : h ≤ r) (hrs : r ≤ s) (H k : ℝ) (B : ι → ℝ) (i : Fin 5) :
    CanonicalProjection (extend (embed H k (down s)) B) (extend (embed H k (left s)) B)
      (extend (fullSample H k h r s i) B) (extend (embed H k (bestFit r s i)) B) := by
  exact MedianObstruction.extended_best_fit_canonical hh hr hrs H k B i

theorem extended_centered_fit_canonical {ι : Type*} {h r s : ℝ}
    (hh : 0 ≤ h) (hr : h ≤ r) (hrs : r ≤ s) (H k : ℝ) (B : ι → ℝ) (i : Fin 5) :
    CanonicalProjection (extend (embed H k (down s)) B) (extend (embed H k (-s, -h)) B)
      (extend (fullSample H k h r s i) B) (extend (embed H k (centeredFit h r s i)) B) := by
  exact MedianObstruction.extended_centered_fit_canonical hh hr hrs H k B i

end MedianObstructionChallenge
