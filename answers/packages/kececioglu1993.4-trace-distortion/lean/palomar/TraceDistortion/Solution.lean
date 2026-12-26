module
public import TraceDistortion.Cut
public import TraceDistortion.Forest
public import TraceDistortion.Barrier
public import TraceDistortion.Reduction
public noncomputable section

namespace TraceDistortionChallenge
open TraceDistortion
open scoped BigOperators

theorem threshold_count (a b : ℕ) :
    (Finset.Ico (min a b) (max a b)).card = gap a b :=
  TraceDistortion.threshold_count a b

theorem shift_count (K d : ℕ) :
    ((Finset.range K).filter fun a => a+d < K).card = K-d :=
  TraceDistortion.shift_count K d

theorem ordered_shift {n r m K : ℕ} (I : Instance n r m) (t : Labels n)
    (s : Fin r → Fin K) (ht : Ordered I t) : Ordered I (shifted I t s) :=
  TraceDistortion.ordered_shift I t s ht

theorem missed_weight (a b : ℕ) (w : ℚ) (hw : 0 ≤ w) :
    w - (if a=b then w else 0) ≤ w * gap a b :=
  TraceDistortion.missed_weight a b w hw

theorem gap_cap (a b H : ℕ) (ha : a ≤ H) (hb : b ≤ H) (w : ℚ) (hw : 0 ≤ w) :
    w * gap a b ≤ (H : ℚ) * (w - (if a=b then w else 0)) :=
  TraceDistortion.gap_cap a b H ha hb w hw

theorem positive_part (K d : ℕ) : (K:ℚ) - d ≤ ((K-d:ℕ):ℚ) :=
  TraceDistortion.positive_part K d

theorem cut_optimum {n r m : ℕ} (I : Instance n r m) (hn : 2 ≤ n)
    (c : Cut n) (hc : ∀ z, cutCost I c ≤ cutCost I z) :
    Ordered I (cutLabel c) ∧ cutCost I c = distortion I (cutLabel c) ∧
    (∀ t, Ordered I t → distortion I (cutLabel c) ≤ distortion I t) ∧
    total I - distortion I (cutLabel c) ≤ score I (cutLabel c) ∧
    (∀ t, Ordered I t → score I t ≤ total I - distortion I (cutLabel c) / (n-1 : ℚ)) :=
  TraceDistortion.cut_optimum I hn c hc

theorem potential_bound {n r m : ℕ} (I : Instance n r m) (t : Labels n)
    (K : ℕ) (hK : 0 < K) :
    total I / K - distortion I t / (K:ℚ)^2 ≤ potential I t K :=
  TraceDistortion.potential_bound I t K hK

theorem shift_rounding {n r m : ℕ} (I : Instance n r m) (t : Labels n)
    (ht : Ordered I t) (K : ℕ) (hK : 0 < K) :
    ∃ s : Fin r → Fin K, Ordered I (shifted I t s) ∧ potential I t K ≤ score I (shifted I t s) :=
  TraceDistortion.shift_rounding I t ht K hK

theorem finite_width {n r m : ℕ} (I : Instance n r m) (t : Labels n)
    (D : ℕ) (hD : ∀ e, edgeGap I t e ≤ D) (K : ℕ) (hK : 0 < K) :
    ∃ k, 0 < k ∧ k ≤ max 1 (2*D) ∧ potential I t K ≤ potential I t k :=
  TraceDistortion.finite_width I t D hD K hK

theorem mean_certificate {n r m : ℕ} (I : Instance n r m) (t : Labels n)
    (ht : Ordered I t) (K : ℕ) (hK : 0 < K) (half : 2*distortion I t ≤ total I*K) :
    ∃ s : Fin r → Fin K, total I / (2*(K:ℚ)) ≤ score I (shifted I t s) :=
  TraceDistortion.mean_certificate I t ht K hK half

theorem length_certificate {n r m : ℕ} (I : Instance n r m) (L : ℕ)
    (lengths : ∀ i, lengthAt I i ≤ L) (hL : 2 ≤ L) :
    ∃ s : Fin r → Fin (2*(L-1)), Ordered I (shifted I (rank I) s) ∧
      total I / (4*((L:ℚ)-1)) ≤ score I (shifted I (rank I) s) :=
  TraceDistortion.length_certificate I L lengths hL

theorem single_position {n r m : ℕ} (I : Instance n r m) (h : ∀ i, lengthAt I i ≤ 1) :
    Ordered I (fun _ => 0) ∧ score I (fun _ => 0) = total I :=
  TraceDistortion.single_position I h

theorem forest_certificate {n r m : ℕ} (I : Instance n r m) (w : Fin r × Fin r → ℚ)
    (pairwise : ∀ ij ∈ rowPairs r, pairBest I ij (w ij)) (hr : 2 ≤ r)
    (F : Finset (Fin r × Fin r)) (hf : Forest F)
    (best : ∀ G, Forest G → ∑ ij ∈ G, w ij ≤ ∑ ij ∈ F, w ij) :
    (∃ t, Ordered I t ∧ ∑ ij ∈ F, w ij ≤ score I t) ∧
    (∀ t, Ordered I t → score I t ≤ ∑ ij ∈ rowPairs r, w ij) ∧
    2 * (∑ ij ∈ rowPairs r, w ij) ≤ r * (∑ ij ∈ F, w ij) ∧
    (∀ (a : ℕ) (cover : Fin a → Finset (Fin r × Fin r)),
      (∀ j, Forest (cover j)) → (∀ ij ∈ rowPairs r, 0 < w ij → ∃ j, ij ∈ cover j) →
      ∑ ij ∈ rowPairs r, w ij ≤ a * (∑ ij ∈ F, w ij)) :=
  TraceDistortion.forest_certificate I w pairwise hr F hf best

theorem raw_weight_barrier (L : ℕ) (hL : 0 < L) (eps : ℝ) (heps : 0 < eps) :
    ∃ k : ℕ, 2 ≤ k ∧ ∃ p : (Fin k × Fin k) → Fin L × Fin L,
      ∀ t : Fin k → Fin L → ℕ, (∀ i, StrictMono (t i)) →
        (randomInstanceHits p t : ℝ) ≤ (1/(L:ℝ)+eps) * (rowPairs k).card :=
  TraceDistortion.raw_weight_barrier L hL eps heps

variable {r m q : ℕ}

theorem grid_order (A : System r m q) (t : Fin r → Fin (2*q) → ℕ) :
    Ordered A.trace (grid t) ↔ ∀ i, StrictMono (t i) :=
  TraceDistortion.grid_order A t

theorem grid_score (A : System r m q) (t : Fin r → Fin (2*q) → ℕ) :
    score A.trace (grid t) = ∑ e, ∑ h, A.hit t e h :=
  TraceDistortion.grid_score A t

theorem grid_total (A : System r m q) : total A.trace = (q:ℚ) * ∑ e, A.w e :=
  TraceDistortion.grid_total A

theorem block_completeness (A : System r m q) (x : Fin r → ℤ) :
    ∃ t, Ordered A.trace t ∧ score A.trace t = (q:ℚ) * A.value x :=
  TraceDistortion.block_completeness A x

theorem block_soundness (A : System r m q) (hq : 0 < q) (l : Labels (r*(2*q)))
    (hl : Ordered A.trace l) :
    ∃ x : Fin r → Fin (2*q), score A.trace l ≤ 4 * q * A.value (fun i => (x i).val) :=
  TraceDistortion.block_soundness A hq l hl

theorem transfer_gap (A : System r m q) (hq : 0 < q) (c s : ℚ) :
    ((∃ x, c ≤ A.value x) → ∃ l, Ordered A.trace l ∧ q*c ≤ score A.trace l) ∧
    ((∀ x, A.value x ≤ s) → ∀ l, Ordered A.trace l → score A.trace l ≤ 4*q*s) :=
  TraceDistortion.transfer_gap A hq c s

theorem block_compatible (A : System r m q)
    (h : ∀ e f, A.u e = A.u f → A.v e = A.v f → A.a e = A.a f ∧ A.b e = A.b f) :
    Compatible A.trace :=
  TraceDistortion.block_compatible A h

theorem mode_loss {D : Type} [Fintype D] [DecidableEq D] (mass : D → ℚ) (hn : ∀ d, 0 ≤ mass d)
    (mode : D) (hm : ∀ d, mass d ≤ mass mode) (z : D) :
    2*mass z - (∑ d, mass d) ≤ if z = mode then mass mode else 0 :=
  TraceDistortion.mode_loss mass hn mode hm z

theorem gap_separation (A : System r m q) (hq : 0 < q) (c s ρ : ℚ)
    (hρ : 0 < ρ) (gap' : 4*s < ρ*c) (l : Labels (r*(2*q))) (hl : Ordered A.trace l)
    (apx : ∀ t, Ordered A.trace t → ρ * score A.trace t ≤ score A.trace l) :
    ((∃ x, c ≤ A.value x) → 4*q*s < score A.trace l) ∧
    ((∀ x, A.value x ≤ s) → score A.trace l ≤ 4*q*s) :=
  TraceDistortion.gap_separation A hq c s ρ hρ gap' l hl apx

end TraceDistortionChallenge
