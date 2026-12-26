import CertifiedSampling.Dynamic

namespace CertifiedSamplingChallenge
open CertifiedSampling

section
variable {A : Type*} {S : Finset A} (hS : S.Nonempty) (V : A → Point)

/-- Section 2: standard residuated projection reproved without an oracle. Source-reviewed uncompiled draft. -/
theorem projection_exact (x : Point) :
    InHull S hS V (projection S hS V x) ∧
      ∀ y, InHull S hS V y → CertifiedSampling.dist x (projection S hS V x) ≤ CertifiedSampling.dist x y := by
  exact CertifiedSampling.projection_exact hS V x

end

section
variable {S : Finset ℝ} (hS : S.Nonempty)

/-- Theorem 1: exact cyclic residual including doubled exterior tails. Source-reviewed uncompiled draft. -/
theorem curve_distance (t : ℝ) :
    CertifiedSampling.dist (curve t) (projection S hS curve (curve t)) = residual S hS t := by
  exact CertifiedSampling.curve_distance hS t

end

section
variable {S : Finset ℝ} (hS : S.Nonempty)

/-- Theorem 1: curve point is in the selected hull exactly when selected. Source-reviewed uncompiled draft. -/
theorem curve_membership (t : ℝ) : InHull S hS curve (curve t) ↔ t ∈ S := by
  exact CertifiedSampling.curve_membership hS t

end

section

/-- Theorem 2: weighted zero-loss characterization. Source-reviewed uncompiled draft. -/
theorem loss_zero_iff (D S : Finset ℝ) (hS : S.Nonempty) (w : ℝ → ℝ)
    (hw : ∀ t ∈ D, 0 < w t) : loss D S hS w = 0 ↔ D ⊆ S := by
  exact CertifiedSampling.loss_zero_iff D S hS w hw

end

section

/-- Theorem 2: quantitative lower bound for every selected subset. Source-reviewed uncompiled draft. -/
theorem omission_bound (D S : Finset ℝ) (hS : S.Nonempty) (δ : ℝ)
    (hsep : ∀ t ∈ D, ∀ s ∈ S, t ≠ s → δ ≤ |t-s|) :
    δ * ((D \ S).card : ℝ) ≤ loss D S hS (fun _ => 1) := by
  exact CertifiedSampling.omission_bound D S hS δ hsep

end

section

/-- Theorem 2: explicit enclosing triangle for the entire parameter interval. Source-reviewed uncompiled draft. -/
theorem enclosing_representation {a b t : ℝ} (hat : a ≤ t) (htb : t ≤ b) :
    curve t = combine Finset.univ Finset.univ_nonempty
      (enclosingVertices a b) (enclosingCoefficients b t) := by
  exact CertifiedSampling.enclosing_representation hat htb

end

section

/-- Theorems 2-3: the three synthetic vertices preserve strict order. Source-reviewed uncompiled draft. -/
theorem enclosing_strict {a b : ℝ} (hab : a ≤ b) (hb : b < 0) (i : Fin 3) :
    IsStrictlyOrdered (enclosingVertices a b i) := by
  exact CertifiedSampling.enclosing_strict hab hb i

end

section

/-- Section 3: actual four-taxon ultrametric inequalities. Source-reviewed uncompiled draft. -/
theorem caterpillar_ultrametric (x : Point) (h : IsOrdered x) :
    IsUltrametric (caterpillar x) := by
  exact CertifiedSampling.caterpillar_ultrametric x h

end

section

/-- Equation (7): duplication preserves tropical distance. Source-reviewed uncompiled draft. -/
theorem repeat_distance (x y : Point) :
    dist6 (repeatCoordinates x) (repeatCoordinates y) = CertifiedSampling.dist x y := by
  exact CertifiedSampling.repeat_distance x y

end

section

/-- Equation (7): duplication commutes with tropical combinations. Source-reviewed uncompiled draft. -/
theorem repeat_combination {A : Type*} (S : Finset A) (hS : S.Nonempty)
    (V : A → Point) (coeff : A → ℝ) (c : Fin 6) :
    repeatCoordinates (combine S hS V coeff) c =
      S.sup' hS (fun s => coeff s+repeatCoordinates (V s) c) := by
  exact CertifiedSampling.repeat_combination S hS V coeff c

end

section

/-- Theorem 3: pointwise containment from computed bounds. Source-reviewed uncompiled draft. -/
theorem ordered_enclosing_representation (x : Point) {a b : ℝ}
    (hlower : 2*a ≤ x 0) (hgap : x 0-x 1 ≤ b) (hupper : x 1 ≤ b)
    (hroot : x 2 = 0) :
    x = combine Finset.univ Finset.univ_nonempty
      (enclosingVertices a b) (orderedCoefficients b x) := by
  exact CertifiedSampling.ordered_enclosing_representation x hlower hgap hupper hroot

end

section

/-- Theorem 3: exact triangle for an arbitrary finite strict-topology sample. Source-reviewed uncompiled draft. -/
theorem fixed_topology_triangle {I : Type*} [Fintype I] [Nonempty I] (U : I → Point)
    (hstrict : ∀ i, IsStrictlyOrdered (U i)) (hroot : ∀ i, U i 2 = 0) :
    (∀ i, U i = combine Finset.univ Finset.univ_nonempty
      (enclosingVertices (sampleLower U) (sampleUpper U))
      (orderedCoefficients (sampleUpper U) (U i))) ∧
    (∀ j, IsStrictlyOrdered (enclosingVertices (sampleLower U) (sampleUpper U) j)) := by
  exact CertifiedSampling.fixed_topology_triangle U hstrict hroot

end

section

/-- Theorem 2: the synthetic triangle has zero original projection loss. Source-reviewed uncompiled draft. -/
theorem unrestricted_zero_fit (D : Finset ℝ) (hD : D.Nonempty) (w : ℝ → ℝ) :
    ∑ t ∈ D, w t * CertifiedSampling.dist (curve t)
      (projection Finset.univ Finset.univ_nonempty
        (enclosingVertices (lo D hD) (hi D hD)) (curve t)) = 0 := by
  exact CertifiedSampling.unrestricted_zero_fit D hD w

end

section
variable {S : Finset ℝ} (hS : S.Nonempty)

/-- Lemma 4: pointwise exact insertion identity. Source-reviewed uncompiled draft. -/
theorem residual_insert_right {b : ℝ} (hb : hi S hS < b) (t : ℝ) :
    residual (insert b S) (Finset.insert_nonempty b S) t - 2*max (t-b) 0 =
      residual S hS t - 2*max (t-hi S hS) 0 + gap (hi S hS) b t := by
  exact CertifiedSampling.residual_insert_right hS hb t

end

section
variable {S : Finset ℝ} (hS : S.Nonempty)

/-- Lemma 4: weighted exact insertion identity. Source-reviewed uncompiled draft. -/
theorem prefix_insert_right (D : Finset ℝ) (w : ℝ → ℝ) {b : ℝ}
    (hb : hi S hS < b) :
    prefixLoss D (insert b S) (Finset.insert_nonempty b S) w =
      prefixLoss D S hS w + gapCost D w (hi S hS) b := by
  exact CertifiedSampling.prefix_insert_right hS D w hb

end

section

/-- Lemma 4: singleton prefix is the doubled left tail. Source-reviewed uncompiled draft. -/
theorem prefix_singleton (D : Finset ℝ) (w : ℝ → ℝ) (s : ℝ) :
    prefixLoss D {s} (Finset.singleton_nonempty s) w = leftCost D w s := by
  exact CertifiedSampling.prefix_singleton D w s

end

section
variable {n : ℕ} {D : Finset ℝ} {w : ℝ → ℝ} {x : Fin n → ℝ}

/-- Theorem 5: every selected path is an actual subset with the same loss. Source-reviewed uncompiled draft. -/
theorem trace_selection (hx : StrictMono x) {q : ℕ} {j : Fin n} {c : ℝ}
    (p : Trace D w x q j c) :
    ∃ S : Finset ℝ, ∃ hS : S.Nonempty,
      S ⊆ Finset.univ.image x ∧ S.card = q ∧ hi S hS = x j ∧ prefixLoss D S hS w = c := by
  exact CertifiedSampling.trace_selection hx p

end

section
variable {n : ℕ} {D : Finset ℝ} {w : ℝ → ℝ} {x : Fin n → ℝ}

/-- Theorem 5: every nonempty candidate subset is represented. Source-reviewed uncompiled draft. -/
theorem selection_trace (hx : StrictMono x) (S : Finset ℝ) (hS : S.Nonempty)
    (hsub : S ⊆ Finset.univ.image x) :
    ∃ j, hi S hS = x j ∧ Trace D w x S.card j (prefixLoss D S hS w) := by
  exact CertifiedSampling.selection_trace hx S hS hsub

end

section
variable {n : ℕ} {D : Finset ℝ} {w : ℝ → ℝ} {x : Fin n → ℝ}

/-- Theorem 5: certificate lower bound for every feasible path. Source-reviewed uncompiled draft. -/
theorem bellman_lower {B : ℕ → Fin n → ℝ} (hB : BellmanCertificate D w x B)
    {q : ℕ} {j : Fin n} {c : ℝ} (p : Trace D w x q j c) : B q j ≤ c := by
  exact CertifiedSampling.bellman_lower hB p

end

section
variable {n : ℕ} {D : Finset ℝ} {w : ℝ → ℝ} {x : Fin n → ℝ}

/-- Theorem 5: equality predecessor gives an attaining path. Source-reviewed uncompiled draft. -/
theorem bellman_attained {B : ℕ → Fin n → ℝ} (hB : BellmanCertificate D w x B)
    (q : ℕ) (hq : 1 ≤ q) (j : Fin n) (hj : q ≤ j.val+1) :
    Trace D w x q j (B q j) := by
  exact CertifiedSampling.bellman_attained hB q hq j hj

end

section
variable {n : ℕ} {D : Finset ℝ} {w : ℝ → ℝ} {x : Fin n → ℝ}

/-- Theorem 5: exact minimum and attainment for the original weighted loss. Source-reviewed uncompiled draft. -/
theorem certified_row_optimum (hx : StrictMono x) {B : ℕ → Fin n → ℝ}
    (hB : BellmanCertificate D w x B) (k : ℕ) (hk : 1 ≤ k) (v : ℝ)
    (hfinal : FinalMinimum D w x B k v) :
    (∃ S : Finset ℝ, ∃ hS : S.Nonempty,
      S ⊆ Finset.univ.image x ∧ S.card = k ∧ loss D S hS w = v) ∧
    (∀ S : Finset ℝ, ∀ hS : S.Nonempty,
      S ⊆ Finset.univ.image x → S.card = k → v ≤ loss D S hS w) := by
  exact CertifiedSampling.certified_row_optimum hx hB k hk v hfinal

end

end CertifiedSamplingChallenge
