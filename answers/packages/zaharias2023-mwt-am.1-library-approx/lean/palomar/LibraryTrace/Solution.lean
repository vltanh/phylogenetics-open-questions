module
public import LibraryTrace.Main
public section

namespace LibraryTraceChallenge
open Finset
open scoped Classical

section
open LibraryTrace
theorem greedy_average {I : Type} [LinearOrder I] [Fintype I] (A : I → Type)
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (f : ((i : I) → A i) → ℚ) :
    ∃ z : (i : I) → A i,
      (∀ i (a : A i),
        (∑ x : (j : I) → A j, f (fun j => if j < i then z j else Function.update x i a j)) ≤
          ∑ x : (j : I) → A j, f (fun j => if j ≤ i then z j else x j)) ∧
      (∑ x, f x) / (Fintype.card ((i : I) → A i) : ℚ) ≤ f z :=
  LibraryTrace.greedy_average A f
end

section
open LibraryTrace
theorem representative_certificate {k : ℕ} {width : Layout k}
    (b : Backbone width) (w : Weights width) :
    ∃ (pick : Fin k → ℕ) (t : Trace width), respectsProjection b pick t ∧
      certificate b w ≤ (score w t : ℚ) :=
  LibraryTrace.representative_certificate b w
end

section
open LibraryTrace
theorem library_certificate {k B : ℕ} {width : Layout k}
    (library : Fin B → Backbone width) :
    ∃ trace : Trace width, ∀ b, certificate (library b) (libraryWeights library) ≤
      (score (libraryWeights library) trace : ℚ) :=
  LibraryTrace.library_certificate library
end

section
open LibraryTrace
theorem support_bound {k B : ℕ} {width : Layout k}
    (lib : Fin B → Backbone width) (D : Fin B → ℕ)
    (hd : ∀ b i j x y, i < j → 0 < contribution (lib b) i j x y →
      (lib b).count i * (lib b).count j ≤ D b) :
    ∃ t : Trace width, mass (fun i j x y => libraryWeights lib i j x y ^ 2) ≤
      (∑ b, D b) * score (libraryWeights lib) t :=
  LibraryTrace.support_bound lib D hd
end

section
open LibraryTrace
theorem bounded_representatives {k B r : ℕ} {width : Layout k}
    (library : Fin B → Backbone width) (hB : 0 < B) (hr : 0 < r)
    (hcount : ∀ b i, (library b).count i ≤ r) :
    ∃ trace : Trace width, ∀ other : Trace width,
      (score (libraryWeights library) other : ℚ) / ((B : ℚ) * (r : ℚ) ^ 2) ≤
        (score (libraryWeights library) trace : ℚ) :=
  LibraryTrace.bounded_representatives library hB hr hcount
end

section
open LibraryTrace
theorem one_backbone_representation {k : ℕ} {width : Layout k}
    (weights : Weights width) :
    ∃ backbone : Backbone width, ∀ i j x y, i < j →
      contribution backbone i j x y = weights i j x y :=
  LibraryTrace.one_backbone_representation weights
end

section
open LibraryTrace
theorem spaced_extension {k : ℕ} {width : Layout k}
    (slot : (i : Fin k) → Fin (width i) → Option ℕ)
    (inc : ∀ i x y p q, x < y → slot i x = some p → slot i y = some q → p < q) :
    ∃ (trace : Trace width) (scale : ℕ), 0 < scale ∧
      ∀ i x p, slot i x = some p → trace.column i x = scale * (p+1) :=
  LibraryTrace.spaced_extension slot inc
end

section
open LibraryTrace
theorem extend_representatives {k : ℕ} {width : Layout k} (backbone : Backbone width)
    (pick : Fin k → ℕ) :
    ∃ trace : Trace width, respectsProjection backbone pick trace :=
  LibraryTrace.extend_representatives backbone pick
end

section
open LibraryTrace
theorem rounded_gap {k : ℕ} {width : Layout k} (w : Weights width) (a R : ℕ)
    (hw : 0 < mass w) (ha : 1 ≤ a) (hR : 0 < R) (hm : 2 * a * supportSize w ≤ R) :
    0 < mass (scaled w R) ∧ mass (scaled w R) ≤ R ∧
    ∀ t : Trace width,
      (2 * a * mass w ≤ 2 * a * score w t + mass w →
        a * mass (scaled w R) ≤ a * score (scaled w R) t + mass (scaled w R)) ∧
      (2 * a * score w t ≤ mass w → a * score (scaled w R) t ≤ mass (scaled w R)) :=
  LibraryTrace.rounded_gap w a R hw ha hR hm
end

section
open LibraryTrace
theorem pair_library_representation {k : ℕ} {width : Layout k} (w : Weights width) :
    ∃ lib : Fin (mass w) → Backbone width,
      (∀ i j x y, i < j → libraryWeights lib i j x y = w i j x y) ∧
      (∀ b, (∑ i, (lib b).count i) = 2) ∧
      (∀ b i, (lib b).count i ≤ 1) ∧
      (∀ b i a x, ∃ p, (lib b).slot i a x = some p) :=
  LibraryTrace.pair_library_representation w
end

section
open LibraryTrace
theorem marked_extension {k : ℕ} {width : Layout k} (b : Backbone width) (p : Projection b) :
    ∃ t : Trace width, score (contribution b) t = markedScore b p :=
  LibraryTrace.marked_extension b p
end

section
open LibraryTrace
theorem marked_approximation {k B : ℕ} {width : Layout k}
    (lib : Fin B → Backbone width) (hB : 0 < B) (p : ∀ b, Projection (lib b))
    (hp : ∀ b q, markedScore (lib b) q ≤ markedScore (lib b) (p b)) :
    ∃ b : Fin B, ∃ t : Trace width, score (contribution (lib b)) t = markedScore (lib b) (p b) ∧
      ∀ other : Trace width, (score (libraryWeights lib) other : ℚ) / (B : ℚ) ≤
        (score (libraryWeights lib) t : ℚ) :=
  LibraryTrace.marked_approximation lib hB p hp
end

section
open LibraryTrace
theorem scaled_bounds {k : ℕ} {width : Layout k} (w : Weights width) (R : ℕ) (hw : 0 < mass w) :
    mass (scaled w R) ≤ R ∧ R ≤ mass (scaled w R) + supportSize w ∧
    ∀ t : Trace width, mass w * score (scaled w R) t ≤ R * score w t ∧
      R * score w t ≤ mass w * (score (scaled w R) t + supportSize w) :=
  LibraryTrace.scaled_bounds w R hw
end

section
open LibraryTrace
theorem weighted_certificate {k B : ℕ} {width : Layout k}
    (lib : Fin B → Backbone width) (D : Fin B → ℕ)
    (hd : ∀ b i j x y, i < j → 0 < contribution (lib b) i j x y →
      (lib b).count i * (lib b).count j ≤ D b) :
    (mass (fun i j x y => libraryWeights lib i j x y ^ 2) : ℚ) ≤
      ∑ b, (D b : ℚ) * certificate (lib b) (libraryWeights lib) :=
  LibraryTrace.weighted_certificate lib D hd
end

section
open LibraryTrace
theorem projected_optima {k B : ℕ} {width : Layout k}
    (library : Fin B → Backbone width) (hB : 0 < B)
    («local» : Fin B → Trace width)
    (hlocal : ∀ b (other : Trace width),
      score (contribution (library b)) other ≤ score (contribution (library b)) («local» b)) :
    ∃ b : Fin B, ∀ other : Trace width,
      (score (libraryWeights library) other : ℚ) / (B : ℚ) ≤
        (score (libraryWeights library) («local» b) : ℚ) :=
  LibraryTrace.projected_optima library hB «local» hlocal
end

end LibraryTraceChallenge
