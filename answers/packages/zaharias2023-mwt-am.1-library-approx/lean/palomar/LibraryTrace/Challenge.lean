import LibraryTrace.Definitions

open scoped BigOperators

namespace LibraryTrace

/-- A selected subalignment of one backbone extends to a valid merge. -/
theorem extend_representatives {k : ℕ} {width : Layout k} (backbone : Backbone width)
    (pick : Fin k → ℕ) :
    ∃ trace : Trace width, respectsProjection backbone pick trace := by
  sorry

/-- A merge meets the exact expected witnessed score of every candidate backbone. -/
theorem library_certificate {k B : ℕ} {width : Layout k}
    (library : Fin B → Backbone width) :
    ∃ trace : Trace width, ∀ b, certificate (library b) (libraryWeights library) ≤
      (score (libraryWeights library) trace : ℚ) := by
  sorry

/-- A uniform representative bound gives a factor of one over the library
size times the square of the representative bound. -/
theorem bounded_representatives {k B r : ℕ} {width : Layout k}
    (library : Fin B → Backbone width) (hB : 0 < B) (hr : 0 < r)
    (hcount : ∀ b i, (library b).count i ≤ r) :
    ∃ trace : Trace width, ∀ other : Trace width,
      (score (libraryWeights library) other : ℚ) / ((B : ℚ) * (r : ℚ) ^ 2) ≤
        (score (libraryWeights library) trace : ℚ) := by
  sorry

/-- A maximizer among the local optimum extensions attains the 1/B bound. -/
theorem projected_optima {k B : ℕ} {width : Layout k}
    (library : Fin B → Backbone width) (hB : 0 < B)
    («local» : Fin B → Trace width)
    (hlocal : ∀ b (other : Trace width),
      score (contribution (library b)) other ≤ score (contribution (library b)) («local» b)) :
    ∃ b : Fin B, ∀ other : Trace width,
      (score (libraryWeights library) other : ℚ) / (B : ℚ) ≤
        (score (libraryWeights library) («local» b) : ℚ) := by
  sorry

/-- One backbone can realize arbitrary integer weights if the sample counts are unbounded. -/
theorem one_backbone_representation {k : ℕ} {width : Layout k}
    (weights : Weights width) :
    ∃ backbone : Backbone width, ∀ i j x y, i < j →
      contribution backbone i j x y = weights i j x y := by
  sorry

end LibraryTrace
