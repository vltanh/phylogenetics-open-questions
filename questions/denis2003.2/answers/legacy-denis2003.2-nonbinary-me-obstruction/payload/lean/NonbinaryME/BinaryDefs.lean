import NonbinaryME.Defs

namespace NonbinaryME

abbrev BinaryEdge := Fin 5

noncomputable def binaryMatrix (s : Split) (p : Pair) : BinaryEdge → ℝ :=
  ![starMatrix p 0, starMatrix p 1, starMatrix p 2, starMatrix p 3,
    cutVector s p]

noncomputable def binaryDen (v : Pair → ℝ) : Split → ℝ :=
  ![oppositeVar v 1 + oppositeVar v 2,
    oppositeVar v 0 + oppositeVar v 2,
    oppositeVar v 0 + oppositeVar v 1]

noncomputable def binaryFlux (v d : Pair → ℝ) : Split → Split → ℝ :=
  ![![0, (oppositeSum d 1 - oppositeSum d 2) / binaryDen v 0,
         -(oppositeSum d 1 - oppositeSum d 2) / binaryDen v 0],
    ![(oppositeSum d 0 - oppositeSum d 2) / binaryDen v 1, 0,
         -(oppositeSum d 0 - oppositeSum d 2) / binaryDen v 1],
    ![(oppositeSum d 0 - oppositeSum d 1) / binaryDen v 2,
         -(oppositeSum d 0 - oppositeSum d 1) / binaryDen v 2, 0]]

noncomputable def binaryProjected (v d : Pair → ℝ) (s : Split) (p : Pair) : ℝ :=
  d p - v p * binaryFlux v d s (pairClass p)

noncomputable def BinaryRelation (s : Split) (q : Pair → ℝ) : Prop :=
  (![oppositeSum q 1 = oppositeSum q 2,
     oppositeSum q 0 = oppositeSum q 2,
     oppositeSum q 0 = oppositeSum q 1] : Split → Prop) s

noncomputable def binaryReconstruct (s : Split) (q : Pair → ℝ) : BinaryEdge → ℝ :=
  ![![(q 0 + q 1 - q 3) / 2, (q 0 - q 1 + q 3) / 2,
      (q 5 + q 1 - q 2) / 2, (q 5 - q 1 + q 2) / 2,
      (q 1 + q 4 - q 0 - q 5) / 2],
    ![(q 1 + q 0 - q 3) / 2, (q 4 + q 0 - q 2) / 2,
      (q 1 - q 0 + q 3) / 2, (q 4 - q 0 + q 2) / 2,
      (q 0 + q 5 - q 1 - q 4) / 2],
    ![(q 2 + q 0 - q 4) / 2, (q 3 + q 0 - q 1) / 2,
      (q 3 - q 0 + q 1) / 2, (q 2 - q 0 + q 4) / 2,
      (q 0 + q 5 - q 2 - q 3) / 2]] s

noncomputable def fitBinary (v d : Pair → ℝ) (s : Split) : BinaryEdge → ℝ :=
  binaryReconstruct s (binaryProjected v d s)

noncomputable def binaryScore (v d : Pair → ℝ) : Split → ℝ :=
  ![oppositeSum d 0 / 2 +
      (oppositeVar v 2 * oppositeSum d 1 + oppositeVar v 1 * oppositeSum d 2) /
        (2 * binaryDen v 0),
    oppositeSum d 1 / 2 +
      (oppositeVar v 2 * oppositeSum d 0 + oppositeVar v 0 * oppositeSum d 2) /
        (2 * binaryDen v 1),
    oppositeSum d 2 / 2 +
      (oppositeVar v 1 * oppositeSum d 0 + oppositeVar v 0 * oppositeSum d 1) /
        (2 * binaryDen v 2)]

noncomputable def quartetContrast (d : Pair → ℝ) : ℝ :=
  2 * (d 2 + d 3) - (d 0 + d 1 + d 4 + d 5)

end NonbinaryME
