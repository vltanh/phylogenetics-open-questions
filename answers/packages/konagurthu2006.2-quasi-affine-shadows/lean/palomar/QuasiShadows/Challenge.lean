import QuasiShadows.Model

namespace QuasiShadows

theorem restrict_assign_free_bit {n : ℕ} (V : Mask n → Cost) (A B : Mask n)
    (i : Fin n) (_freeOne : i ∉ A) (_freeZero : i ∉ B) :
    restrictionMin V A B =
      min (restrictionMin V (insert i A) B) (restrictionMin V A (insert i B)) := by
  sorry

theorem extend_downward_min {n : ℕ} (J : Mask n → Mask n → Cost) (A B : Mask n) :
    downwardMin J A B = min (J A B)
      (min (A.inf (fun i => downwardMin J (A.erase i) B))
           (B.inf (fun j => downwardMin J A (B.erase j)))) := by
  sorry

theorem exact_layer_transform {n : ℕ} (g : Fin n → Fin n → ℕ)
    (V : Mask n → Cost) (q : Mask n) :
    transformed g V q = Finset.univ.inf (fun p => minusCredit (V p) (agreementCredit g p q)) := by
  sorry

theorem conditioned_join {Prefix Suffix : Type}
    (prefixes : Finset Prefix) (suffixes : Finset Suffix)
    (left : Prefix → Cost) (right : Suffix → Cost) :
    (prefixes ×ˢ suffixes).inf (fun ix => left ix.1 + right ix.2) =
      prefixes.inf left + suffixes.inf right := by
  sorry

theorem pathCost_append {n : ℕ} (I : Instance n) (s : State n) (P Q : Path n) :
    pathCost I s (P ++ Q) = pathCost I s P + pathCost I (endpoint s P) Q := by
  sorry

theorem reset_erasure {n : ℕ} (I : Instance n) (A : Set (State n)) (P : Path n)
    (valid : complete I true start P) (allowed : inside A start P) :
    let Q := P.filter (fun q => decide (q ≠ ∅))
    complete I false start Q ∧ inside A start Q ∧ pathCost I start Q ≤ pathCost I start P := by
  sorry

end QuasiShadows
