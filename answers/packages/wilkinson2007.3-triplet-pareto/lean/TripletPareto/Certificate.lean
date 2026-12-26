module

public import TripletPareto.Defs

@[expose] public section
namespace TripletPareto
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem row_0 : ∀ B : Mask, disjoint 0 B = true →
    upper 0 + upper B + crossScore 0 B ≤ upper (union 0 B) := by decide +kernel

private theorem row_1 : ∀ B : Mask, disjoint 1 B = true →
    upper 1 + upper B + crossScore 1 B ≤ upper (union 1 B) := by decide +kernel

private theorem row_2 : ∀ B : Mask, disjoint 2 B = true →
    upper 2 + upper B + crossScore 2 B ≤ upper (union 2 B) := by decide +kernel

private theorem row_3 : ∀ B : Mask, disjoint 3 B = true →
    upper 3 + upper B + crossScore 3 B ≤ upper (union 3 B) := by decide +kernel

private theorem row_4 : ∀ B : Mask, disjoint 4 B = true →
    upper 4 + upper B + crossScore 4 B ≤ upper (union 4 B) := by decide +kernel

private theorem row_5 : ∀ B : Mask, disjoint 5 B = true →
    upper 5 + upper B + crossScore 5 B ≤ upper (union 5 B) := by decide +kernel

private theorem row_6 : ∀ B : Mask, disjoint 6 B = true →
    upper 6 + upper B + crossScore 6 B ≤ upper (union 6 B) := by decide +kernel

private theorem row_7 : ∀ B : Mask, disjoint 7 B = true →
    upper 7 + upper B + crossScore 7 B ≤ upper (union 7 B) := by decide +kernel

private theorem row_8 : ∀ B : Mask, disjoint 8 B = true →
    upper 8 + upper B + crossScore 8 B ≤ upper (union 8 B) := by decide +kernel

private theorem row_9 : ∀ B : Mask, disjoint 9 B = true →
    upper 9 + upper B + crossScore 9 B ≤ upper (union 9 B) := by decide +kernel

private theorem row_10 : ∀ B : Mask, disjoint 10 B = true →
    upper 10 + upper B + crossScore 10 B ≤ upper (union 10 B) := by decide +kernel

private theorem row_11 : ∀ B : Mask, disjoint 11 B = true →
    upper 11 + upper B + crossScore 11 B ≤ upper (union 11 B) := by decide +kernel

private theorem row_12 : ∀ B : Mask, disjoint 12 B = true →
    upper 12 + upper B + crossScore 12 B ≤ upper (union 12 B) := by decide +kernel

private theorem row_13 : ∀ B : Mask, disjoint 13 B = true →
    upper 13 + upper B + crossScore 13 B ≤ upper (union 13 B) := by decide +kernel

private theorem row_14 : ∀ B : Mask, disjoint 14 B = true →
    upper 14 + upper B + crossScore 14 B ≤ upper (union 14 B) := by decide +kernel

private theorem row_15 : ∀ B : Mask, disjoint 15 B = true →
    upper 15 + upper B + crossScore 15 B ≤ upper (union 15 B) := by decide +kernel

private theorem row_16 : ∀ B : Mask, disjoint 16 B = true →
    upper 16 + upper B + crossScore 16 B ≤ upper (union 16 B) := by decide +kernel

private theorem row_17 : ∀ B : Mask, disjoint 17 B = true →
    upper 17 + upper B + crossScore 17 B ≤ upper (union 17 B) := by decide +kernel

private theorem row_18 : ∀ B : Mask, disjoint 18 B = true →
    upper 18 + upper B + crossScore 18 B ≤ upper (union 18 B) := by decide +kernel

private theorem row_19 : ∀ B : Mask, disjoint 19 B = true →
    upper 19 + upper B + crossScore 19 B ≤ upper (union 19 B) := by decide +kernel

private theorem row_20 : ∀ B : Mask, disjoint 20 B = true →
    upper 20 + upper B + crossScore 20 B ≤ upper (union 20 B) := by decide +kernel

private theorem row_21 : ∀ B : Mask, disjoint 21 B = true →
    upper 21 + upper B + crossScore 21 B ≤ upper (union 21 B) := by decide +kernel

private theorem row_22 : ∀ B : Mask, disjoint 22 B = true →
    upper 22 + upper B + crossScore 22 B ≤ upper (union 22 B) := by decide +kernel

private theorem row_23 : ∀ B : Mask, disjoint 23 B = true →
    upper 23 + upper B + crossScore 23 B ≤ upper (union 23 B) := by decide +kernel

private theorem row_24 : ∀ B : Mask, disjoint 24 B = true →
    upper 24 + upper B + crossScore 24 B ≤ upper (union 24 B) := by decide +kernel

private theorem row_25 : ∀ B : Mask, disjoint 25 B = true →
    upper 25 + upper B + crossScore 25 B ≤ upper (union 25 B) := by decide +kernel

private theorem row_26 : ∀ B : Mask, disjoint 26 B = true →
    upper 26 + upper B + crossScore 26 B ≤ upper (union 26 B) := by decide +kernel

private theorem row_27 : ∀ B : Mask, disjoint 27 B = true →
    upper 27 + upper B + crossScore 27 B ≤ upper (union 27 B) := by decide +kernel

private theorem row_28 : ∀ B : Mask, disjoint 28 B = true →
    upper 28 + upper B + crossScore 28 B ≤ upper (union 28 B) := by decide +kernel

private theorem row_29 : ∀ B : Mask, disjoint 29 B = true →
    upper 29 + upper B + crossScore 29 B ≤ upper (union 29 B) := by decide +kernel

private theorem row_30 : ∀ B : Mask, disjoint 30 B = true →
    upper 30 + upper B + crossScore 30 B ≤ upper (union 30 B) := by decide +kernel

private theorem row_31 : ∀ B : Mask, disjoint 31 B = true →
    upper 31 + upper B + crossScore 31 B ≤ upper (union 31 B) := by decide +kernel

private theorem row_32 : ∀ B : Mask, disjoint 32 B = true →
    upper 32 + upper B + crossScore 32 B ≤ upper (union 32 B) := by decide +kernel

private theorem row_33 : ∀ B : Mask, disjoint 33 B = true →
    upper 33 + upper B + crossScore 33 B ≤ upper (union 33 B) := by decide +kernel

private theorem row_34 : ∀ B : Mask, disjoint 34 B = true →
    upper 34 + upper B + crossScore 34 B ≤ upper (union 34 B) := by decide +kernel

private theorem row_35 : ∀ B : Mask, disjoint 35 B = true →
    upper 35 + upper B + crossScore 35 B ≤ upper (union 35 B) := by decide +kernel

private theorem row_36 : ∀ B : Mask, disjoint 36 B = true →
    upper 36 + upper B + crossScore 36 B ≤ upper (union 36 B) := by decide +kernel

private theorem row_37 : ∀ B : Mask, disjoint 37 B = true →
    upper 37 + upper B + crossScore 37 B ≤ upper (union 37 B) := by decide +kernel

private theorem row_38 : ∀ B : Mask, disjoint 38 B = true →
    upper 38 + upper B + crossScore 38 B ≤ upper (union 38 B) := by decide +kernel

private theorem row_39 : ∀ B : Mask, disjoint 39 B = true →
    upper 39 + upper B + crossScore 39 B ≤ upper (union 39 B) := by decide +kernel

private theorem row_40 : ∀ B : Mask, disjoint 40 B = true →
    upper 40 + upper B + crossScore 40 B ≤ upper (union 40 B) := by decide +kernel

private theorem row_41 : ∀ B : Mask, disjoint 41 B = true →
    upper 41 + upper B + crossScore 41 B ≤ upper (union 41 B) := by decide +kernel

private theorem row_42 : ∀ B : Mask, disjoint 42 B = true →
    upper 42 + upper B + crossScore 42 B ≤ upper (union 42 B) := by decide +kernel

private theorem row_43 : ∀ B : Mask, disjoint 43 B = true →
    upper 43 + upper B + crossScore 43 B ≤ upper (union 43 B) := by decide +kernel

private theorem row_44 : ∀ B : Mask, disjoint 44 B = true →
    upper 44 + upper B + crossScore 44 B ≤ upper (union 44 B) := by decide +kernel

private theorem row_45 : ∀ B : Mask, disjoint 45 B = true →
    upper 45 + upper B + crossScore 45 B ≤ upper (union 45 B) := by decide +kernel

private theorem row_46 : ∀ B : Mask, disjoint 46 B = true →
    upper 46 + upper B + crossScore 46 B ≤ upper (union 46 B) := by decide +kernel

private theorem row_47 : ∀ B : Mask, disjoint 47 B = true →
    upper 47 + upper B + crossScore 47 B ≤ upper (union 47 B) := by decide +kernel

private theorem row_48 : ∀ B : Mask, disjoint 48 B = true →
    upper 48 + upper B + crossScore 48 B ≤ upper (union 48 B) := by decide +kernel

private theorem row_49 : ∀ B : Mask, disjoint 49 B = true →
    upper 49 + upper B + crossScore 49 B ≤ upper (union 49 B) := by decide +kernel

private theorem row_50 : ∀ B : Mask, disjoint 50 B = true →
    upper 50 + upper B + crossScore 50 B ≤ upper (union 50 B) := by decide +kernel

private theorem row_51 : ∀ B : Mask, disjoint 51 B = true →
    upper 51 + upper B + crossScore 51 B ≤ upper (union 51 B) := by decide +kernel

private theorem row_52 : ∀ B : Mask, disjoint 52 B = true →
    upper 52 + upper B + crossScore 52 B ≤ upper (union 52 B) := by decide +kernel

private theorem row_53 : ∀ B : Mask, disjoint 53 B = true →
    upper 53 + upper B + crossScore 53 B ≤ upper (union 53 B) := by decide +kernel

private theorem row_54 : ∀ B : Mask, disjoint 54 B = true →
    upper 54 + upper B + crossScore 54 B ≤ upper (union 54 B) := by decide +kernel

private theorem row_55 : ∀ B : Mask, disjoint 55 B = true →
    upper 55 + upper B + crossScore 55 B ≤ upper (union 55 B) := by decide +kernel

private theorem row_56 : ∀ B : Mask, disjoint 56 B = true →
    upper 56 + upper B + crossScore 56 B ≤ upper (union 56 B) := by decide +kernel

private theorem row_57 : ∀ B : Mask, disjoint 57 B = true →
    upper 57 + upper B + crossScore 57 B ≤ upper (union 57 B) := by decide +kernel

private theorem row_58 : ∀ B : Mask, disjoint 58 B = true →
    upper 58 + upper B + crossScore 58 B ≤ upper (union 58 B) := by decide +kernel

private theorem row_59 : ∀ B : Mask, disjoint 59 B = true →
    upper 59 + upper B + crossScore 59 B ≤ upper (union 59 B) := by decide +kernel

private theorem row_60 : ∀ B : Mask, disjoint 60 B = true →
    upper 60 + upper B + crossScore 60 B ≤ upper (union 60 B) := by decide +kernel

private theorem row_61 : ∀ B : Mask, disjoint 61 B = true →
    upper 61 + upper B + crossScore 61 B ≤ upper (union 61 B) := by decide +kernel

private theorem row_62 : ∀ B : Mask, disjoint 62 B = true →
    upper 62 + upper B + crossScore 62 B ≤ upper (union 62 B) := by decide +kernel

private theorem row_63 : ∀ B : Mask, disjoint 63 B = true →
    upper 63 + upper B + crossScore 63 B ≤ upper (union 63 B) := by decide +kernel

/-- All disjoint split inequalities, proved row by row by kernel reduction. -/
theorem split_certificate : ∀ A B : Mask, disjoint A B = true →
    upper A + upper B + crossScore A B ≤ upper (union A B) := by
  intro A
  exact Fin.cases row_0 (Fin.cases row_1 (Fin.cases row_2 (Fin.cases row_3 (Fin.cases row_4 (Fin.cases row_5 (Fin.cases row_6 (Fin.cases row_7 (Fin.cases row_8 (Fin.cases row_9 (Fin.cases row_10 (Fin.cases row_11 (Fin.cases row_12 (Fin.cases row_13 (Fin.cases row_14 (Fin.cases row_15 (Fin.cases row_16 (Fin.cases row_17 (Fin.cases row_18 (Fin.cases row_19 (Fin.cases row_20 (Fin.cases row_21 (Fin.cases row_22 (Fin.cases row_23 (Fin.cases row_24 (Fin.cases row_25 (Fin.cases row_26 (Fin.cases row_27 (Fin.cases row_28 (Fin.cases row_29 (Fin.cases row_30 (Fin.cases row_31 (Fin.cases row_32 (Fin.cases row_33 (Fin.cases row_34 (Fin.cases row_35 (Fin.cases row_36 (Fin.cases row_37 (Fin.cases row_38 (Fin.cases row_39 (Fin.cases row_40 (Fin.cases row_41 (Fin.cases row_42 (Fin.cases row_43 (Fin.cases row_44 (Fin.cases row_45 (Fin.cases row_46 (Fin.cases row_47 (Fin.cases row_48 (Fin.cases row_49 (Fin.cases row_50 (Fin.cases row_51 (Fin.cases row_52 (Fin.cases row_53 (Fin.cases row_54 (Fin.cases row_55 (Fin.cases row_56 (Fin.cases row_57 (Fin.cases row_58 (Fin.cases row_59 (Fin.cases row_60 (Fin.cases row_61 (Fin.cases row_62 (Fin.cases row_63 (fun i => Fin.elim0 i)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) A

end TripletPareto
