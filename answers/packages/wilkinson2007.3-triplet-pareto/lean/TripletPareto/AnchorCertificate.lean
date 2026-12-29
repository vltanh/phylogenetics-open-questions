module

public import TripletPareto.AnchorData

@[expose] public section
namespace TripletPareto
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem anchorrow_0 : ∀ B : Mask, disjoint 0 B = true →
    anchorUpper 0 + anchorUpper B + anchorCross 0 B ≤ anchorUpper (union 0 B) := by decide +kernel

private theorem anchorrow_1 : ∀ B : Mask, disjoint 1 B = true →
    anchorUpper 1 + anchorUpper B + anchorCross 1 B ≤ anchorUpper (union 1 B) := by decide +kernel

private theorem anchorrow_2 : ∀ B : Mask, disjoint 2 B = true →
    anchorUpper 2 + anchorUpper B + anchorCross 2 B ≤ anchorUpper (union 2 B) := by decide +kernel

private theorem anchorrow_3 : ∀ B : Mask, disjoint 3 B = true →
    anchorUpper 3 + anchorUpper B + anchorCross 3 B ≤ anchorUpper (union 3 B) := by decide +kernel

private theorem anchorrow_4 : ∀ B : Mask, disjoint 4 B = true →
    anchorUpper 4 + anchorUpper B + anchorCross 4 B ≤ anchorUpper (union 4 B) := by decide +kernel

private theorem anchorrow_5 : ∀ B : Mask, disjoint 5 B = true →
    anchorUpper 5 + anchorUpper B + anchorCross 5 B ≤ anchorUpper (union 5 B) := by decide +kernel

private theorem anchorrow_6 : ∀ B : Mask, disjoint 6 B = true →
    anchorUpper 6 + anchorUpper B + anchorCross 6 B ≤ anchorUpper (union 6 B) := by decide +kernel

private theorem anchorrow_7 : ∀ B : Mask, disjoint 7 B = true →
    anchorUpper 7 + anchorUpper B + anchorCross 7 B ≤ anchorUpper (union 7 B) := by decide +kernel

private theorem anchorrow_8 : ∀ B : Mask, disjoint 8 B = true →
    anchorUpper 8 + anchorUpper B + anchorCross 8 B ≤ anchorUpper (union 8 B) := by decide +kernel

private theorem anchorrow_9 : ∀ B : Mask, disjoint 9 B = true →
    anchorUpper 9 + anchorUpper B + anchorCross 9 B ≤ anchorUpper (union 9 B) := by decide +kernel

private theorem anchorrow_10 : ∀ B : Mask, disjoint 10 B = true →
    anchorUpper 10 + anchorUpper B + anchorCross 10 B ≤ anchorUpper (union 10 B) := by decide +kernel

private theorem anchorrow_11 : ∀ B : Mask, disjoint 11 B = true →
    anchorUpper 11 + anchorUpper B + anchorCross 11 B ≤ anchorUpper (union 11 B) := by decide +kernel

private theorem anchorrow_12 : ∀ B : Mask, disjoint 12 B = true →
    anchorUpper 12 + anchorUpper B + anchorCross 12 B ≤ anchorUpper (union 12 B) := by decide +kernel

private theorem anchorrow_13 : ∀ B : Mask, disjoint 13 B = true →
    anchorUpper 13 + anchorUpper B + anchorCross 13 B ≤ anchorUpper (union 13 B) := by decide +kernel

private theorem anchorrow_14 : ∀ B : Mask, disjoint 14 B = true →
    anchorUpper 14 + anchorUpper B + anchorCross 14 B ≤ anchorUpper (union 14 B) := by decide +kernel

private theorem anchorrow_15 : ∀ B : Mask, disjoint 15 B = true →
    anchorUpper 15 + anchorUpper B + anchorCross 15 B ≤ anchorUpper (union 15 B) := by decide +kernel

private theorem anchorrow_16 : ∀ B : Mask, disjoint 16 B = true →
    anchorUpper 16 + anchorUpper B + anchorCross 16 B ≤ anchorUpper (union 16 B) := by decide +kernel

private theorem anchorrow_17 : ∀ B : Mask, disjoint 17 B = true →
    anchorUpper 17 + anchorUpper B + anchorCross 17 B ≤ anchorUpper (union 17 B) := by decide +kernel

private theorem anchorrow_18 : ∀ B : Mask, disjoint 18 B = true →
    anchorUpper 18 + anchorUpper B + anchorCross 18 B ≤ anchorUpper (union 18 B) := by decide +kernel

private theorem anchorrow_19 : ∀ B : Mask, disjoint 19 B = true →
    anchorUpper 19 + anchorUpper B + anchorCross 19 B ≤ anchorUpper (union 19 B) := by decide +kernel

private theorem anchorrow_20 : ∀ B : Mask, disjoint 20 B = true →
    anchorUpper 20 + anchorUpper B + anchorCross 20 B ≤ anchorUpper (union 20 B) := by decide +kernel

private theorem anchorrow_21 : ∀ B : Mask, disjoint 21 B = true →
    anchorUpper 21 + anchorUpper B + anchorCross 21 B ≤ anchorUpper (union 21 B) := by decide +kernel

private theorem anchorrow_22 : ∀ B : Mask, disjoint 22 B = true →
    anchorUpper 22 + anchorUpper B + anchorCross 22 B ≤ anchorUpper (union 22 B) := by decide +kernel

private theorem anchorrow_23 : ∀ B : Mask, disjoint 23 B = true →
    anchorUpper 23 + anchorUpper B + anchorCross 23 B ≤ anchorUpper (union 23 B) := by decide +kernel

private theorem anchorrow_24 : ∀ B : Mask, disjoint 24 B = true →
    anchorUpper 24 + anchorUpper B + anchorCross 24 B ≤ anchorUpper (union 24 B) := by decide +kernel

private theorem anchorrow_25 : ∀ B : Mask, disjoint 25 B = true →
    anchorUpper 25 + anchorUpper B + anchorCross 25 B ≤ anchorUpper (union 25 B) := by decide +kernel

private theorem anchorrow_26 : ∀ B : Mask, disjoint 26 B = true →
    anchorUpper 26 + anchorUpper B + anchorCross 26 B ≤ anchorUpper (union 26 B) := by decide +kernel

private theorem anchorrow_27 : ∀ B : Mask, disjoint 27 B = true →
    anchorUpper 27 + anchorUpper B + anchorCross 27 B ≤ anchorUpper (union 27 B) := by decide +kernel

private theorem anchorrow_28 : ∀ B : Mask, disjoint 28 B = true →
    anchorUpper 28 + anchorUpper B + anchorCross 28 B ≤ anchorUpper (union 28 B) := by decide +kernel

private theorem anchorrow_29 : ∀ B : Mask, disjoint 29 B = true →
    anchorUpper 29 + anchorUpper B + anchorCross 29 B ≤ anchorUpper (union 29 B) := by decide +kernel

private theorem anchorrow_30 : ∀ B : Mask, disjoint 30 B = true →
    anchorUpper 30 + anchorUpper B + anchorCross 30 B ≤ anchorUpper (union 30 B) := by decide +kernel

private theorem anchorrow_31 : ∀ B : Mask, disjoint 31 B = true →
    anchorUpper 31 + anchorUpper B + anchorCross 31 B ≤ anchorUpper (union 31 B) := by decide +kernel

private theorem anchorrow_32 : ∀ B : Mask, disjoint 32 B = true →
    anchorUpper 32 + anchorUpper B + anchorCross 32 B ≤ anchorUpper (union 32 B) := by decide +kernel

private theorem anchorrow_33 : ∀ B : Mask, disjoint 33 B = true →
    anchorUpper 33 + anchorUpper B + anchorCross 33 B ≤ anchorUpper (union 33 B) := by decide +kernel

private theorem anchorrow_34 : ∀ B : Mask, disjoint 34 B = true →
    anchorUpper 34 + anchorUpper B + anchorCross 34 B ≤ anchorUpper (union 34 B) := by decide +kernel

private theorem anchorrow_35 : ∀ B : Mask, disjoint 35 B = true →
    anchorUpper 35 + anchorUpper B + anchorCross 35 B ≤ anchorUpper (union 35 B) := by decide +kernel

private theorem anchorrow_36 : ∀ B : Mask, disjoint 36 B = true →
    anchorUpper 36 + anchorUpper B + anchorCross 36 B ≤ anchorUpper (union 36 B) := by decide +kernel

private theorem anchorrow_37 : ∀ B : Mask, disjoint 37 B = true →
    anchorUpper 37 + anchorUpper B + anchorCross 37 B ≤ anchorUpper (union 37 B) := by decide +kernel

private theorem anchorrow_38 : ∀ B : Mask, disjoint 38 B = true →
    anchorUpper 38 + anchorUpper B + anchorCross 38 B ≤ anchorUpper (union 38 B) := by decide +kernel

private theorem anchorrow_39 : ∀ B : Mask, disjoint 39 B = true →
    anchorUpper 39 + anchorUpper B + anchorCross 39 B ≤ anchorUpper (union 39 B) := by decide +kernel

private theorem anchorrow_40 : ∀ B : Mask, disjoint 40 B = true →
    anchorUpper 40 + anchorUpper B + anchorCross 40 B ≤ anchorUpper (union 40 B) := by decide +kernel

private theorem anchorrow_41 : ∀ B : Mask, disjoint 41 B = true →
    anchorUpper 41 + anchorUpper B + anchorCross 41 B ≤ anchorUpper (union 41 B) := by decide +kernel

private theorem anchorrow_42 : ∀ B : Mask, disjoint 42 B = true →
    anchorUpper 42 + anchorUpper B + anchorCross 42 B ≤ anchorUpper (union 42 B) := by decide +kernel

private theorem anchorrow_43 : ∀ B : Mask, disjoint 43 B = true →
    anchorUpper 43 + anchorUpper B + anchorCross 43 B ≤ anchorUpper (union 43 B) := by decide +kernel

private theorem anchorrow_44 : ∀ B : Mask, disjoint 44 B = true →
    anchorUpper 44 + anchorUpper B + anchorCross 44 B ≤ anchorUpper (union 44 B) := by decide +kernel

private theorem anchorrow_45 : ∀ B : Mask, disjoint 45 B = true →
    anchorUpper 45 + anchorUpper B + anchorCross 45 B ≤ anchorUpper (union 45 B) := by decide +kernel

private theorem anchorrow_46 : ∀ B : Mask, disjoint 46 B = true →
    anchorUpper 46 + anchorUpper B + anchorCross 46 B ≤ anchorUpper (union 46 B) := by decide +kernel

private theorem anchorrow_47 : ∀ B : Mask, disjoint 47 B = true →
    anchorUpper 47 + anchorUpper B + anchorCross 47 B ≤ anchorUpper (union 47 B) := by decide +kernel

private theorem anchorrow_48 : ∀ B : Mask, disjoint 48 B = true →
    anchorUpper 48 + anchorUpper B + anchorCross 48 B ≤ anchorUpper (union 48 B) := by decide +kernel

private theorem anchorrow_49 : ∀ B : Mask, disjoint 49 B = true →
    anchorUpper 49 + anchorUpper B + anchorCross 49 B ≤ anchorUpper (union 49 B) := by decide +kernel

private theorem anchorrow_50 : ∀ B : Mask, disjoint 50 B = true →
    anchorUpper 50 + anchorUpper B + anchorCross 50 B ≤ anchorUpper (union 50 B) := by decide +kernel

private theorem anchorrow_51 : ∀ B : Mask, disjoint 51 B = true →
    anchorUpper 51 + anchorUpper B + anchorCross 51 B ≤ anchorUpper (union 51 B) := by decide +kernel

private theorem anchorrow_52 : ∀ B : Mask, disjoint 52 B = true →
    anchorUpper 52 + anchorUpper B + anchorCross 52 B ≤ anchorUpper (union 52 B) := by decide +kernel

private theorem anchorrow_53 : ∀ B : Mask, disjoint 53 B = true →
    anchorUpper 53 + anchorUpper B + anchorCross 53 B ≤ anchorUpper (union 53 B) := by decide +kernel

private theorem anchorrow_54 : ∀ B : Mask, disjoint 54 B = true →
    anchorUpper 54 + anchorUpper B + anchorCross 54 B ≤ anchorUpper (union 54 B) := by decide +kernel

private theorem anchorrow_55 : ∀ B : Mask, disjoint 55 B = true →
    anchorUpper 55 + anchorUpper B + anchorCross 55 B ≤ anchorUpper (union 55 B) := by decide +kernel

private theorem anchorrow_56 : ∀ B : Mask, disjoint 56 B = true →
    anchorUpper 56 + anchorUpper B + anchorCross 56 B ≤ anchorUpper (union 56 B) := by decide +kernel

private theorem anchorrow_57 : ∀ B : Mask, disjoint 57 B = true →
    anchorUpper 57 + anchorUpper B + anchorCross 57 B ≤ anchorUpper (union 57 B) := by decide +kernel

private theorem anchorrow_58 : ∀ B : Mask, disjoint 58 B = true →
    anchorUpper 58 + anchorUpper B + anchorCross 58 B ≤ anchorUpper (union 58 B) := by decide +kernel

private theorem anchorrow_59 : ∀ B : Mask, disjoint 59 B = true →
    anchorUpper 59 + anchorUpper B + anchorCross 59 B ≤ anchorUpper (union 59 B) := by decide +kernel

private theorem anchorrow_60 : ∀ B : Mask, disjoint 60 B = true →
    anchorUpper 60 + anchorUpper B + anchorCross 60 B ≤ anchorUpper (union 60 B) := by decide +kernel

private theorem anchorrow_61 : ∀ B : Mask, disjoint 61 B = true →
    anchorUpper 61 + anchorUpper B + anchorCross 61 B ≤ anchorUpper (union 61 B) := by decide +kernel

private theorem anchorrow_62 : ∀ B : Mask, disjoint 62 B = true →
    anchorUpper 62 + anchorUpper B + anchorCross 62 B ≤ anchorUpper (union 62 B) := by decide +kernel

private theorem anchorrow_63 : ∀ B : Mask, disjoint 63 B = true →
    anchorUpper 63 + anchorUpper B + anchorCross 63 B ≤ anchorUpper (union 63 B) := by decide +kernel

/-- `lem:anchortable` The adjusted anchor table majorizes every disjoint split. -/
theorem anchor_certificate : ∀ A B : Mask, disjoint A B = true →
    anchorUpper A + anchorUpper B + anchorCross A B ≤ anchorUpper (union A B) := by
  intro A
  exact Fin.cases anchorrow_0 (Fin.cases anchorrow_1 (Fin.cases anchorrow_2 (Fin.cases anchorrow_3 (Fin.cases anchorrow_4 (Fin.cases anchorrow_5 (Fin.cases anchorrow_6 (Fin.cases anchorrow_7 (Fin.cases anchorrow_8 (Fin.cases anchorrow_9 (Fin.cases anchorrow_10 (Fin.cases anchorrow_11 (Fin.cases anchorrow_12 (Fin.cases anchorrow_13 (Fin.cases anchorrow_14 (Fin.cases anchorrow_15 (Fin.cases anchorrow_16 (Fin.cases anchorrow_17 (Fin.cases anchorrow_18 (Fin.cases anchorrow_19 (Fin.cases anchorrow_20 (Fin.cases anchorrow_21 (Fin.cases anchorrow_22 (Fin.cases anchorrow_23 (Fin.cases anchorrow_24 (Fin.cases anchorrow_25 (Fin.cases anchorrow_26 (Fin.cases anchorrow_27 (Fin.cases anchorrow_28 (Fin.cases anchorrow_29 (Fin.cases anchorrow_30 (Fin.cases anchorrow_31 (Fin.cases anchorrow_32 (Fin.cases anchorrow_33 (Fin.cases anchorrow_34 (Fin.cases anchorrow_35 (Fin.cases anchorrow_36 (Fin.cases anchorrow_37 (Fin.cases anchorrow_38 (Fin.cases anchorrow_39 (Fin.cases anchorrow_40 (Fin.cases anchorrow_41 (Fin.cases anchorrow_42 (Fin.cases anchorrow_43 (Fin.cases anchorrow_44 (Fin.cases anchorrow_45 (Fin.cases anchorrow_46 (Fin.cases anchorrow_47 (Fin.cases anchorrow_48 (Fin.cases anchorrow_49 (Fin.cases anchorrow_50 (Fin.cases anchorrow_51 (Fin.cases anchorrow_52 (Fin.cases anchorrow_53 (Fin.cases anchorrow_54 (Fin.cases anchorrow_55 (Fin.cases anchorrow_56 (Fin.cases anchorrow_57 (Fin.cases anchorrow_58 (Fin.cases anchorrow_59 (Fin.cases anchorrow_60 (Fin.cases anchorrow_61 (Fin.cases anchorrow_62 (Fin.cases anchorrow_63 (fun i => Fin.elim0 i)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) A

end TripletPareto
