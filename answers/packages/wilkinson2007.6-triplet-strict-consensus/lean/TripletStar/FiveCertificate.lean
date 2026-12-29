module

public import TripletStar.FiveDefs

public section
namespace TripletStar

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem cover_split :
    ∀ A B : Mask, disjoint A B = true → (union A B).val < 32 →
    ∀ x ∈ cover A, ∀ y ∈ cover B, (x ||| y ||| atSplit A B) ∈ cover (union A B) := by
  decide +kernel

theorem cover_read :
    ∀ x ∈ cover 31, commonDigits x x = 10 ∧ commonDigits (x >>> 15) (x >>> 15) = 9 ∧
    (x % 32768 = 1 ∨ x % 32768 = 32 ∨ x % 32768 = 1024) ∧
    ∀ y ∈ cover 31, commonDigits x y = commonDigits (x >>> 15) (y >>> 15) +
      (if x % 32768 = y % 32768 then 1 else 0) := by
  decide +kernel

theorem five_check :
    ∀ x ∈ choices 31 1, ∀ y ∈ choices 31 1, x ≤ y →
      (∀ z ∈ choices 31 1, barrier x y z 1) ∧
      (∀ z ∈ choices 31 32, barrier x y z 0) := by
  decide +kernel

theorem small_check :
    ∀ A ∈ ([7, 15] : List Mask), ∀ x ∈ cover A, x % 32768 = 1 →
    ∀ y ∈ cover A, y % 32768 = 1 →
    ∀ z ∈ cover A, z % 32768 = 1 ∨ z % 32768 = 32 →
    ∀ w ∈ cover A, w % 32768 = 1024 →
      commonDigits x w + commonDigits y w + commonDigits z w ≤
      max (commonDigits x x + commonDigits y x + commonDigits z x)
        (max (commonDigits x y + commonDigits y y + commonDigits z y)
          (commonDigits x z + commonDigits y z + commonDigits z z)) := by
  decide +kernel

end TripletStar
