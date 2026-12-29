module

public import TripletStar.Defs

@[expose] public section
namespace TripletStar
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem split_certificate (A B : Mask) (hd : disjoint A B = true) :
    upper A + upper B + crossScore A B ≤ upper (union A B) := by
  have h : ∀ A B : Mask, disjoint A B = true →
      upper A + upper B + crossScore A B ≤ upper (union A B) := by decide +kernel
  exact h A B hd

theorem avoiding_certificate (F A B : Mask) (hf : F ∈ forcedClades)
    (hd : disjoint A B = true) (ha : A ≠ F) (hb : B ≠ F) (hu : union A B ≠ F) :
    avoidingUpper F A + avoidingUpper F B + crossScore A B ≤
      avoidingUpper F (union A B) := by
  have h : ∀ F ∈ forcedClades, ∀ A B : Mask,
      disjoint A B = true → A ≠ F → B ≠ F → union A B ≠ F →
        avoidingUpper F A + avoidingUpper F B + crossScore A B ≤
          avoidingUpper F (union A B) := by decide +kernel
  exact h F hf A B hd ha hb hu

theorem upper_full : upper 63 = 40 := by decide +kernel

theorem avoiding_full (F : Mask) (hf : F ∈ forcedClades) : avoidingUpper F 63 ≤ 39 := by
  have h : ∀ F : Mask, F ∈ forcedClades → avoidingUpper F 63 ≤ 39 := by decide +kernel
  exact h F hf

end TripletStar
