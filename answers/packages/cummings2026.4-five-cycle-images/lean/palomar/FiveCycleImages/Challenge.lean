import FiveCycleImages.Defs

open FiveCycleImages

namespace FiveCycleImagesChallenge

theorem pendant_B_image (o : Obs9) :
    (∀ p : Params, domain04 p → member04 false (output04 false p)) ∧
    (member04 false o ↔ ∃! p : Params, domain04 p ∧ output04 false p = o) := by
  sorry

theorem hybrid_arc_image (o : Obs9) :
    (∀ p : Params, domain04 p → member04 true (output04 true p)) ∧
    (member04 true o ↔ ∃! p : Params, domain04 p ∧ output04 true p = o) := by
  sorry

theorem next_arc_image (o : Obs9) :
    (∀ p : Params, domain5 p → member5 (output5 p)) ∧
    (member5 o ↔ ∃! p : Params, domain5 p ∧ output5 p = o) := by
  sorry

theorem pendant_C_image (o : Obs8) :
    (∀ p : Params, domain1 p → member1 (output1 p)) ∧
    (member1 o ↔ ∃! p : Params, domain1 p ∧ output1 p = o) := by
  sorry

theorem central_arc_image (o : Obs8) :
    (∀ p : Params, domain6 p → member6 (output6 p)) ∧
    (member6 o ↔ ∃! p : Params, domain6 p ∧ output6 p = o) := by
  sorry

end FiveCycleImagesChallenge
