module

public import RegularCubic.Model

@[expose] public section

namespace RegularCubic

theorem binary_face_witnesses :
    faceColumn binaryParents 2 (0, 0) ∧
    faceColumn binaryParents 2 (2, 3) ∧
    faceColumn binaryParents 2 (6, 9) := by
  refine ⟨⟨fun _ => 0, by decide⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact fun v => if v.val ∈ ([0, 1, 9, 10] : List ℕ) then 1 else 0
  · decide
  · exact fun v => if v.val ∈ ([0, 1, 2, 3, 4, 5, 9, 10, 11, 12] : List ℕ) then 1 else 0
  · decide

theorem ternary_face_witnesses :
    faceColumn (regularParents 3) 3 (0, 0) ∧
    faceColumn (regularParents 3) 3 (3, 8) ∧
    faceColumn (regularParents 3) 3 (4, 9) ∧
    faceColumn (regularParents 3) 3 (5, 15) := by
  refine ⟨⟨fun _ => 0, by decide⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨fun _ => 1, by decide⟩⟩
  · exact fun v => if v.val ∈ ([0, 1, 2, 5, 6, 7, 8, 9, 10] : List ℕ) then 1 else 0
  · decide
  · exact fun v => if v.val ∈ ([0, 1, 2, 3, 5, 6, 7, 8, 9, 10] : List ℕ) then 1 else 0
  · decide

end RegularCubic
