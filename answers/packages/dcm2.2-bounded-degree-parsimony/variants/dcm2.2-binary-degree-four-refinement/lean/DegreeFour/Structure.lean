import DegreeFour.Defs

namespace DegreeFour

lemma erase_gadget (r : Resolution) (a b tail : Tree) :
    erase (gadget r a b tail) = gadget r (erase a) (erase b) (erase tail) := by
  cases r <;> rfl

lemma erase_neutralSpine (rs : List Resolution) :
    erase (neutralSpine rs) = shapeSpine rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
      simp only [neutralSpine, erase_gadget, ih, shapeSpine]
      rfl

lemma erase_activeSpine (reverse : Bool) (rs : List Resolution) (i : ℕ) :
    erase (activeSpine reverse rs i) = shapeSpine rs := by
  induction rs generalizing i with
  | nil => rfl
  | cons r rs ih =>
      cases i with
      | zero =>
          cases reverse <;>
            simp [activeSpine, erase_gadget, erase_neutralSpine, shapeSpine,
              zeroPort, onePort, neutralPort, erase]
      | succ i =>
          simp only [activeSpine, erase_gadget, ih, shapeSpine]
          rfl

lemma erase_pairSpine (rs : List Resolution) (i j : ℕ) :
    erase (pairSpine rs i j) = shapeSpine rs := by
  induction rs generalizing i j with
  | nil => rfl
  | cons r rs ih =>
      cases j with
      | zero =>
          simp only [pairSpine, erase_gadget, erase_neutralSpine, shapeSpine]
          rfl
      | succ j =>
          cases i with
          | zero =>
              simp only [pairSpine, erase_gadget, erase_activeSpine, shapeSpine]
              rfl
          | succ i =>
              simp only [pairSpine, erase_gadget, ih, shapeSpine]
              rfl

/-- All vertex and edge sites are evaluated on one and the same binary shape. -/
theorem common_topology (rs : List Resolution) (i j : ℕ) :
    erase (vertexTree rs i) = commonShape rs ∧
      erase (edgeTree rs i j) = commonShape rs := by
  simp [vertexTree, edgeTree, commonShape, erase, erase_activeSpine, erase_pairSpine]

lemma leafCount_erase (t : Tree) : leafCount (erase t) = leafCount t := by
  induction t with
  | leaf b => rfl
  | fork a b ha hb => simp [erase, leafCount, ha, hb]

lemma leafCount_gadget (r : Resolution) (a b tail : Tree) :
    leafCount (gadget r a b tail) = leafCount a + leafCount b + leafCount tail := by
  cases r <;> simp [gadget, leafCount, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

lemma leafCount_shapeSpine (rs : List Resolution) :
    leafCount (shapeSpine rs) = 4 * rs.length + 1 := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
      simp only [shapeSpine, leafCount_gadget, ih]
      simp [zeroPort, leafCount, Nat.mul_add] <;> omega

/-- Exact taxon count of each explicitly constructed site tree. -/
theorem taxon_count (rs : List Resolution) (i j : ℕ) :
    leafCount (vertexTree rs i) = 4 * rs.length + 2 ∧
      leafCount (edgeTree rs i j) = 4 * rs.length + 2 := by
  have hs : leafCount (commonShape rs) = 4 * rs.length + 2 := by
    simp [commonShape, leafCount, leafCount_shapeSpine] <;> omega
  have hv := congrArg leafCount (common_topology rs i j).1
  have he := congrArg leafCount (common_topology rs i j).2
  simpa only [leafCount_erase, hs] using And.intro hv he

end DegreeFour
