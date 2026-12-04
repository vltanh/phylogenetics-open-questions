import PurvisConsensus.Data

namespace PurvisConsensus

/-- Check one certificate row for each item, requiring the lengths to agree. -/
def checkZip {α β : Type} (test : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a :: as, b :: bs => test a b && checkZip test as bs
  | _, _ => false

theorem checkZip_sound {α β : Type} (test : α → β → Bool) {xs : List α} {ys : List β}
    (h : checkZip test xs ys = true) {x : α} (hx : x ∈ xs) :
    ∃ y ∈ ys, test x y = true := by
  induction xs generalizing ys with
  | nil => simp at hx
  | cons a as ih =>
    cases ys with
    | nil => simp [checkZip] at h
    | cons b bs =>
      obtain ⟨hab, htail⟩ := Bool.and_eq_true_iff.mp h
      rcases List.mem_cons.mp hx with rfl | hm
      · exact ⟨b, List.mem_cons_self, hab⟩
      · obtain ⟨y, hy, htest⟩ := ih htail hm
        exact ⟨y, List.mem_cons_of_mem _ hy, htest⟩

/-- Ensure the output of a join is exactly the table entry at the supplied index. -/
def checkJoinIndex (table : FamilyIndex) (H : Family) (index : Nat) : Bool :=
  match table.find index with
  | some K => decide (H = K)
  | none => false

theorem checkJoinIndex_sound {table : FamilyIndex} {H : Family} {index : Nat}
    (h : checkJoinIndex table H index = true) : H ∈ table.entries := by
  unfold checkJoinIndex at h
  split at h
  next K hk =>
    rw [of_decide_eq_true h]
    exact FamilyIndex.find_mem hk
  next => contradiction

/-- Each pair of input rows certifies joins both with and without the new cluster. -/
def checkJoins (A B : Mask) (rows : List (List (Nat × Nat))) : Bool :=
  let table := familyIndex (union A B)
  checkZip (fun H row =>
    checkZip (fun K indices => checkJoinIndex table (joinFamily false A B H K) indices.1 &&
      checkJoinIndex table (joinFamily true A B H K) indices.2) (familyTable B) row)
    (familyTable A) rows

theorem checkJoins_sound {A B : Mask} {rows : List (List (Nat × Nat))}
    (verified : checkJoins A B rows = true) :
    ∀ H ∈ familyTable A, ∀ K ∈ familyTable B, ∀ keep : Bool,
      joinFamily keep A B H K ∈ familyTable (union A B) := by
  intro H hH K hK keep
  unfold checkJoins at verified
  obtain ⟨row, _, hrow⟩ := checkZip_sound _ verified hH
  obtain ⟨indices, _, hindices⟩ := checkZip_sound _ hrow hK
  rcases Bool.and_eq_true_iff.mp hindices with ⟨hfalse, htrue⟩
  cases keep
  · simpa only [familyTable] using checkJoinIndex_sound hfalse
  · simpa only [familyTable] using checkJoinIndex_sound htrue

def VerifiedFamily (H : Family) : Prop :=
  (H = target ∨ 18 ≤ score H) ∧
    GoodCert H (certificate (costA H) (costB H) (costC H)) ∧
    (Displays H 0 1 2 → ¬ Displays H 1 2 0) ∧
    (Nests H 3 4 → ¬ Nests H 6 1)

instance (H : Family) : Decidable (VerifiedFamily H) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

def checkFamily (H : Family) : Bool := decide (VerifiedFamily H)

theorem checkChunk (offset count : Nat)
    (head : (((familyTable 63).drop offset).take count).all checkFamily = true)
    (tail : ((familyTable 63).drop (offset + count)).all checkFamily = true) :
    ((familyTable 63).drop offset).all checkFamily = true := by
  have h := List.take_append_drop count ((familyTable 63).drop offset)
  rw [← h, List.all_append, List.drop_drop, head, tail]
  rfl

abbrev JoinRow := (Mask × Mask) × List (List (Nat × Nat))

def checkJoinRow (row : JoinRow) : Bool := checkJoins row.1.1 row.1.2 row.2

def disjointPairs : List (Mask × Mask) :=
  (List.finRange 64).flatMap fun a =>
    ((List.finRange 64).filter fun b => decide (a ≠ 0 ∧ b ≠ 0) && disjoint a b).map
      (fun b => (a, b))

theorem mem_disjointPairs (A B : Mask) (ha : A ≠ 0) (hb : B ≠ 0)
    (h : disjoint A B = true) : (A, B) ∈ disjointPairs := by
  apply List.mem_flatMap.mpr
  refine ⟨A, List.mem_finRange _, List.mem_map.mpr ⟨B, ?_, rfl⟩⟩
  simp [ha, hb, h]

end PurvisConsensus
