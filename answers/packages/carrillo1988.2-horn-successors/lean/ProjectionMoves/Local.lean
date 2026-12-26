module
public import ProjectionMoves.Defs
public section
namespace ProjectionMoves

/-- The Carrillo-Lipman scalar certificate for each individual through-cell bound. -/
theorem pair_budget {P : Type*} [Fintype P] [DecidableEq P] (cost opt : P → ℕ)
    (lower : ∀ p, opt p ≤ cost p) (U : ℕ) (upper : ∑ p,cost p ≤ U)
    (p : P) (r : ℕ) (throughCell : r ≤ cost p) :
    r + (∑ j ∈ Finset.univ.erase p,opt j) ≤ U := by
  classical
  calc
    _ ≤ cost p + ∑ j ∈ Finset.univ.erase p,cost j :=
      Nat.add_le_add throughCell (Finset.sum_le_sum (fun j _ => lower j))
    _ = ∑ j,cost j := Finset.add_sum_erase _ _ (Finset.mem_univ p)
    _ ≤ U := upper

/-- All admissible destination coordinates, including the zero mask before filtering,
are described exactly by the unary bans, two implication directions, and conflicts. -/
theorem local_iff {I} (N : Cell I) (B : I → I → ℕ → ℕ → Prop) (x : Cell I) (m : Mask I)
    (current : cellOK N B x) :
    cellOK N B (bump x m) ↔
      model (fun i => x i=N i) (forces B x) (conflict B x) (fun i => m i=true) := by
  obtain ⟨bound,here⟩ := current
  constructor
  · rintro ⟨nb,ok⟩
    refine ⟨?_,?_,?_⟩
    · intro i mi eq
      have h := nb i
      simp [bump,mi,eq] at h
    · intro i j mi force
      cases mj : m j with
      | true => rfl
      | false =>
        rcases force with h | h
        · exact False.elim (h (by simpa [bump,mi,mj] using ok i j))
        · exact False.elim (h (by simpa [bump,mi,mj] using ok j i))
    · intro i j mi mj con
      exact con (by simpa [bump,mi,mj] using ok i j)
  · rintro ⟨cap,imp,conf⟩
    constructor
    · intro i
      cases hi : m i with
      | false => simpa [bump,hi] using bound i
      | true => have ne := cap i hi; have := bound i; simp [bump,hi]; omega
    · intro i j
      cases hi : m i <;> cases hj : m j
      · simpa [bump,hi,hj] using here i j
      · simp only [bump,hi,hj,Bool.toNat_false,Bool.toNat_true,Nat.add_zero]
        by_contra no
        have := imp j i hj (Or.inr no)
        simp [hi] at this
      · simp only [bump,hi,hj,Bool.toNat_false,Bool.toNat_true,Nat.add_zero]
        by_contra no
        have := imp i j hi (Or.inl no)
        simp [hj] at this
      · simpa [bump,hi,hj,conflict] using (not_not.mp (conf i j hi hj))

private theorem reach_closed {I} {imp : I → I → Prop} {p : I → Prop}
    (h : ∀ i j, p i → imp i j → p j) {i j} (r : Relation.ReflTransGen imp i j) (hi : p i) :
    p j := by
  induction r with
  | refl => exact hi
  | tail _ e ih => exact h _ _ ih e

/-- The least implication closure decides extension of an arbitrary partial mask. -/
theorem prefix_iff {I} (ban : I → Prop) (imp clashes : I → I → Prop) (pos neg : I → Prop) :
    feasible ban imp clashes pos neg ↔
      (∀ i, closure imp pos i → ¬ban i ∧ ¬neg i) ∧
        ∀ i j, closure imp pos i → closure imp pos j → ¬clashes i j := by
  constructor
  · rintro ⟨m,⟨cap,fwd,conf⟩,yes,no⟩
    have sub {i} (h : closure imp pos i) : m i := by
      obtain ⟨j,hj,r⟩ := h
      exact reach_closed fwd r (yes j hj)
    exact ⟨fun i h => ⟨cap i (sub h),fun n => no i n (sub h)⟩,
      fun i j hi hj => conf i j (sub hi) (sub hj)⟩
  · rintro ⟨cap,conf⟩
    refine ⟨closure imp pos,⟨fun i h => (cap i h).1,?_,conf⟩,
      fun i h => ⟨i,h,.refl⟩,fun i n h => (cap i h).2 n⟩
    rintro i j ⟨a,h,r⟩ e
    exact ⟨a,h,r.tail e⟩

theorem edge_iff {I} (N : Cell I) (B : I → I → ℕ → ℕ → Prop) (x : Cell I) (m : Mask I)
    (h : cellOK N B x) : edge N B x m ↔ nextModels N B x m :=
  and_congr_right (fun _ => local_iff N B x m h)

private theorem walks_iff {I} (N : Cell I) (B : I → I → ℕ → ℕ → Prop)
    (x : Cell I) (p : List (Mask I)) (y : Cell I) (h : cellOK N B x) :
    Walk (edge N B) x p y ↔ Walk (nextModels N B) x p y := by
  induction p generalizing x with
  | nil => constructor <;> intro hh <;> cases hh <;> exact .nil _
  | cons m rest ih =>
    constructor
    · intro w
      cases w with
      | cons e tail => exact .cons ((edge_iff _ _ _ _ h).mp e) ((ih _ e.2).mp tail)
    · intro w
      cases w with
      | cons e tail =>
        have actual := (edge_iff _ _ _ _ h).mpr e
        exact .cons actual ((ih _ actual.2).mpr tail)

/-- The two constructions preserve every admissible mask path and thus all score ties. -/
theorem path_iff {I} (N : Cell I) (B : I → I → ℕ → ℕ → Prop)
    (x : Cell I) (p : List (Mask I)) (y : Cell I) (h : cellOK N B x) :
    Walk (edge N B) x p y ↔ Walk (nextModels N B) x p y := walks_iff _ _ _ _ _ h

end ProjectionMoves
