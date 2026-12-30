module

public import SparseBirooted.OrderDefs

@[expose] public section

namespace SparseBirooted

open SparseBirooted.Order

variable {α : Type} {m : Nat}

/-- `lem:orders` The ordering constraints have linear length and distinct entries within each triple. -/
theorem encode_size (Q : Fin m → Clause α) :
    (encode Q).length = 14 * m ∧ ∀ t ∈ encode Q, distinct t := by
  constructor
  · have h (I : List (Fin m)) :
        (I.flatMap (fun i => encodeRow (Q i) i false ++ encodeRow (Q i) i true)).length =
          14 * I.length := by
      induction I with
      | nil => simp
      | cons i is ih =>
        rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
        have hm (b : Bool) : (encodeRow (Q i) i b).length = 7 := by rfl
        rw [List.length_append,hm,hm]
        omega
    simpa only [encode,List.length_finRange] using h (List.finRange m)
  · have h (i : Fin m) (b : Bool) (t : OrderTriple α m)
        (ht : t ∈ encodeRow (Q i) i b) : distinct t := by
      rcases List.mem_cons.mp ht with rfl|ht
      · simp [distinct]
      obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp ht
      simp only [arm,List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with rfl|rfl <;> simp [distinct]
    intro t ht
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp ht
    exact (List.mem_append.mp hi).elim (h i false t) (h i true t)

private def breakTies [DecidableEq α] (B : List (OrderTriple α m)) (r : Point α m → Int)
    (x : Point α m) : Int :=
  ((labels B).length + 1 : Int) * r x + (labels B).idxOf x

private theorem rank_lt [DecidableEq α] (B : List (OrderTriple α m)) (r : Point α m → Int)
    (x y : Point α m) (h : r x < r y) : breakTies B r x < breakTies B r y := by
  have hp := Int.mul_le_mul_of_nonneg_left (show r x + 1 ≤ r y by omega)
    (show 0 ≤ ((labels B).length + 1 : Int) by omega)
  rw [Int.mul_add, Int.mul_one] at hp
  have h1 := List.idxOf_le_length (l := labels B) (a := x)
  unfold breakTies
  omega

/-- `lem:orders` Ties between unrelated points can be broken without invalidating a strict triple. -/
theorem rank_order [DecidableEq α] (B : List (OrderTriple α m)) (r : Point α m → Int)
    (h : realizes B r) :
    ∃ s, realizes B s ∧ ∀ x ∈ labels B, ∀ y ∈ labels B, s x = s y → x = y := by
  refine ⟨breakTies B r,?_,?_⟩
  · intro t ht
    exact (h t ht).imp (fun h => ⟨rank_lt B r _ _ h.1, rank_lt B r _ _ h.2⟩)
      (fun h => ⟨rank_lt B r _ _ h.1, rank_lt B r _ _ h.2⟩)
  · intro x hx y _ e
    have he : r x = r y := by
      rcases lt_trichotomy (r x) (r y) with a|a|a
      · exact (ne_of_lt (rank_lt B r _ _ a) e).elim
      · exact a
      · exact (ne_of_lt (rank_lt B r _ _ a) e.symm).elim
    unfold breakTies at e
    rw [he] at e
    exact (List.idxOf_inj hx).mp (by omega)

private def mixed (x y z : Bool) : Prop := ¬(x = y ∧ y = z)

private theorem rows_sound (a b c t f : Bool) :
    mixed a b t → mixed (!t) c f → a ≠ f ∨ b ≠ f ∨ c ≠ f := by
  unfold mixed
  revert a b c t f
  decide

private theorem rows_complete (a b c : Bool) :
    a = true ∨ b = true ∨ c = true →
    mixed a b (!(a || b)) ∧ mixed (a || b) c false := by
  unfold mixed
  revert a b c
  decide

private def color (r : Point α m → Int) (v : Atom α m) : Bool :=
  decide (r .origin < r (.anchor v true))

private theorem port_side (q : Clause α) (i : Fin m) (b : Bool) (r : Point α m → Int)
    (hr : realizes (encodeRow q i b) r) (j : Fin 3) :
    decide (r .origin < r (.port i b j)) =
      if j = 1 then !(readLit (color r) (row q i b j)) else readLit (color r) (row q i b j) := by
  have h : realizes (arm i b j (row q i b j)) r := fun _ ht =>
    hr _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨j,List.mem_finRange j,ht⟩))
  have hh : ∀ t, realizes (arm i b j t) r →
      decide (r .origin < r (.port i b j)) =
        if j = 1 then !(readLit (color r) t) else readLit (color r) t := by
    rintro ⟨v,s⟩ ht
    have h1 := ht _ List.mem_cons_self
    have h2 := ht _ (List.mem_cons_of_mem _ List.mem_cons_self)
    apply Bool.eq_iff_iff.mpr
    cases s <;> by_cases he : j = 1 <;>
      simp [readLit, color,he,between] at h1 h2 ⊢ <;> omega
  exact hh _ h

private theorem read_row (q : Clause α) (i : Fin m) (b : Bool) (r : Point α m → Int)
    (hr : realizes (encodeRow q i b) r) :
    mixed (readLit (color r) (row q i b 0)) (readLit (color r) (row q i b 1))
      (readLit (color r) (row q i b 2)) := by
  have a := port_side q i b r hr 0
  have c := port_side q i b r hr 1
  have d := port_side q i b r hr 2
  have e := hr _ List.mem_cons_self
  simp [between] at a c d e
  unfold mixed
  rw [← a,← d]
  intro h
  rw [← h.1] at c
  have hc := Bool.eq_iff_iff.mp c
  have he := Bool.eq_iff_iff.mp (h.1.trans h.2)
  simp [decide_eq_false_iff_not] at hc he
  omega

/-- `lem:orders` An ordering induces a satisfying assignment. -/
theorem encode_sound (Q : Fin m → Clause α) (r : Point α m → Int)
    (hr : realizes (encode Q) r) : ∃ f, accepts Q f := by
  let g := color r
  let f : α → Bool := fun v => g (.inl v) != g (.inr none)
  have eq (j : Signed α) : readLit f j = true ↔ readLit g (liftLit j) ≠ g (.inr none) := by
    obtain ⟨v,b⟩ := j
    cases b <;> cases h : g (.inl v) <;> cases k : g (.inr none) <;> simp [f, readLit,liftLit,h,k]
  refine ⟨f,?_⟩
  intro i
  have ht (b : Bool) : realizes (encodeRow (Q i) i b) r := by
    intro t hm
    apply hr
    apply List.mem_flatMap.mpr
    refine ⟨i,List.mem_finRange i,List.mem_append.mpr ?_⟩
    cases b
    · exact .inl hm
    · exact .inr hm
  rw [eq,eq,eq]
  apply rows_sound _ _ _ (g (.inr (some i)))
  · exact read_row _ i false r (ht false)
  · exact read_row _ i true r (ht true)

private def number (b : Bool) (r : Int) : Int := if b then r else -r

private def position (x y z : Bool) (j : Fin 3) : Int :=
  if j = 0 then number x (if x = z then 1 else 3)
  else if j = 1 then number (!y) 2 else number z 3

private def assignment (Q : Fin m → Clause α) (f : α → Bool) : Atom α m → Bool
  | .inl v => f v
  | .inr none => false
  | .inr (some i) => !(readLit f (Q i).a || readLit f (Q i).b)

private def coordinate (Q : Fin m → Clause α) (f : α → Bool) : Point α m → Int
  | .origin => 0
  | .anchor v b => number (readLit (assignment Q f) (v,b)) 4
  | .port i b j =>
    let t := fun k => readLit (assignment Q f) (row (Q i) i b k)
    position (t 0) (t 1) (t 2) j

private theorem arm_ok (Q : Fin m → Clause α) (f : α → Bool) (i : Fin m) (b : Bool)
    (j : Fin 3) : realizes (arm i b j (row (Q i) i b j)) (coordinate Q f) := by
  have h1 : ∀ u : Bool, between (number u 4) 0 (number (!u) 4) := by unfold between; decide
  have h2 : ∀ (x y z : Bool),
      between (number x 4) (position x y z 0) 0 ∧
      between (number (!y) 4) (position x y z 1) 0 ∧
      between (number z 4) (position x y z 2) 0 := by unfold between; decide
  have h3 (v : Signed (Atom α m)) :
      readLit (assignment Q f) (v.1,!v.2) = !(readLit (assignment Q f) v) := by
    obtain ⟨v,s⟩ := v
    cases s <;> simp [readLit]
  intro t ht
  simp only [arm,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact h1 _
  · have hh := h2 (readLit (assignment Q f) (row (Q i) i b 0))
      (readLit (assignment Q f) (row (Q i) i b 1))
      (readLit (assignment Q f) (row (Q i) i b 2))
    have hc : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hc with rfl|rfl|rfl
    · exact hh.1
    · simp only [coordinate,ite_true,h3]
      exact hh.2.1
    · exact hh.2.2

private theorem row_ok (Q : Fin m → Clause α) (f : α → Bool) (h : accepts Q f)
    (i : Fin m) (b : Bool) : realizes (encodeRow (Q i) i b) (coordinate Q f) := by
  have hu : ∀ x y z : Bool, mixed x y z →
      between (position x y z 0) (position x y z 1) (position x y z 2) := by
    unfold mixed between
    decide
  intro t ht
  rcases List.mem_cons.mp ht with rfl|ht
  · apply hu
    have hh := rows_complete _ _ _ (h i)
    cases b
    · exact hh.1
    · change mixed (!(!(readLit f (Q i).a || readLit f (Q i).b)))
        (readLit f (Q i).c) false
      rw [Bool.not_not]
      exact hh.2
  obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp ht
  exact arm_ok Q f i b j _ hj

/-- `lem:orders` A satisfying assignment provides integer coordinates. -/
theorem encode_complete (Q : Fin m → Clause α) (f : α → Bool) (h : accepts Q f) :
    ∃ r, realizes (encode Q) r := by
  refine ⟨coordinate Q f,?_⟩
  intro t ht
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp ht
  exact (List.mem_append.mp hi).elim (row_ok Q f h i false t) (row_ok Q f h i true t)

/-- `lem:orders` Satisfiability is equivalent to strict betweenness on all used points. -/
theorem betweenness_iff [DecidableEq α] (Q : Fin m → Clause α) :
    (∃ f, accepts Q f) ↔ ∃ r, realizes (encode Q) r ∧
      ∀ x ∈ labels (encode Q), ∀ y ∈ labels (encode Q), r x = r y → x = y := by
  constructor
  · rintro ⟨f,h⟩
    obtain ⟨r,hr⟩ := encode_complete Q f h
    exact rank_order (encode Q) r hr
  · rintro ⟨r,hr,_⟩
    exact encode_sound Q r hr

end SparseBirooted
