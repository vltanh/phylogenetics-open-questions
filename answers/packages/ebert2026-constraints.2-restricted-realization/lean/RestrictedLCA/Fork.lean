module

public import RestrictedLCA.GeometryDefs

@[expose] public noncomputable section

open RestrictedLCA
open scoped Classical

namespace RestrictedLCAProof

variable {V : Type} [PartialOrder V] {C : Set V} {U A B x y v : V}

lemma join_swap (h : JoinAt C x y v) : JoinAt C y x v :=
  ⟨h.1, h.2.2.1, h.2.1, fun w hw a b => h.2.2.2 w hw b a⟩

lemma side_low (h : Side A B x false) : x ≤ A ∧ ¬x ≤ B := h

lemma side_high (h : Side A B x true) : x ≤ B ∧ ¬x ≤ A := h

lemma join_colour (h : Fork C U A B) (hxy : JoinAt C x y v)
    (a b : Bool) (hx : Side A B x a) (hy : Side A B y b) :
    (a = false ∧ b = false ∧ v ≤ A) ∨ (a = true ∧ b = true ∧ v ≤ B) ∨
      (a ≠ b ∧ v = U) := by
  cases a <;> cases b
  · exact .inl ⟨rfl, rfl, hxy.2.2.2 A h.1 (side_low hx).1 (side_low hy).1⟩
  · exact .inr (.inr ⟨by decide, h.2.2.2.2 _ _ _ hx hy hxy⟩)
  · exact .inr (.inr ⟨by decide, h.2.2.2.2 _ _ _ hy hx (join_swap hxy)⟩)
  · exact .inr (.inl ⟨rfl, rfl, hxy.2.2.2 B h.2.1 (side_high hx).1 (side_high hy).1⟩)

theorem equality_colours {V : Type} [PartialOrder V] (C : Set V) (U A B : V)
    (fork : Fork C U A B) (x y z w v : V) (a b c d : Bool)
    (hx : Side A B x a) (hy : Side A B y b) (hz : Side A B z c) (hw : Side A B w d)
    (hxy : JoinAt C x y v) (hzw : JoinAt C z w v) : boolEquality a b c d := by
  have h1 := join_colour fork hxy a b hx hy
  have h2 := join_colour fork hzw c d hz hw
  have ha := fork.2.2.1.not_ge
  have hb := fork.2.2.2.1.not_ge
  have hn : ¬(v ≤ A ∧ v ≤ B) := by
    rintro ⟨hva, hvb⟩
    cases a
    · exact (side_low hx).2 (hxy.2.1.trans hvb)
    · exact (side_high hx).2 (hxy.2.1.trans hva)
  unfold boolEquality
  grind

theorem anchor_query {V : Type} [PartialOrder V] (C : Set V) (U A B : V)
    (fork : Fork C U A B) (x y z v w : V) (d : Bool)
    (hx : Side A B x d) (hy : Side A B y false) (hz : Side A B z true)
    (hxy : JoinAt C x y v) (hxz : JoinAt C x z w) :
    (U ≤ v ↔ d = true) ∧ (w < U ↔ d = true) := by
  have h1 := join_colour fork hxy d false hx hy
  have h2 := join_colour fork hxz d true hx hz
  have ha := fork.2.2.1.not_ge
  have hb : w ≤ B → w < U := fun h => h.trans_lt fork.2.2.2.1
  grind

theorem lane_table (a b c d : Bool) :
    (if a = b then some a else none) = (if c = d then some c else none) ↔
      boolEquality a b c d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp [boolEquality]

theorem cover_fork {V : Type} [PartialOrder V] (C : Set V) (U A B : V) (hu : U ∈ C)
    (h : TwoCover C U A B) : Fork C U A B := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩
  intro x y v hx hy hxy
  have hv := hxy.2.2.2 U hu ((side_low hx).1.trans h.2.2.1.le)
    ((side_high hy).1.trans h.2.2.2.1.le)
  rcases hv.eq_or_lt with he | hl
  · exact he
  rcases h.2.2.2.2 v hxy.1 hl with h' | h'
  · exact ((side_high hy).2 (hxy.2.2.1.trans h')).elim
  · exact ((side_low hx).2 (hxy.2.1.trans h')).elim

theorem cover_anchored {V : Type} [PartialOrder V] (C : Set V) (U A B : V)
    (h : TwoCover C U A B) (x y z : V) (hx : x < U) (hy : y < U) (hz : z < U)
    (hxc : x ∈ C) (hyc : y ∈ C) (hzc : z ∈ C)
    (hxz : JoinAt C x z U) (hyz : JoinAt C y z U) :
    ∃ b : Bool, Side A B x b ∧ Side A B y b ∧ Side A B z (!b) := by
  have ha := h.2.2.1.not_ge
  have hb := h.2.2.2.1.not_ge
  have h1 := hxz.2.2.2 A h.1
  have h2 := hxz.2.2.2 B h.2.1
  have h3 := hyz.2.2.2 A h.1
  have h4 := hyz.2.2.2 B h.2.1
  have h5 := h.2.2.2.2 x hxc hx
  have h6 := h.2.2.2.2 y hyc hy
  rcases h.2.2.2.2 z hzc hz with h8 | h8
  · exact ⟨true, by simp only [Side]; grind⟩
  · exact ⟨false, by simp only [Side]; grind⟩

theorem binary_fork {V : Type} [PartialOrder V] (U A B : V) (h : BinaryAt U A B) :
    Fork Set.univ U A B := by
  exact cover_fork _ _ _ _ (Set.mem_univ _)
    ⟨Set.mem_univ _, Set.mem_univ _, h.1, h.2.1, fun v _ => h.2.2 v⟩

theorem binary_anchored {V : Type} [PartialOrder V] (U A B : V) (h : BinaryAt U A B)
    (x y z : V) (hx : x < U) (hy : y < U) (hz : z < U)
    (hxz : JoinAt Set.univ x z U) (hyz : JoinAt Set.univ y z U) :
    ∃ b : Bool, Side A B x b ∧ Side A B y b ∧ Side A B z (!b) := by
  exact cover_anchored _ U A B
    ⟨Set.mem_univ _, Set.mem_univ _, h.1, h.2.1, fun v _ => h.2.2 v⟩ x y z hx hy hz
    (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _) hxz hyz

end RestrictedLCAProof
