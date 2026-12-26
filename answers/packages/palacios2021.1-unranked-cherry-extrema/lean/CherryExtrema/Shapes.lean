module

public import CherryExtrema.Defs

@[expose] public section

namespace CherryExtrema

def Shape.height : Shape → ℕ
  | .leaf => 0
  | .fork a b => max a.height b.height + 1

def join (a b : Shape) : Shape :=
  if a.code ≤ b.code then .fork a b else .fork b a

theorem code_injective : Function.Injective Shape.code := by
  intro a
  induction a with
  | leaf =>
    intro b h
    cases b <;> simp [Shape.code] at h
    rfl
  | fork a b iha ihb =>
    intro c h
    cases c with
    | leaf => simp [Shape.code] at h
    | fork c d =>
      have equal : Nat.pair a.code b.code = Nat.pair c.code d.code := by
        unfold Shape.code at h
        omega
      have ⟨h₁, h₂⟩ := Nat.pair_eq_pair.mp equal
      rw [iha h₁, ihb h₂]

theorem join_comm (a b : Shape) : join a b = join b a := by
  rcases lt_trichotomy a.code b.code with h | h | h
  · simp [join, h.le, not_le.mpr h]
  · rw [code_injective h]
  · simp [join, h.le, not_le.mpr h]

theorem leaves_join (a b : Shape) : (join a b).leaves = a.leaves + b.leaves := by
  unfold join
  split <;> simp [Shape.leaves, Nat.add_comm]

theorem height_join (a b : Shape) : (join a b).height = max a.height b.height + 1 := by
  unfold join
  split <;> simp [Shape.height, Nat.max_comm]

theorem leaves_pos (a : Shape) : 0 < a.leaves := by
  induction a with
  | leaf => decide
  | fork a b ha hb => simp [Shape.leaves]; omega

theorem height_lt_leaves (a : Shape) : a.height < a.leaves := by
  induction a with
  | leaf => decide
  | fork a b ha hb =>
    have posA := leaves_pos a
    have posB := leaves_pos b
    simp only [Shape.height, Shape.leaves]
    omega

theorem canonical_fork (a b : Shape) :
    (Shape.fork a b).canonical = join a.canonical b.canonical := rfl

theorem canonical_join {a b : Shape} (ha : a.canonical = a) (hb : b.canonical = b) :
    (join a b).canonical = join a b := by
  by_cases order : a.code ≤ b.code
  · have h : join a b = .fork a b := ite_eq_left order
    rw [h, canonical_fork, ha, hb, h]
  · have h : join a b = .fork b a := ite_eq_right order
    rw [h, canonical_fork, hb, ha, join_comm b a, h]

theorem canonical_idem (a : Shape) : a.canonical.canonical = a.canonical := by
  induction a with
  | leaf => rfl
  | fork a b ha hb =>
    rw [canonical_fork]
    exact canonical_join ha hb

theorem canonical_children {a b : Shape}
    (h : (Shape.fork a b).canonical = .fork a b) :
    a.canonical = a ∧ b.canonical = b := by
  rw [canonical_fork] at h
  unfold join at h
  split at h
  · exact Shape.fork.inj h
  · obtain ⟨h₁, h₂⟩ := Shape.fork.inj h
    exact ⟨by rw [← h₁, canonical_idem], by rw [← h₂, canonical_idem]⟩

theorem join_eq_fork {a b c d : Shape} (h : join a b = .fork c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  unfold join at h
  split at h
  · exact Or.inl (Shape.fork.inj h)
  · have ⟨h₁, h₂⟩ := Shape.fork.inj h
    exact Or.inr ⟨h₂, h₁⟩

theorem join_right_injective (b : Shape) : Function.Injective (fun a => join a b) := by
  intro a c h
  change join a b = join c b at h
  by_cases ha : a.code ≤ b.code <;> by_cases hc : c.code ≤ b.code <;>
    simp [join, ha, hc] at h <;> grind

theorem mem_height_set (t : Shape) (n : ℕ) :
    t ∈ treesThroughHeight n ↔ t.canonical = t ∧ t.height ≤ n := by
  induction n generalizing t with
  | zero =>
    cases t with
    | leaf => simp [treesThroughHeight, Shape.canonical, Shape.height]
    | fork a b =>
      simp [treesThroughHeight, Shape.height]
  | succ n ih =>
    constructor
    · intro mem
      rcases Finset.mem_insert.mp mem with rfl | mem
      · exact ⟨rfl, Nat.zero_le _⟩
      · obtain ⟨⟨a,b⟩, hpair, h⟩ := Finset.mem_image.mp mem
        obtain ⟨ha,hb⟩ := Finset.mem_product.mp hpair
        obtain ⟨aC,aH⟩ := (ih a).mp ha
        obtain ⟨bC,bH⟩ := (ih b).mp hb
        change (Shape.fork a b).canonical = t at h
        rw [canonical_fork,aC,bC] at h
        subst t
        rw [height_join]
        exact ⟨canonical_join aC bC, by omega⟩
    · rintro ⟨hCan, hHeight⟩
      cases t with
      | leaf =>
        exact Finset.mem_insert_self _ _
      | fork a b =>
        obtain ⟨aC,bC⟩ := canonical_children hCan
        have aH : a.height ≤ n := by
          have h := le_max_left a.height b.height
          change max a.height b.height + 1 ≤ n+1 at hHeight
          omega
        have bH : b.height ≤ n := by
          have h := le_max_right a.height b.height
          change max a.height b.height + 1 ≤ n+1 at hHeight
          omega
        apply Finset.mem_insert_of_mem
        exact Finset.mem_image.mpr ⟨(a,b), Finset.mem_product.mpr
          ⟨(ih a).mpr ⟨aC,aH⟩, (ih b).mpr ⟨bC,bH⟩⟩, hCan⟩

theorem mem_shapes (t : Shape) (n : ℕ) :
    t ∈ shapes n ↔ t.canonical = t ∧ t.leaves = n := by
  simp only [shapes, Finset.mem_filter, mem_height_set]
  constructor
  · rintro ⟨⟨h,_⟩, hn⟩
    exact ⟨h, hn⟩
  · rintro ⟨h, rfl⟩
    exact ⟨⟨h, by have := height_lt_leaves t; omega⟩, rfl⟩

def comb : ℕ → Shape
  | 0 => .leaf
  | n + 1 => join (comb n) .leaf

theorem comb_size (n : ℕ) : (comb n).leaves = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [comb, leaves_join, ih]
    rfl

theorem comb_canonical (n : ℕ) : (comb n).canonical = comb n := by
  induction n with
  | zero => rfl
  | succ n ih => exact canonical_join ih rfl

theorem W_pos (n : ℕ) (hn : 0 < n) : 0 < W n := by
  apply Finset.card_pos.mpr
  exact ⟨comb (n - 1), (mem_shapes _ _).mpr ⟨comb_canonical _, by rw [comb_size]; omega⟩⟩

theorem W_small : W 1 = 1 ∧ W 2 = 1 ∧ W 3 = 1 := by
  decide +kernel

end CherryExtrema
