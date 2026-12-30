module

public import ThinBinets.LiftData
public import ThinBinets.Variance
public import Mathlib.Data.Fintype.Sigma

set_option autoImplicit false

@[expose] public section

namespace ThinBinets
noncomputable section
open scoped Classical
open Finset Function

variable {X : Type}

/-- `lem:palette` Disjoint residue sets approximate each pair's weights to within one residue and preserve zero weights. -/
theorem palette (F : Type) [Fintype F] [Nonempty F] (w : Fin 3 → ℝ)
    (h : ∀ c, 0 ≤ w c) (b : ∑ c, w c ≤ 1) :
    ∃ m : F → Option (Fin 3), rounded w m := by
  let n (c) := ⌊FieldSize F * w c⌋₊
  have p := field_pos F
  have l (c) : (n c : ℝ) ≤ FieldSize F * w c := Nat.floor_le (mul_nonneg p.le (h c))
  have total : (∑ c, (n c:ℝ)) ≤ FieldSize F := by
    refine (sum_le_sum (fun c _ => l c)).trans ?_
    rw [← mul_sum]
    exact mul_le_of_le_one_right p.le b
  have card : Fintype.card (Σ c, Fin (n c)) ≤ Fintype.card F := by
    simp only [Fintype.card_sigma,Fintype.card_fin]
    unfold FieldSize at total
    exact_mod_cast total
  obtain ⟨e⟩ := Embedding.nonempty_of_card_le card
  let m (z : F) := if u : ∃ j, e j = z then some (Classical.choose u).1 else none
  have mem (c : Fin 3) (z : F) : m z = some c ↔ ∃ i : Fin (n c), e ⟨c,i⟩ = z := by
    constructor
    · unfold m
      split
      · rename_i u
        intro hc
        obtain rfl := Option.some.inj hc
        exact ⟨(Classical.choose u).2,Classical.choose_spec u⟩
      simp
    · rintro ⟨i,rfl⟩
      have u : ∃ j, e j = e ⟨c,i⟩ := ⟨_,rfl⟩
      unfold m
      rw [dite_eq_left u,e.injective (Classical.choose_spec u)]
  refine ⟨m,?_⟩
  intro c
  have num : ∑ z, bit m c z = (n c:ℝ) := by
    unfold bit
    rw [sum_boole]
    let f : Fin (n c) → F := fun i => e ⟨c,i⟩
    have eq : (univ.filter fun z => m z = some c) = univ.image f := by
      ext z
      simp [mem,f]
    have inj : Injective f := by
      intro i j h
      simpa using e.injective h
    rw [eq,card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  constructor
  · rw [density,num,abs_sub_le_iff]
    constructor
    · field_simp
      linarith [l c]
    field_simp
    unfold n
    linarith [Nat.lt_floor_add_one (FieldSize F * w c)]
  intro zero z hz
  obtain ⟨i,_⟩ := (mem c z).mp hz
  simpa [n,zero] using i.isLt

theorem triangular_bounded {w : Reward X} {r : X → ℕ} (h : Triangular r w) :
    Bounded w := by
  intro x y c
  exact ⟨(h x y).1 c,(single_le_sum (f:=w x y) (fun c _ => (h x y).1 c)
    (mem_univ c)).trans (h x y).2.1⟩

theorem unique_bit {F : Type} (m : F → Option (Fin 3)) (z : F) :
    ∑ c, bit m c z ≤ 1 := by
  cases e : m z <;> simp [bit,e]

/-- `lem:thin` Rounding an oriented reward table gives a thin instance on the clone set. -/
theorem sparse_blow {F : Type} [Field F] [Fintype F] {w : Reward X} {r : X → ℕ}
    (h : Triangular r w) {m : Paint X F} (close : ∀ x y, rounded (w x y) (m x y)) :
    SparseSet (blow m) := by
  have zero (x y : X × Cloud F) (no : ¬r x.1 < r y.1) (c) : blow m x y c = 0 := by
    have z := ((h x.1 y.1).2.2.resolve_left no) c
    simp [blow,bit,(close _ _ c).2 z]
  refine ⟨?_,?_,fun x c => zero x x (lt_irrefl _) c⟩
  · intro x y c
    unfold blow bit
    split <;> simp
  intro x y
  by_cases lt : r x.1 < r y.1
  · rw [sum_eq_zero (s:=univ) (f:=blow m y x)
      (fun c _ => zero y x (not_lt_of_ge lt.le) c),add_zero]
    exact unique_bit _ _
  rw [sum_eq_zero (s:=univ) (f:=blow m x y) (fun c _ => zero x y lt c),zero_add]
  exact unique_bit _ _

end
end ThinBinets
