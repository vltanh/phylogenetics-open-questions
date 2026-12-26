module
public import Alloc.Contact
@[expose] public noncomputable section
namespace Alloc
open Finset

theorem agreement {K : Type} [Fintype K] {n r : ℕ} (w : Price) (u v : ℝ) (c : Cuts n r)
    (x y : Routes K) (pt : ℕ → K → K → ℕ) (h : ℕ)
    (sx : Strong w u n x) (sy : Strong w v n y)
    (full : Full c x y) (chosen : Contacts c x y pt) (test : Checks w u v c x y pt h)
    (cap : Fintype.card K * Fintype.card K < h)
    (left : sites x 0 = sites y 0) (right : sites x n = sites y n) :
    ∀ s, s < n → arcs x s = arcs y s := by
  intro s sn
  let rec advance (a : ℕ) (ar : a ≤ r+1) (low : c.d a ≤ s)
      (same : sites x (c.d a) = sites y (c.d a)) : arcs x s = arcs y s := by
    have next : ∃ b, a < b ∧ b ≤ r+1 ∧ b ≤ a+h ∧ sites x (c.d b) = sites y (c.d b) := by
      by_cases enough : a+h ≤ r
      · obtain ⟨b,ab,up,hb⟩ := common w u v c x y pt h sx sy full chosen test cap a enough
        exact ⟨b,ab,by omega,up,hb⟩
      · have ne : a ≠ r+1 := by
          intro eq
          rw [eq,c.finish] at low
          omega
        exact ⟨r+1,by omega,le_rfl,by omega,by rw [c.finish]; exact right⟩
    obtain ⟨b,ab,br,small,hb⟩ := next
    by_cases lt : s < c.d b
    · have le := c.sorted a b ab.le br
      have bn := c.sorted b (r+1) br le_rfl
      rw [c.finish] at bn
      by_contra ne
      have better := sx.2.2 _ _ y le bn same hb ⟨s,low,lt,ne⟩
      have worse := sy.2.2 _ _ x le bn same.symm hb.symm ⟨s,low,lt,Ne.symm ne⟩
      exact (not_lt_of_ge (test.2 a b ab br small better)) worse
    · exact advance b br (by omega) hb
  termination_by r+1-a
  decreasing_by omega
  exact advance 0 (by omega) (by rw [c.start]; omega) (by rw [c.start]; exact left)

theorem spare {K L : Type} [Fintype K] [Fintype L] (x : Routes K) (y : Routes L)
    (a b : ℕ) (ab : a ≤ b) (sep : Separate y a b)
    (size : Fintype.card K < Fintype.card L)
    (steady : ∀ i j s, a ≤ s → s ≤ b → x i s = y j s → x i a = y j a) :
    ∃ j, ∀ i s, a ≤ s → s ≤ b → x i s ≠ y j s := by
  classical
  by_contra! all
  choose f t lo hi meet using all
  obtain ⟨j,k,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f size
  have z := steady (f j) j _ (lo j) (hi j) (meet j)
  rw [eq] at z
  exact ne (sep a le_rfl ab (z.symm.trans (steady (f k) k _ (lo k) (hi k) (meet k))))

theorem augment {K : Type} (x : Routes K) (z : Strand) (a b : ℕ)
    (sep : Separate x a b) (free : ∀ i s, a ≤ s → s ≤ b → x i s ≠ z s) :
    Separate (fun i : Option K => i.elim z x) a b := by
  intro s l r i j hij
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some j => exact False.elim (free j s l r hij.symm)
  | some i =>
    cases j with
    | none => exact False.elim (free i s l r hij)
    | some j => exact congrArg some (sep s l r hij)

end Alloc
