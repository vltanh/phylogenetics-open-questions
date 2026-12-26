module
public import Alloc.Window
@[expose] public noncomputable section
namespace Alloc
open Finset

theorem flip_mem (p : ℕ → Prop) (n i : ℕ) :
    i ∈ flips p n ↔ i < n ∧ ¬(p i ↔ p (i+1)) := by
  classical
  unfold flips
  rw [mem_filter,mem_range]

theorem variation (p : ℕ → Prop) (n : ℕ) (conv : ConvexOnSteps p) :
    (flips p n).card ≤ 2 := by
  classical
  let A := (flips p n).filter p
  let B := (flips p n).filter (fun i => ¬ p i)
  have sub : flips p n ⊆ A ∪ B := by
    intro i hi
    by_cases h : p i
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,h⟩)
  have stop (i j : ℕ) (hi : i ∈ A) (hj : j ∈ A) (lt : i < j) : False := by
    obtain ⟨f,v⟩ := mem_filter.mp hi
    have e := (mem_filter.mp (show i ∈ (range n).filter (fun k => ¬(p k ↔ p (k+1))) from f)).2
    exact e ⟨fun _ => conv i (i+1) j (by omega) lt v (mem_filter.mp hj).2,fun _ => v⟩
  have start (i j : ℕ) (hi : i ∈ B) (hj : j ∈ B) (lt : i < j) : False := by
    have next (k : ℕ) (h : k ∈ B) : p (k+1) := by
      obtain ⟨f,v⟩ := mem_filter.mp h
      have e := (mem_filter.mp (show k ∈ (range n).filter (fun i => ¬(p i ↔ p (i+1))) from f)).2
      by_contra no
      exact e (iff_of_false v no)
    exact (mem_filter.mp hj).2 (conv (i+1) j (j+1) lt (by omega) (next i hi) (next j hj))
  have one (S : Finset ℕ) (h : ∀ i j : ℕ, i ∈ S → j ∈ S → i < j → False) : S.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    exact le_antisymm (le_of_not_gt (h j i hj hi)) (le_of_not_gt (h i j hi hj))
  exact (card_le_card sub).trans ((card_union_le A B).trans (Nat.add_le_add (one A stop) (one B start)))

theorem meetings {K L : Type} [Fintype K] [Fintype L] (w : Price) (u : ℝ)
    (x : Routes K) (y : Routes L) (n : ℕ)
    (sx : ∀ i, Short w u n (x i)) (sy : ∀ j, Short w u n (y j)) :
    (events x y n).card ≤ Fintype.card K * Fintype.card L * 2 := by
  have each (ij : K × L) : (flips (hits x y ij) n).card ≤ 2 := by
    let p := fun i => i ≤ n ∧ hits x y ij i
    have conv : ConvexOnSteps p := by
      intro a b c ab bc ha hc
      exact ⟨bc.trans hc.1,no_return w u u n a c b _ _ (sx ij.1) (sy ij.2)
        ab bc hc.1 ha.2 hc.2 (fun h => h.le)⟩
    have sub : flips (hits x y ij) n ⊆ flips p n := by
      classical
      intro i hi
      obtain ⟨m,g⟩ := (flip_mem _ n i).mp hi
      exact (flip_mem _ n i).mpr ⟨m,fun e => g ⟨fun z => (e.mp ⟨m.le,z⟩).2,
        fun z => (e.mpr ⟨m,z⟩).2⟩⟩
    exact (card_le_card sub).trans (variation p n conv)
  unfold events
  simpa only [card_univ,Fintype.card_prod] using
    card_biUnion_le_card_mul (univ : Finset (K × L)) (fun ij => flips (hits x y ij) n)
      2 (fun ij _ => each ij)

theorem calm {K L : Type} [Fintype K] [Fintype L] (x : Routes K) (y : Routes L)
    (a b n : ℕ) (ab : a ≤ b) (bn : b ≤ n) (sep : Separate y a b)
    (size : Fintype.card K < Fintype.card L)
    (quiet : ∀ t, a ≤ t → t < b → t ∉ events x y n) :
    ∃ j, ∀ i s, a ≤ s → s ≤ b → x i s ≠ y j s := by
  classical
  apply spare x y a b ab sep size
  intro i j s le hi hit
  induction s,le using Nat.le_induction with
  | base => exact hit
  | succ s l ih =>
    apply ih (by omega)
    by_contra ne
    apply quiet s l hi
    apply mem_biUnion.mpr
    refine ⟨(i,j),mem_univ _,?_⟩
    unfold flips
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),fun h => ne (h.mpr hit)⟩

theorem line_interval (a b : ℝ) (t : ℕ → ℝ) (inc : Monotone t) :
    ConvexOnSteps (fun i => a * t i + b < 0) := by
  intro i j k l r hi hk
  rcases le_total 0 a with h | h
  · exact lt_of_le_of_lt (add_le_add_left (mul_le_mul_of_nonneg_left (inc r) h) b) hk
  · exact lt_of_le_of_lt (add_le_add_left (mul_le_mul_of_nonpos_left (inc l) h) b) hi

end Alloc
