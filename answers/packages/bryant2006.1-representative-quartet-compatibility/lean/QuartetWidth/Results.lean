module
public import QuartetWidth.Defs
public section
namespace QuartetWidth

theorem minimum_on_subcomponent (a : ℕ) (small big : Finset ℕ)
    (inside : a ∈ small) (nested : small ⊆ big) (h : IsLeastTaxon a big) :
    IsLeastTaxon a small := by
  exact ⟨inside, fun b hb => h.2 b (nested hb)⟩

theorem union_representative {I : Type*} (parts : I → Finset ℕ) (idx : Finset I)
    (a : ℕ) (h : IsLeastTaxon a (idx.biUnion parts)) :
    ∃ i ∈ idx, IsLeastTaxon a (parts i) := by
  obtain ⟨i, hi, ha⟩ := Finset.mem_biUnion.mp h.1
  refine ⟨i, hi, ha, ?_⟩
  intro b hb
  exact h.2 b (Finset.mem_biUnion.mpr ⟨i, hi, hb⟩)

theorem quartet_covered {V A : Type*} [DecidableEq A] (bag : Finset V)
    (r : V → Finset A) (u v : V) (hu : u ∈ bag) (hv : v ∈ bag)
    (left right : Finset A) (hl : left ⊆ r u) (hr : right ⊆ r v) :
    left ∪ right ⊆ replaceBag bag r := by
  intro x hx
  rcases Finset.mem_union.mp hx with h | h
  · exact Finset.mem_biUnion.mpr ⟨u, hu, hl h⟩
  · exact Finset.mem_biUnion.mpr ⟨v, hv, hr h⟩

theorem bag_card {V A : Type*} [DecidableEq V] [DecidableEq A]
    (bag : Finset V) (r : V → Finset A) (d : ℕ) (h : ∀ v, (r v).card ≤ d) :
    (replaceBag bag r).card ≤ bag.card*d := by
  induction bag using Finset.induction_on with
  | empty => simp [replaceBag]
  | @insert v b hv ih =>
    have eq : replaceBag (insert v b) r = r v ∪ replaceBag b r := by
      ext a
      simp [replaceBag]
    rw [eq, Finset.card_insert_of_notMem hv]
    calc
      (r v ∪ replaceBag b r).card ≤ (r v).card + (replaceBag b r).card :=
        Finset.card_union_le _ _
      _ ≤ d+b.card*d := Nat.add_le_add (h v) ih
      _ = _ := by ring

theorem width_transfer (expanded old delta k : ℕ)
    (hbag : expanded ≤ old*delta) (hdisplay : old ≤ k+1) :
    expanded ≤ delta*(k+1) := by
  calc expanded ≤ old*delta := hbag
       _ ≤ (k+1)*delta := Nat.mul_le_mul_right _ hdisplay
       _ = _ := Nat.mul_comm _ _

theorem table_correct {S : Type*} (states : List S) (complete : ∀ s, s ∈ states)
    (node : Bags S) (s : S) : accepts states node s = true ↔ Assignment node s := by
  induction node generalizing s with
  | leaf ok =>
    constructor
    · intro h
      exact Assignment.leaf ok s h
    · intro a
      cases a with | leaf _ _ h => exact h
  | fork ok l r lm rm ihl ihr =>
    simp only [accepts, Bool.and_eq_true, List.any_eq_true]
    constructor
    · rintro ⟨⟨hs, u, _, hu, hleft⟩, v, _, hv, hright⟩
      exact Assignment.fork ok l r lm rm s u v hs hu hv ((ihl u).mp hleft) ((ihr v).mp hright)
    · intro solution
      cases solution with
      | fork _ _ _ _ _ _ u v hs hu hv hleft hright =>
        exact ⟨⟨hs, u, complete u, hu, (ihl u).mpr hleft⟩,
          v, complete v, hv, (ihr v).mpr hright⟩

theorem insert_state (n : ℕ) (hn : 3 ≤ n) :
    stateCount (n+1) = (2*n-3)*stateCount n := by
  simp [stateCount, Nat.not_lt.mpr hn]

theorem small_states : stateCount 3 = 1 ∧ stateCount 4 = 3 ∧
    stateCount 5 = 15 ∧ stateCount 6 = 105 := by decide

theorem separator_bounds (w l s : ℕ) (left : l ≤ 2*w) (removed : s ≤ w) :
    l+s ≤ 3*w ∧ (3*w+1)+s ≤ 4*w+1 := by omega

end QuartetWidth
