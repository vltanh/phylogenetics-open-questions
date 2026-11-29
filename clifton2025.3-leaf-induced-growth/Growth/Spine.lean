module
public import Growth.SpineWords
import Mathlib.Tactic

/-! # Decks of the three-branch spine family

The upper bound follows from a word count and the finitely many choices at
the end of the spine. The periodic construction from Growth.Lower attains
the rate for this family.
-/
@[expose] public section
namespace LeafGrowth.Spine
open Finset

private def finish : List ℕ → Option ℕ → Option ℕ
  | [], z => z
  | a :: as, z => some ((finish as z).elim a (fork a))

private def terminalChoices (t : Tree) : Finset (Option ℕ) :=
  insert none ((deck t).image some)

private theorem terminal_card (t : Tree) : (terminalChoices t).card = (deck t).card + 1 := by
  rw [terminalChoices, card_insert_of_notMem (by simp), card_image_of_injective]
  exact Option.some_injective _

private theorem deck_encoding (js : List Tree) (t : Tree) {a : ℕ} (h : a ∈ deck (attach js t)) :
    ∃ w ∈ words js, ∃ z ∈ terminalChoices t, finish w z = some a := by
  induction js generalizing a with
  | nil => exact ⟨[], by simp [words], some a, by simp [terminalChoices, show a ∈ deck t from h], rfl⟩
  | cons j js ih =>
    rcases mem_merge.mp h with hj | hs | ⟨b,hb,c,hc,rfl⟩
    · exact ⟨[a], mem_union_right _ (mem_image.mpr
        ⟨(a,[]), mem_product.mpr ⟨hj,empty_word js⟩, rfl⟩),
        none, by simp [terminalChoices], rfl⟩
    · obtain ⟨w,hw,z,hz,e⟩ := ih hs
      exact ⟨w, mem_union_left _ hw, z, hz, e⟩
    · obtain ⟨w,hw,z,hz,e⟩ := ih hc
      exact ⟨b::w, mem_union_right _ (mem_image.mpr ⟨(b,w), mem_product.mpr ⟨hb,hw⟩, rfl⟩),
        z, hz, by simp [finish, e]⟩

private theorem deck_card_le (js : List Tree) (t : Tree) :
    (deck (attach js t)).card ≤ (words js).card * ((deck t).card + 1) := by
  have h : (deck (attach js t)).image some ⊆
      ((words js) ×ˢ terminalChoices t).image (fun q => finish q.1 q.2) := by
    intro q hq
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hq
    obtain ⟨w,hw,z,hz,e⟩ := deck_encoding js t ha
    exact mem_image.mpr ⟨(w,z), mem_product.mpr ⟨hw,hz⟩, e⟩
  have hc := (card_le_card h).trans card_image_le
  rwa [card_image_of_injective _ (Option.some_injective _), card_product, terminal_card] at hc

/-- For any order of leaf, cherry, and six-leaf side branches, the rate is at
most the positive tenth root of 65. The constant depends on the terminal
tree, which can be arbitrary. -/
theorem deck_upper (js : List Tree) (t : Tree) (h : Allowed js) :
    ((deck (attach js t)).card : ℝ) ≤
      ((deck t).card + 1 : ℝ) * ((65 : ℝ) ^ (1/10 : ℝ)) ^ ((js.map leaves).sum + 2) := by
  let p : ℝ := 65 ^ (1/10 : ℝ)
  have hp : 0 < p := by unfold p; positivity
  have hten : p^10 = 65 := by
    dsimp [p]
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 65)]
    norm_num
  calc
    _ ≤ ((words js).card : ℝ) * ((deck t).card + 1 : ℝ) := by exact_mod_cast deck_card_le js t
    _ ≤ p^((js.map leaves).sum+2) * ((deck t).card + 1 : ℝ) := by
      gcongr
      exact word_rate hp hten h
    _ = _ := by
      change _ = ((deck t).card + 1 : ℝ) * p^((js.map leaves).sum+2)
      exact mul_comm ..

/-- The periodic example stays in the three-branch family and supplies one
decodable choice among 65 in each period. -/
theorem periodic_witness (k : ℕ) :
    ∃ js : List Tree, Allowed js ∧
      leaves (attach js (pad 6 L)) = 10*k+7 ∧
      65^k ≤ (deck (attach js (pad 6 L))).card := by
  have decomp (xs ys : List Tree) (t : Tree) : attach (xs ++ ys) t = attach xs (attach ys t) := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [attach, ih]
  have repr (n : ℕ) : ∃ js : List Tree, Allowed js ∧ host n = attach js (pad 6 L) := by
    induction n with
    | zero => exact ⟨[], by simp [Allowed], rfl⟩
    | succ n ih =>
      obtain ⟨js,hok,he⟩ := ih
      refine ⟨block ++ js, ?_, ?_⟩
      · intro j hj
        rcases List.mem_append.mp hj with hb | hs
        · simp only [block, List.mem_cons, List.not_mem_nil, or_false] at hb
          tauto
        · exact hok j hs
      · rw [decomp, ← he]
        rfl
  obtain ⟨js,hjs,eq⟩ := repr k
  refine ⟨js,hjs, ?_, ?_⟩
  · rw [← eq]
    exact host_size k
  · rw [← eq, ← outputs_card]
    exact card_le_card (outputs_sub k)

end LeafGrowth.Spine
