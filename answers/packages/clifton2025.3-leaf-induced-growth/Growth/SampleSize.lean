module
public import Growth.Lower
public import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic

/-! # Restricting the number of sampled leaves

Gluing loses at most a factor of two in a fixed-size deck. The code for the
periodic host has a polynomial enumerator by sampled leaf count.
-/
@[expose] public section
namespace LeafGrowth.SampleSize
open Finset Polynomial
set_option maxRecDepth 10000

/-- Leaf count of a shape in the canonical unordered-pair encoding. -/
def size : ℕ → ℕ
  | 0 => 1
  | n+1 => size (Nat.unpair n).1 + size (Nat.unpair n).2
termination_by n => n
decreasing_by
  all_goals first | exact Nat.lt_succ_of_le (Nat.unpair_left_le _) |
    exact Nat.lt_succ_of_le (Nat.unpair_right_le _)

@[simp] theorem size_fork (a b : ℕ) : size (fork a b) = size a + size b := by
  simp only [fork, size, Nat.unpair_pair]
  rcases le_total a b with h|h
  · simp [min_eq_left h, max_eq_right h]
  · simp [min_eq_right h, max_eq_left h, Nat.add_comm]

/-- The shapes in a host that can be obtained by sampling exactly k leaves. -/
def layer (t : Tree) (k : ℕ) := (deck t).filter (fun s => size s = k)

/-- The two orders of the root children are the only possible collision. -/
theorem layer_join (t u : Tree) (k l : ℕ) :
    (layer t k).card * (layer u l).card ≤ 2 * (layer (.node t u) (k+l)).card := by
  let encode (q : ℕ × ℕ) := (fork q.1 q.2, decide (q.1 ≤ q.2))
  have hinj : Function.Injective encode := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    have he := congrArg Prod.fst h
    have ho := congrArg Prod.snd h
    change decide (a ≤ b) = decide (c ≤ d) at ho
    rcases fork_inj he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rfl
    · by_cases hab : a ≤ b
      · have hba : b ≤ a := by simpa [hab] using ho.symm
        simp [Nat.le_antisymm hab hba]
      · have hba : b ≤ a := by omega
        simp [hab,hba] at ho
  have hsub : ((layer t k ×ˢ layer u l).image encode) ⊆
      (layer (.node t u) (k+l) ×ˢ (univ : Finset Bool)) := by
    intro p hp
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hp
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    obtain ⟨hat,hak⟩ := mem_filter.mp ha
    obtain ⟨hbu,hbl⟩ := mem_filter.mp hb
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_merge.mpr (.inr (.inr ⟨a,hat,b,hbu,rfl⟩)),
      by simpa [encode] using congrArg₂ Nat.add hak hbl⟩, mem_univ _⟩
  simpa [card_image_of_injective _ hinj, Nat.mul_comm] using card_le_card hsub

/-- Different sample sizes distinguish the root children and preserve every pair. -/
theorem layer_join_distinct (t u : Tree) {k l : ℕ} (hkl : k ≠ l) :
    (layer t k).card * (layer u l).card ≤ (layer (.node t u) (k+l)).card := by
  let pairs := layer t k ×ˢ layer u l
  let join (q : ℕ × ℕ) := fork q.1 q.2
  have hinj : Set.InjOn join (↑pairs) := by
    rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd e
    rcases fork_inj e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rfl
    · exact (hkl ((mem_filter.mp (mem_product.mp hab).1).2.symm.trans
          (mem_filter.mp (mem_product.mp hcd).2).2)).elim
  have hs : pairs.image join ⊆ layer (.node t u) (k+l) := by
    intro z hz
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hz
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    obtain ⟨hat,hak⟩ := mem_filter.mp ha
    obtain ⟨hbu,hbl⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨mem_merge.mpr (.inr (.inr ⟨a,hat,b,hbu,rfl⟩)),
      by simpa [join] using congrArg₂ Nat.add hak hbl⟩
  simpa [card_image_of_injOn hinj, pairs] using card_le_card hs

def wordSize (w : List ℕ) := (w.map size).sum

theorem read_size (w : List ℕ) (z : ℕ) : size (readWord w z) = wordSize w + size z := by
  induction w with
  | nil => simp [readWord, wordSize]
  | cons a w ih => simp [readWord, wordSize, ih, Nat.add_assoc]

/-- The coefficients count one-block codewords using exactly that many leaves. -/
noncomputable def blockPolynomial : Polynomial ℕ :=
  X^3 + 7*X^4 + 11*X^5 + 12*X^6 + 14*X^7 + 13*X^8 + 6*X^9 + X^10

private def histogram : List ℕ := [0,0,0,1,7,11,12,14,13,6,1]

private theorem block_enumerator :
    ∑ u ∈ codewords, (X : Polynomial ℕ)^wordSize u = blockPolynomial := by
  have hm : ∀ u ∈ codewords, wordSize u ∈ range 11 := by decide +kernel
  have hh : ∀ k ∈ range 11, (codewords.filter (fun u => wordSize u = k)).card =
      histogram[k]! := by decide +kernel
  rw [← sum_fiberwise_of_maps_to hm]
  have hmono (k : ℕ) (hk : k ∈ range 11) :
      ∑ u ∈ codewords.filter (fun u => wordSize u = k), (X : Polynomial ℕ)^wordSize u =
        histogram[k]! • X^k := by
    rw [← hh k hk, ← sum_const]
    exact sum_congr rfl fun u hu => congrArg (fun i => (X : Polynomial ℕ)^i) (mem_filter.mp hu).2
  rw [sum_congr rfl hmono]
  norm_num [sum_range_succ, histogram, blockPolynomial, nsmul_eq_mul]

private theorem code_injective (t : ℕ) :
    Set.InjOn (fun q : List ℕ × ℕ => readWord q.1 q.2) (↑(codewords ×ˢ outputs t)) := by
  apply injOn_of_card_image_eq
  change (outputs (t+1)).card = _
  rw [card_product, codeFacts.1, outputs_card, outputs_card, pow_succ, Nat.mul_comm]

/-- Lean's periodic witness retains a fixed six-leaf restriction of its
seven-leaf terminal. Every coefficient counts distinct coded shapes. -/
theorem outputs_enumerator (t : ℕ) :
    ∑ z ∈ outputs t, (X : Polynomial ℕ)^size z = X^6 * blockPolynomial^t := by
  induction t with
  | zero =>
    have hs : size 677 = 6 := by decide +kernel
    simp [outputs, hs]
  | succ t ih =>
    rw [outputs, sum_image (code_injective t), sum_product, pow_succ]
    simp only [read_size, pow_add, ← mul_sum, ← sum_mul, block_enumerator, ih]
    ring

/-- Each coefficient gives a finite lower bound for the full fixed-size deck. -/
theorem layer_lower (t k : ℕ) :
    (X^6 * blockPolynomial^t).coeff k ≤ (layer (host t) k).card := by
  rw [← outputs_enumerator, finsetSum_coeff]
  simp only [coeff_X_pow]
  rw [← sum_filter]
  simp only [sum_const, nsmul_eq_mul, mul_one]
  exact card_le_card (fun z hz => mem_filter.mpr
    ⟨outputs_sub t (mem_filter.mp hz).1, (mem_filter.mp hz).2.symm⟩)

end LeafGrowth.SampleSize
