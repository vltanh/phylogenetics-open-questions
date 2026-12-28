module
public import Growth.Deck
import Mathlib.Tactic
@[expose] public section
namespace LeafGrowth
set_option maxRecDepth 10000
open Finset

def L := Tree.leaf
def C := Tree.node L L
def H := Tree.node L C
def G := Tree.node L (.node C H)
def block := [L,C,L,G]

/-- All words obtained by skipping a position or keeping one of its shapes. -/
def words : List Tree → Finset (List ℕ)
  | [] => {[]}
  | j :: js => words js ∪ ((deck j) ×ˢ words js).image (fun q => q.1 :: q.2)

def codewords := words block \ words [L,C,L]
set_option maxRecDepth 10000 in
theorem codeFacts : codewords.card = 65 ∧
    (∀ u ∈ codewords, ∀ a ∈ u, a < 38) ∧
    (∀ u ∈ codewords, ∀ v ∈ codewords, u <+: v → u = v) := by decide +kernel

def readWord : List ℕ → ℕ → ℕ
  | [], z => z
  | a :: as, z => fork a (readWord as z)

def attach : List Tree → Tree → Tree
  | [], t => t
  | j :: js, t => .node j (attach js t)

theorem read_mem {js u} (hu : u ∈ words js) {t z} (hz : z ∈ deck t) :
    readWord u z ∈ deck (attach js t) := by
  induction js generalizing u with
  | nil => have : u = [] := by simpa [words] using hu
           subst u; exact hz
  | cons j js ih =>
    rcases mem_union.mp hu with h|h
    · exact mem_merge.mpr (.inr (.inl (ih h)))
    · obtain ⟨⟨a,v⟩,hq,rfl⟩ := mem_image.mp h
      exact mem_merge.mpr (.inr (.inr ⟨a,(mem_product.mp hq).1,_,ih (mem_product.mp hq).2,rfl⟩))

theorem tail_le (w : List ℕ) (z) : z ≤ readWord w z := by
  induction w with
  | nil => rfl
  | cons a as ih =>
    exact le_trans ih ((le_max_right ..).trans ((Nat.right_le_pair ..).trans (Nat.le_succ _)))

private theorem aligned {a b x y : ℕ} (ha : a < 38) (_hb : b < 38)
    (_hx : 38 ≤ x) (hy : 38 ≤ y) (e : fork a x = fork b y) : a = b ∧ x = y := by
  rcases fork_inj e with h|h
  · exact h
  · omega

theorem comparable_words (u v : List ℕ) {x y : ℕ} (hx : 38 ≤ x) (hy : 38 ≤ y)
    (hu : ∀ a ∈ u, a < 38) (hv : ∀ a ∈ v, a < 38)
    (h : readWord u x = readWord v y) : u <+: v ∨ v <+: u := by
  induction u generalizing v with
  | nil => exact .inl (by simp)
  | cons a us ih =>
    cases v with
    | nil => exact .inr (by simp)
    | cons b vs =>
      obtain ⟨rfl,ht⟩ := aligned (hu a (by simp)) (hv b (by simp))
        (hx.trans (tail_le us x)) (hy.trans (tail_le vs y)) h
      specialize ih vs (fun c hc => hu c (by simp [hc])) (fun c hc => hv c (by simp [hc])) ht
      rcases ih with h|h
      · exact .inl (by simpa using h)
      · exact .inr (by simpa using h)

theorem read_injective (u : List ℕ) : Function.Injective (readWord u) := by
  induction u with
  | nil => exact fun _ _ h => h
  | cons a us ih =>
    intro x y e
    rcases fork_inj e with h|h
    · exact ih h.2
    · exact ih (h.2.trans h.1)

def pad : ℕ → Tree → Tree
  | 0,t => t
  | n+1,t => .node L (pad n t)

theorem pad_size (k t) : leaves (pad k t) = k + leaves t := by
  induction k with
  | zero => simp [pad]
  | succ n ih => simp [pad,leaves,L,ih]; omega

theorem pad_sub (k t) : deck t ⊆ deck (pad k t) := by
  induction k with
  | zero => exact fun _ h => h
  | succ n ih => exact fun _ h => mem_merge.mpr (.inr (.inl (ih h)))

def host : ℕ → Tree
  | 0 => pad 6 L
  | n+1 => attach block (host n)

def outputs : ℕ → Finset ℕ
  | 0 => {677}
  | t+1 => (codewords ×ˢ outputs t).image (fun q => readWord q.1 q.2)

theorem outputs_large (t) : ∀ z ∈ outputs t, 38 ≤ z := by
  induction t with
  | zero => simp [outputs]
  | succ t ih =>
    intro z hz
    obtain ⟨⟨u,v⟩,h,rfl⟩ := mem_image.mp hz
    exact (ih _ (mem_product.mp h).2).trans (tail_le u v)

theorem outputs_sub (t) : outputs t ⊆ deck (host t) := by
  induction t with
  | zero => decide +kernel
  | succ t ih =>
    intro z hz
    obtain ⟨⟨u,v⟩,hq,rfl⟩ := mem_image.mp hz
    exact read_mem (mem_sdiff.mp (mem_product.mp hq).1).1 (ih (mem_product.mp hq).2)

theorem outputs_card (t) : (outputs t).card = 65^t := by
  induction t with
  | zero => simp [outputs]
  | succ t ih =>
    rw [outputs, Finset.card_image_of_injOn, Finset.card_product, codeFacts.1, ih, pow_succ, Nat.mul_comm]
    rintro ⟨u,x⟩ hux ⟨v,y⟩ hvy e
    obtain ⟨hu,hx⟩ := mem_product.mp hux
    obtain ⟨hv,hy⟩ := mem_product.mp hvy
    have hcomp := comparable_words u v (outputs_large t x hx) (outputs_large t y hy)
      (codeFacts.2.1 _ hu) (codeFacts.2.1 _ hv) e
    have eu : u = v := hcomp.elim (codeFacts.2.2 _ hu _ hv) (fun h => (codeFacts.2.2 _ hv _ hu h).symm)
    subst v
    exact Prod.ext rfl (read_injective u e)

theorem host_size (t) : leaves (host t) = 10*t+7 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change 1 + (2 + (1 + (6 + leaves (host t)))) = _
    omega

theorem lower_witness (n : ℕ) (hn : 7 ≤ n) :
    ∃ t, leaves t = n ∧ 65^((n-7)/10) ≤ (deck t).card := by
  let k := (n-7)/10
  refine ⟨pad (n - (10*k+7)) (host k), ?_, ?_⟩
  · rw [pad_size, host_size]; dsimp [k]; omega
  · change 65^k ≤ _
    rw [← outputs_card]
    exact Finset.card_le_card ((outputs_sub k).trans (pad_sub ..))
end LeafGrowth
