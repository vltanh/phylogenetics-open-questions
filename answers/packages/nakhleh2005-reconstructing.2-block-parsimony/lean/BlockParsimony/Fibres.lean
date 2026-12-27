module

public import BlockParsimony.Defs

set_option autoImplicit false

@[expose] public section

namespace BlockParsimony

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

variable {A B I : Type}

theorem mn_le (f : A → ℕ) (a : A) : mn f ≤ f a :=
  Nat.sInf_le (s := Set.range f) ⟨_,rfl⟩

theorem attain [Nonempty A] (f : A → ℕ) : ∃ a, f a = mn f :=
  Nat.sInf_mem (Set.range_nonempty f)

theorem le_mn [Nonempty A] {f : A → ℕ} {m : ℕ} (h : ∀ x, m ≤ f x) : m ≤ mn f := by
  obtain ⟨x,hx⟩ := attain f
  exact hx ▸ h x

theorem mn_iff [Nonempty A] (f : A → ℕ) (k : ℕ) :
    mn f ≤ k ↔ ∃ x, f x ≤ k := by
  constructor
  · obtain ⟨a,ha⟩ := attain f
    exact fun h => ⟨a,ha.le.trans h⟩
  · rintro ⟨a,ha⟩
    exact (mn_le _ _).trans ha

theorem bit_le (p : Prop) : bit p ≤ 1 := by unfold bit; split <;> omega

theorem fibre [Nonempty A] (w : I → ℕ) (i : I) (f : (I → A) → ℕ) (x : I → A) :
    relax w i f x =
      mn fun a => f (Function.update x i a) + w i * bit (a ≠ x i) := by
  unfold relax
  apply Nat.le_antisymm
  · refine le_mn fun a => ?_
    by_cases h : a = x i
    · simp [h,bit]
    · have hf := mn_le (fun a => f (Function.update x i a)) a
      simp only [bit,ite_eq_left h,Nat.mul_one]
      omega
  · refine le_min ?_ ?_
    · simpa [bit] using mn_le
        (fun a => f (Function.update x i a) + w i * bit (a ≠ x i)) (x i)
    · obtain ⟨a,ha⟩ := attain fun a => f (Function.update x i a)
      refine (mn_le _ a).trans ?_
      have h := Nat.mul_le_mul_left (w i) (bit_le (a ≠ x i))
      simp only [mul_one] at h
      omega

def restricted (l : List I) (w : I → ℕ) (x y : I → A) :=
  ∑ i ∈ l.toFinset, w i * bit (y i ≠ x i)

def frozen (l : List I) (x y : I → A) := ∀ i ∉ l, y i = x i

theorem restricted_cons {l : List I} {i : I} (h : i ∉ l) (w : I → ℕ)
    (x y : I → A) (a : A) :
    restricted (i::l) w x y =
      w i * bit (y i ≠ x i) + restricted l w (Function.update x i a) y := by
  unfold restricted
  rw [List.toFinset_cons, sum_insert (by simpa)]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  have hji : j ≠ i := by rintro rfl; exact h (List.mem_toFinset.mp hj)
  rw [Function.update_of_ne hji]

variable [Nonempty A]

theorem scan_le (w : I → ℕ) (f : (I → A) → ℕ) (l : List I) (hl : l.Nodup)
    (x y : I → A) (h : frozen l x y) :
    scan w f l x ≤ f y + restricted l w x y := by
  induction l generalizing x with
  | nil =>
    have e : y = x := funext fun i => h i (by simp)
    simp [scan,restricted,e]
  | cons i l ih =>
    obtain ⟨hi,ht⟩ := List.nodup_cons.mp hl
    rw [scan, fibre, restricted_cons hi w x y (y i)]
    refine (mn_le _ (y i)).trans ?_
    have hy : frozen l (Function.update x i (y i)) y := by
      intro j hj
      by_cases hj' : j = i
      · simp [hj']
      · rw [Function.update_of_ne hj']
        exact h j (by simp [hj',hj])
    have hh := ih ht _ hy
    dsimp
    omega

theorem scan_attain (w : I → ℕ) (f : (I → A) → ℕ) (l : List I) (hl : l.Nodup)
    (x : I → A) :
    ∃ y, frozen l x y ∧ f y + restricted l w x y = scan w f l x := by
  induction l generalizing x with
  | nil => exact ⟨x,fun _ _ => rfl,by simp [restricted,scan]⟩
  | cons i l ih =>
    obtain ⟨hi,ht⟩ := List.nodup_cons.mp hl
    rw [scan,fibre]
    obtain ⟨a,ha⟩ := attain fun a =>
      scan w f l (Function.update x i a) + w i * bit (a ≠ x i)
    obtain ⟨y,hy,hc⟩ := ih ht (Function.update x i a)
    have hyi : y i = a := by simpa using hy _ hi
    refine ⟨y,?_,?_⟩
    · intro j hj
      simp at hj
      rw [hy _ hj.2, Function.update_of_ne hj.1]
    · rw [restricted_cons hi w x y a,hyi]
      omega

theorem scan_correct [Fintype I] (w : I → ℕ) (l : List I)
    (hl : l.Nodup) (ht : ∀ i, i ∈ l) :
    Transforms (A := I → A) (fun f => scan w f l) (distance w) := by
  have e : l.toFinset = univ := by ext i; simp [ht]
  intro f b
  apply Nat.le_antisymm
  · refine le_mn fun a => ?_
    simpa [restricted,e,distance] using scan_le w f l hl b a (fun i h => (h (ht i)).elim)
  · obtain ⟨y,_,hy⟩ := scan_attain w f l hl b
    exact (mn_le _ y).trans (by simpa [restricted,e,distance] using hy.le)

end
end BlockParsimony
