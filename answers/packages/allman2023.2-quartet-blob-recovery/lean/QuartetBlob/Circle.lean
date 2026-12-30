module

public import QuartetBlob.Model

set_option autoImplicit false

@[expose] public section

namespace QuartetBlobProof

open QuartetBlob

variable {n : ℕ}

open Finset

lemma pred_cases (g : Gap n) : (g.val = 0 ∧ (predecessor g).val + 1 = n) ∨
    (predecessor g).val + 1 = g.val := by
  by_cases h : g.val = 0
  · left
    refine ⟨h,?_⟩
    simp only [predecessor,h,Nat.zero_add,Nat.mod_eq_of_lt (show n-1 < n by omega)]
    omega
  right
  simp only [predecessor,show g.val + n - 1 = g.val - 1 + n by omega,
    Nat.add_mod_right,Nat.mod_eq_of_lt (show g.val - 1 < n by omega)]
  omega

lemma succ_cases (g : Gap n) : (g.val + 1 = n ∧ (nextGap g).val = 0) ∨
    (nextGap g).val = g.val + 1 := by
  by_cases h : g.val + 1 = n
  · left
    simp [nextGap,h]
  right
  exact Nat.mod_eq_of_lt (by omega)

lemma four_distinct (a b x y : Gap n) (hd : ({a,b,x,y} : Finset (Gap n)).card = 4) :
    a ≠ b ∧ a ≠ x ∧ a ≠ y ∧ b ≠ x ∧ b ≠ y ∧ x ≠ y := by
  have h : a ∉ ({b,x,y} : Finset (Gap n)) := by
    intro p
    rw [insert_eq_of_mem p] at hd
    have := card_insert_le b ({x,y} : Finset (Gap n))
    have := card_insert_le x ({y} : Finset (Gap n))
    simp only [card_singleton] at *
    omega
  rw [card_insert_of_notMem h] at hd
  have j : b ∉ ({x,y} : Finset (Gap n)) := by
    intro p
    rw [insert_eq_of_mem p] at hd
    have := card_insert_le x ({y} : Finset (Gap n))
    simp only [card_singleton] at *
    omega
  rw [card_insert_of_notMem j] at hd
  simp only [mem_insert,mem_singleton,not_or] at h j
  exact ⟨h.1,h.2.1,h.2.2,j.1,j.2,by rintro rfl; simp at hd⟩

theorem anchor_same_arc_comparison (a b x y : Gap n)
    (hd : ({a,b,x,y} : Finset (Gap n)).card = 4)
    (hs : openArc a b x ↔ openArc a b y) :
    crossing a y b x ↔
      ((openArc a b x ∧ beforeFrom a x y) ∨
       (¬ openArc a b x ∧ beforeFrom a y x)) := by
  obtain ⟨_,_,_,_,_,_⟩ := four_distinct a b x y hd
  unfold crossing beforeFrom
  unfold openArc halfOpenArc at *
  unfold Gap at *
  split_ifs at * <;> omega

lemma boundary_characterization (e f : Key n) (he : nontrivial e) (hf : nontrivial f) :
    separates f (predecessor e.1) e.2 e.1 (predecessor e.2) ↔ f = e := by
  have p := pred_cases e.1
  have q := pred_cases e.2
  unfold nontrivial at *
  simp only [separates,halfOpenArc,ite_eq_left hf.1.le,Prod.ext_iff]
  unfold Gap at *
  omega

theorem circular_split_boundary (s : Finset (Key n))
    (hs : ∀ e ∈ s, nontrivial e) (e : Key n) (hne : nontrivial e) :
    boundaryOracle (displayed s) e ↔ e ∈ s := by
  constructor
  · rintro ⟨f,hf,w⟩
    rwa [←(boundary_characterization e f hne (hs _ hf)).mp w]
  exact fun he => ⟨e,he,(boundary_characterization _ _ hne hne).mpr rfl⟩

theorem read_split_fingerprint (s : Finset (Key n))
    (hs : ∀ e ∈ s, nontrivial e) :
    fingerprintRead (displayed s) = s := by
  classical
  ext e
  simp only [fingerprintRead,mem_filter,mem_univ,true_and]
  exact ⟨fun h => (circular_split_boundary s hs e h.1).mp h.2,
    fun he => ⟨hs _ he,(circular_split_boundary s hs e (hs _ he)).mpr he⟩⟩

theorem exact_quartet_fingerprint_equivalence (s t : Finset (Key n))
    (hs : ∀ e ∈ s, nontrivial e) (ht : ∀ e ∈ t, nontrivial e) :
    (∀ a b c d, displayed s a b c d ↔ displayed t a b c d) ↔ s = t := by
  refine ⟨fun h => ?_,by rintro rfl; exact fun _ _ _ _ => Iff.rfl⟩
  have H : displayed s = displayed t := by
    funext a b c d
    exact propext (h a b c d)
  exact (read_split_fingerprint s hs).symm.trans
    ((congrArg fingerprintRead H).trans (read_split_fingerprint t ht))

end QuartetBlobProof
