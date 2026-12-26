module
public import SparseSplits.Ring
import Mathlib.Tactic
@[expose] public noncomputable section
namespace SparseSplits
open Finset Filter
open scoped Classical

private lemma anchorCount (n : ℕ) (hn : 6 ≤ n) : (anchors n).card = 4 := by
  have a : ({0,1} : Finset ℕ) ∉ ({{1,2},{0,n-1},{n-1,n-2}} : Finset (Finset ℕ)) := by
    intro h
    have h1 : (1:ℕ) ∈ ({0,1} : Finset ℕ) := by simp
    have h0 : (0:ℕ) ∈ ({0,1} : Finset ℕ) := by simp
    simp only [mem_insert, mem_singleton] at h
    rcases h with e|e|e
    · rw [e] at h0
      simp at h0
    · rw [e] at h1
      simp only [mem_insert, mem_singleton] at h1
      omega
    · rw [e] at h1
      simp only [mem_insert, mem_singleton] at h1
      omega
  have b : ({1,2} : Finset ℕ) ∉ ({{0,n-1},{n-1,n-2}} : Finset (Finset ℕ)) := by
    intro h
    have h1 : (1:ℕ) ∈ ({1,2} : Finset ℕ) := by simp
    simp only [mem_insert, mem_singleton] at h
    rcases h with e|e <;> rw [e] at h1 <;> simp only [mem_insert, mem_singleton] at h1 <;> omega
  have c : ({0,n-1} : Finset ℕ) ∉ ({{n-1,n-2}} : Finset (Finset ℕ)) := by
    intro h
    have h0 : (0:ℕ) ∈ ({0,n-1} : Finset ℕ) := by simp
    rw [mem_singleton.mp h] at h0
    simp only [mem_insert, mem_singleton] at h0
    omega
  rw [anchors, card_insert_of_notMem a, card_insert_of_notMem b, card_insert_of_notMem c,
    card_singleton]

private lemma certCount (n : ℕ) (hn : 6 ≤ n) : (certificate n).card = n-2 := by
  have dis : Disjoint (anchors n) ((Icc 3 (n-4)).image (fun i => Icc 1 i)) := by
    apply disjoint_left.mpr
    intro S hs him
    obtain ⟨i,hi,rfl⟩ := mem_image.mp him
    have h3 : 3 ∈ Icc 1 i := mem_Icc.mpr ⟨by decide,(mem_Icc.mp hi).1⟩
    simp only [anchors, mem_insert, mem_singleton] at hs
    rcases hs with e|e|e|e <;> rw [e] at h3 <;> simp only [mem_insert,mem_singleton] at h3 <;> omega
  have inj : Set.InjOn (fun i : ℕ => Icc 1 i) (Icc 3 (n-4) : Finset ℕ) := by
    intro i hi j hj eq
    have li := (mem_Icc.mp hi).1
    have lj := (mem_Icc.mp hj).1
    have hi' : i ∈ Icc 1 i := mem_Icc.mpr ⟨by omega,le_rfl⟩
    have hj' : j ∈ Icc 1 j := mem_Icc.mpr ⟨by omega,le_rfl⟩
    change Icc 1 i = Icc 1 j at eq
    rw [eq] at hi'
    rw [← eq] at hj'
    exact le_antisymm (mem_Icc.mp hi').2 (mem_Icc.mp hj').2
  rw [certificate, card_union_of_disjoint dis, anchorCount n hn, card_image_of_injOn inj,
    Nat.card_Icc]
  omega

private lemma certStep (n : ℕ) (hn : 6 ≤ n) : ∀ S ∈ certificate n, stepCut n id S := by
  intro S hs
  rcases mem_union.mp hs with ha|hp
  · simp only [anchors, mem_insert, mem_singleton] at ha
    rcases ha with rfl|rfl|rfl|rfl
    · refine ⟨1, by omega, by omega, .inl ?_⟩
      intro x hx hp
      simp only [id_eq, mem_insert, mem_singleton] at *
      omega
    · refine ⟨2, by omega, by omega, .inl ?_⟩
      intro x hx hp
      simp only [id_eq, mem_insert, mem_singleton] at *
      omega
    · refine ⟨n-2, by omega, by omega, .inr ?_⟩
      intro x hx hp
      simp only [id_eq, mem_insert, mem_singleton] at *
      omega
    · refine ⟨n-3, by omega, by omega, .inr ?_⟩
      intro x hx hp
      simp only [id_eq, mem_insert, mem_singleton] at *
      omega
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    rw [mem_Icc] at hi
    refine ⟨i, by omega, by omega, .inl ?_⟩
    intro x _ hx
    exact mem_Icc.trans (and_iff_right hx)

private lemma certSep (n : ℕ) (hn : 6 ≤ n) : separates n (certificate n) := by
  intro x y hx hy ne
  by_contra! h
  have ha : ∀ S ∈ anchors n, x ∈ S ↔ y ∈ S :=
    fun S hs => h S (mem_union_left _ hs)
  have a := ha {0,1} (by simp [anchors])
  have b := ha {1,2} (by simp [anchors])
  have c := ha {0,n-1} (by simp [anchors])
  have d := ha {n-1,n-2} (by simp [anchors])
  simp only [mem_insert, mem_singleton] at a b c d
  have same (i : ℕ) (lo : 3 ≤ i) (hi : i ≤ n-4) :
      (1 ≤ x ∧ x ≤ i) ↔ (1 ≤ y ∧ y ≤ i) := by
    rw [← mem_Icc, ← mem_Icc]
    exact h _ (mem_union_right _ (mem_image.mpr ⟨i,mem_Icc.mpr ⟨lo, hi⟩, rfl⟩))
  have ex := same x
  have ey := same y
  omega

private lemma certLink (n : ℕ) (hn : 6 ≤ n) : linked n (certificate n) := by
  intro f hf
  have ha : ∀ S ∈ anchors n, S ∈ certificate n := fun _ h => mem_union_left _ h
  have a := ha {0,1} (by simp [anchors])
  have b := ha {1,2} (by simp [anchors])
  have c := ha {0,n-1} (by simp [anchors])
  have d := ha {n-1,n-2} (by simp [anchors])
  have ab : f {1,2} = f {0,1} := by
    apply hf _ b _ a
    refine ⟨⟨1,by omega,?_⟩,⟨2,by omega,?_⟩,⟨0,by omega,?_⟩,⟨3,by omega,?_⟩⟩ <;> simp
  have ac : f {0,n-1} = f {0,1} := by
    apply hf _ c _ a
    refine ⟨⟨0,by omega,?_⟩,⟨n-1,by omega,?_⟩,⟨1,by omega,?_⟩,⟨2,by omega,?_⟩⟩ <;>
      simp <;> omega
  have cd : f {n-1,n-2} = f {0,n-1} := by
    apply hf _ d _ c
    refine ⟨⟨n-1,by omega,?_⟩,⟨n-2,by omega,?_⟩,⟨0,by omega,?_⟩,⟨1,by omega,?_⟩⟩ <;>
      simp <;> omega
  have const : ∀ S ∈ certificate n, f S = f {0,1} := by
    intro S hs
    rcases mem_union.mp hs with he|hp
    · simp only [anchors,mem_insert,mem_singleton] at he
      rcases he with rfl|rfl|rfl|rfl
      · rfl
      · exact ab
      · exact ac
      · exact cd.trans ac
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
      rw [mem_Icc] at hi
      apply hf _ hs _ a
      refine ⟨⟨1,by omega,?_⟩,⟨2,by omega,?_⟩,⟨0,by omega,?_⟩,⟨n-1,by omega,?_⟩⟩ <;>
        simp <;> omega
  exact fun S hs T ht => (const S hs).trans (const T ht).symm

theorem certificateFacts (n : ℕ) (hn : 6 ≤ n) :
    (certificate n).card = n-2 ∧ (∀ S ∈ certificate n, stepCut n id S) ∧
    separates n (certificate n) ∧ linked n (certificate n) := by
  exact ⟨certCount n hn, certStep n hn, certSep n hn, certLink n hn⟩

end SparseSplits
