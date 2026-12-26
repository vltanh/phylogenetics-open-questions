module
public import LongEdgeParsimony.ComponentBlock

@[expose] public section
namespace LongEdgeParsimonyProof
open LongEdgeParsimony Finset Relation

namespace Decomposition

variable {V : Type*} [DecidableEq V] [Fintype V] {b : ℕ}
  {T : LongEdgeParsimony.BinaryTree V} {D : V → Bits b} {w : Fin b → ℕ}
  {I J K : Finset (Fin b)} {x y z : Bits b}

variable {r : V}

lemma peel (hi : Block D T I) (hr : r ∈ Leaves T)
    (hd : Different D T) (hn : ∀ i a, ∃ v ∈ Leaves T, D v i = a)
    (d : Disjoint I J) (free : ∀ i ∈ I, ∀ j ∈ J, ¬ away D T r j ⊆ away D T r i) :
    SteinerMinimum D T w (I ∪ J) = SteinerMinimum D T w I + SteinerMinimum D T w J := by
  obtain ⟨l,ml⟩ := hi.nonempty
  obtain ⟨g,hg,eg⟩ := hn l (!D r l)
  have gl : g ∈ away D T r l := mem_filter.mpr ⟨hg,eg⟩
  have on_side {v i} (m : i ∈ I) (hv : v ∈ away D T r i) (j) (n : j ∈ J) :
      D v j = D g j :=
    propagate hi hr (disjoint_right.mp d n) (fun a ha => free a ha j n) ml gl m hv
  apply le_antisymm _ (lower hd d)
  apply upper hd d hr hg
  · intro i m j n a
    by_cases eq : a = D r i
    · rw [eq]; exact mirror (root_values hr (free i m j n) _)
    obtain ⟨v,hv,e⟩ := hn i a
    exact ⟨v,hv,e,on_side m (away_iff.mpr ⟨hv,e ▸ eq⟩) j n⟩
  · exact fun j n i m a => root_values hr (free i m j n) a
  intro v hv
  by_cases h : ∀ i ∈ I, D v i = D r i
  · exact Or.inl h
  push Not at h
  obtain ⟨i,m,e⟩ := h
  exact Or.inr (on_side m (away_iff.mpr ⟨hv,e⟩))

lemma sum_blocks (hd : Different D T) (hn : ∀ i a, ∃ v ∈ Leaves T, D v i = a)
    (hr : r ∈ Leaves T) (parts : Finset (Finset (Fin b)))
    (valid : ∀ K ∈ parts, Block D T K) :
    SteinerMinimum D T w (parts.biUnion id) = ∑ K ∈ parts, SteinerMinimum D T w K := by
  induction parts using Finset.strongInductionOn with
  | _ P ih =>
    by_cases ne : P.Nonempty
    · obtain ⟨I,m,small⟩ := P.exists_min_image (size D T r) ne
      let J := (P.erase I).biUnion id
      have hi := valid I m
      have other {j} (n : j ∈ J) : ∃ K ∈ P, j ∈ K ∧ Disjoint I K := by
        obtain ⟨K,a,b⟩ := mem_biUnion.mp n
        obtain ⟨e,c⟩ := mem_erase.mp a
        exact ⟨K,c,b,hi.sep (valid K c) (Ne.symm e)⟩
      have d : Disjoint I J := by
        rw [disjoint_left]
        intro j a n
        obtain ⟨K,_,k,h⟩ := other n
        exact disjoint_left.mp h a k
      have free (i) (a : i ∈ I) (j) (n : j ∈ J) : ¬ away D T r j ⊆ away D T r i := by
        obtain ⟨K,hk,k,h⟩ := other n
        exact no_subset hi (valid K hk) h hd hr (small K hk) a k
      have join : P.biUnion id = I ∪ J := by
        have e := biUnion_insert (s := P.erase I) (a := I) (t := id)
        rw [insert_erase m] at e
        exact e
      have rest := ih (P.erase I) (erase_ssubset m) (fun K h => valid K (mem_erase.mp h).2)
      rw [join,peel hi hr hd hn d free,← add_sum_erase _ _ m]
      exact congrArg (_ + ·) rest
    rw [Finset.not_nonempty_iff_eq_empty.mp ne,biUnion_empty,sum_empty]
    have witness : SteinerWitness D T ∅ ∅ := by
      refine ⟨by simp,?_⟩
      intro a _ c _
      have eq : Project ∅ (D a) = Project ∅ (D c) := by funext i; simp [Project]
      rw [eq]
    exact Nat.eq_zero_of_le_zero (by simpa [cost] using (min_le (w := w) witness))

end Decomposition
open Decomposition

/-- Minimum eligible network cost is additive across the incompatibility components. -/
theorem component_sum {V : Type*} [DecidableEq V] [Fintype V] {b : ℕ}
    (T : LongEdgeParsimony.BinaryTree V) (D : V → Bits b) (w : Fin b → ℕ)
    (parts : Finset (Finset (Fin b))) (hParts : ComponentPartition D T parts)
    (hNonconstant : ∀ i a, ∃ v ∈ Leaves T, D v i = a)
    (hDistinct : ∀ i j, i ≠ j →
      (∃ v ∈ Leaves T, D v i ≠ D v j) ∧ (∃ v ∈ Leaves T, D v i = D v j))
    (_hPositive : ∀ i, 0 < w i) :
    SteinerMinimum D T w Finset.univ = ∑ K ∈ parts, SteinerMinimum D T w K := by
  classical
  have eq : parts.biUnion id = univ := by
    ext i
    simp only [mem_biUnion,mem_univ,iff_true]
    let C := univ.filter fun j => ReflTransGen (Incompatible D T) i j
    have h : C ∈ parts := (hParts C).mpr ⟨i,by simp [C]⟩
    exact ⟨C,h,mem_filter.mpr ⟨mem_univ _,.refl⟩⟩
  have ne : (Leaves T).Nonempty := by
    have h := T.atLeastThreeLeaves
    obtain ⟨r,hr⟩ := Set.nonempty_of_ncard_ne_zero (by omega :
      {v | (T.graph.neighborSet v).ncard = 1}.ncard ≠ 0)
    exact ⟨r,mem_filter.mpr ⟨mem_univ _,hr⟩⟩
  obtain ⟨r,hr⟩ := ne
  rw [← eq]
  exact sum_blocks hDistinct hNonconstant hr parts (fun K m => (hParts K).mp m)

end LongEdgeParsimonyProof
