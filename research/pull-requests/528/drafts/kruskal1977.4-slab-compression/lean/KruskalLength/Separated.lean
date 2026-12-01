module
public import KruskalLength.Arrays

public section
namespace KruskalLength
open Module Submodule
variable {K V J O : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype J]

private theorem available_initial {P : Type*} {free R : Submodule K (P → K)} {n}
    (h : Steps K free n R) : free ≤ R := by
  induction h with
  | start => exact le_rfl
  | gate _ _ _ ih => exact ih.trans le_sup_left

private theorem eval_cons (t : Term V J O K) (ts : List (Term V J O K)) (o : O) :
    arrayValue (K := K) (represented (t::ts)) o =
      t.weight o • ((fun p : ArrayInput K V J => p.1 t.left) *
        (fun p => ∑ j, t.right j * p.2 j)) + arrayValue (represented ts) o := by
  funext p
  simp [arrayValue, represented, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc,
    mul_left_comm]

private theorem compute_terms (ts : List (Term V J O K)) :
    arrayRealizable (K := K) (represented ts) ts.length := by
  induction ts with
  | nil =>
    refine ⟨_, .start, fun o => ?_⟩
    have : arrayValue (K := K) (represented ([] : List (Term V J O K))) o = 0 := by
      ext p; simp [arrayValue, represented]
    rw [this]; exact zero_mem _
  | cons t ts ih =>
    obtain ⟨R,hR,ho⟩ := ih
    have hf : (fun p : ArrayInput K V J => p.1 t.left) ∈ R :=
      available_initial hR (subset_span (Or.inl (Or.inl ⟨_,rfl⟩)))
    have hg : (fun p : ArrayInput K V J => ∑ j, t.right j * p.2 j) ∈ R := by
      have eqf : (fun p : ArrayInput K V J => ∑ j, t.right j * p.2 j) =
          ∑ j, t.right j • (fun p : ArrayInput K V J => p.2 j) := by ext; simp
      rw [eqf]
      exact R.sum_mem fun j _ => R.smul_mem _ (available_initial hR
        (subset_span (Or.inl (Or.inr ⟨j,rfl⟩))))
    refine ⟨_, .gate hR hf hg, fun o => ?_⟩
    rw [eval_cons]
    apply Submodule.add_mem
    · apply Submodule.smul_mem
      apply Submodule.mem_sup_right
      exact subset_span (Set.mem_singleton _)
    · exact Submodule.mem_sup_left (ho o)

private def transport {W : Type*} [AddCommGroup W] [Module K W] (T : V →ₗ[K] W)
    (t : Term V J O K) : Term W J O K := ⟨T t.left, t.right, t.weight⟩

omit [Fintype J] in
private theorem represented_map {W : Type*} [AddCommGroup W] [Module K W]
    (T : V →ₗ[K] W) (ts : List (Term V J O K)) (j : J) (o : O) :
    T (represented ts j o) = represented (ts.map (transport T)) j o := by
  induction ts with
  | nil => simp [represented]
  | cons t ts ih =>
    simpa [represented, transport] using
      congrArg (fun v => (t.weight o * t.right j) • T t.left + v) ih

/-- Any exhibited list of R separated products gives a compression using at most
(R - d) products, where d is the number of discarded first-mode dimensions. -/
theorem separated_compression [Module.Finite K V] (ts : List (Term V J O K))
    (W : Type*) [AddCommGroup W] [Module K W] [Module.Finite K W]
    (hM : finrank K W ≤ finrank K V) :
    ts.length - (finrank K V - finrank K W) ∈
      compressedArrayBudgets (K := K) (represented ts) W := by
  classical
  let d := finrank K V - finrank K W
  let front := ts.take d
  let tail := ts.drop d
  let A := (front.map Term.left).toFinset
  let S := Submodule.span K (A : Set V)
  have hr : finrank K S ≤ d := calc
    finrank K S ≤ A.card := by simpa [S] using finrank_span_le_card (R := K) (A : Set V)
    _ ≤ (front.map Term.left).length := List.toFinset_card_le ..
    _ ≤ d := by simp [front]
  have hz : 0 ∈ compressedLengths S W := by
    rw [compression_spectrum S W hM]
    exact ⟨by omega, Nat.zero_le _⟩
  obtain ⟨T,hT,h0⟩ := hz
  have he := h0.unique (length_eq_dimension (S.map T))
  have hb := Submodule.finrank_eq_zero.mp he.symm
  have kill (t : Term V J O K) (ht : t ∈ front) : T t.left = 0 := by
    have hmem : t.left ∈ S := subset_span (by simpa [A] using List.mem_map_of_mem (f := Term.left) ht)
    exact (show S.map T ≤ ⊥ by rw [hb]) ⟨_,hmem,rfl⟩
  have hfront (j : J) (o : O) : T (represented front j o) = 0 := by
    simp only [represented, map_list_sum, List.map_map]
    apply List.sum_eq_zero
    intro b h
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
    simp [Function.comp_apply, kill t ht]
  have reduce : (fun j o => T (represented ts j o)) = represented (tail.map (transport T)) := by
    funext j o
    have heq : front ++ tail = ts := List.take_append_drop ..
    calc
      T (represented ts j o) = T (represented front j o) + T (represented tail j o) := by
        conv_lhs => rw [← heq]
        simp [represented]
      _ = _ := by rw [hfront, zero_add, represented_map]
  refine ⟨T,hT,?_⟩
  rw [reduce]
  simpa [tail,d] using compute_terms (tail.map (transport T))

theorem optimal_separated_iff [Module.Finite K V] (ts : List (Term V J O K))
    (W : Type*) [AddCommGroup W] [Module K W] [Module.Finite K W]
    (hM : finrank K W ≤ finrank K V) {L : ℕ}
    (hL : IsLeast {n | arrayRealizable (K := K) (represented ts) n} L)
    (optimal : ts.length ≤ L) :
    (∃ m ∈ compressedArrayBudgets (K := K) (represented ts) W,
      m + (finrank K V - finrank K W) ≤ L) ↔ finrank K V - finrank K W ≤ L := by
  have h := hL.2 (compute_terms ts)
  constructor
  · rintro ⟨_,_,hle⟩; omega
  · exact fun hle => ⟨_, separated_compression ts W hM, by omega⟩

end KruskalLength
