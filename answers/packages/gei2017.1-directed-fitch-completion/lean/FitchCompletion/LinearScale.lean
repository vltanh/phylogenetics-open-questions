module

public import FitchCompletion.Claims

@[expose] public section

namespace FitchCompletion

theorem inactive_count {V : Type} (L : List V) (S : V → Bool) :
    sumOn L (fun x => if S x then 0 else 1) = L.countP (fun x => !S x) := by
  induction L with
  | nil => simp [sumOn]
  | cons x L ih => cases b : S x <;> simp [sumOn,b,ih,Nat.add_comm]

theorem count_indicators {V : Type} (L : List V) (f : V → Bool) :
    L.countP f = sumOn L (fun x => if f x then 1 else 0) := by
  induction L with
  | nil => simp [sumOn]
  | cons x L ih => cases b : f x <;> simp [sumOn,b,ih,Nat.add_comm]

theorem sumOn_scale {V : Type} (L : List V) (f : V → Nat) (k : Nat) :
    sumOn L (fun x => k*f x) = k*sumOn L f := by
  induction L with
  | nil => simp [sumOn]
  | cons x L ih => simp [sumOn,ih,Nat.mul_add]

theorem linear_bound {n M : Nat} (G : Digraph (Fin n)) (hT : Tournament G)
    (S : Fin n → Bool) (r : Fin n → Nat)
    (hr : ∀ x y, S x = true → S y = true → G x y → r x < r y) :
    blockCost (vertices n M) (vertices n M) (amplify G) (constructed S r) ≤
      (M + 2*n)*(n-selectedCount S) := by
  classical
  unfold vertices
  rw [block_rows, block_cols, block_cols, constructed_old_new_zero,
    constructed_new_new_zero, constructed_cross, Nat.add_mul]
  have h : sumOn (List.finRange n) (fun x => if S x then 0 else 1) =
      n - selectedCount S := by
    rw [inactive_count,selectedCount]
    have k := count_complement (List.finRange n) S
    rw [List.length_finRange] at k
    omega
  let W : Fin n → Nat := fun x => if S x then 0 else 1
  have aux :
      blockCost ((List.finRange n).map (Sum.inl : Fin n → Fin n ⊕ Fin M))
        ((List.finRange n).map Sum.inl) (amplify G) (constructed S r) ≤
        sumOn (List.finRange n) (fun x => n * W x + (n-selectedCount S)) := by
    unfold blockCost
    rw [sumOn_map]
    refine sumOn_mono _ _ _ (fun x _ => ?_)
    rw [List.countP_map,count_indicators]
    have eq : n*W x + (n-selectedCount S) =
        sumOn (List.finRange n) (fun y => W x + W y) := by
      rw [sumOn_add,sumOn_const,List.length_finRange,h]
    rw [eq]
    apply sumOn_mono
    intro y _
    simp only [Function.comp_apply,decide_eq_true_eq,constructed_old_old,amplify,W]
    split
    · rename_i bad
      rcases bad with ⟨⟨ne,h⟩,no⟩
      by_cases a : S x = true
      · by_cases b : S y = true
        · have le := hr y x b a ((hT.2 y x (Ne.symm ne)).mpr no)
          simp [a,b] at h
          omega
        · simp [a,b]
      · simp [a]
    · exact Nat.zero_le _
  rw [sumOn_add,sumOn_const,List.length_finRange,sumOn_scale] at aux
  have same : sumOn (List.finRange n) W = n-selectedCount S := h
  rw [same] at aux
  rw [Nat.mul_assoc]
  omega

/-- `lem:forward` The internal overhead is at most twice the product of source size and omitted size. -/
theorem efficient_forward {n M : Nat} (G : Digraph (Fin n)) (hT : Tournament G)
    (S : Fin n → Bool) (r : Fin n → Nat)
    (hr : ∀ x y, S x = true → S y = true → G x y → r x < r y) :
    ∃ H : Digraph (Fin n ⊕ Fin M), Fitch H ∧
      (∀ x y, amplify G x y → H x y) ∧
      blockCost (vertices n M) (vertices n M) (amplify G) H ≤
        (M + 2*n)*(n-selectedCount S) := by
  exact ⟨constructed S r,constructed_fitch S r,
    constructed_preserves G hT S r hr,linear_bound G hT S r hr⟩

/-- `cor:scale` Relative error transfer with a linear scale. -/
theorem linear_transfer {n M : Nat} (G : Digraph (Fin n))
    (H : Digraph (Fin n ⊕ Fin M)) (hF : Fitch H)
    (hsuper : ∀ x y, amplify G x y → H x y) (hM : 0 < M)
    (p a q t : Nat) (hscale : t*(2*n) ≤ M)
    (hcost : q * blockCost (vertices n M) (vertices n M) (amplify G) H ≤
      a*((M+2*n)*p)) :
    ∃ S : Fin n → Bool, RankedOn G S ∧
      t*q*(n-selectedCount S) ≤ a*(t+1)*p := by
  obtain ⟨S,hr,b⟩ := completion_extract G H hF hsuper hM
  refine ⟨S,hr,?_⟩
  apply Nat.le_of_mul_le_mul_left _ hM
  have bound : t * (M+2*n) ≤ M*(t+1) := by
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_one,Nat.mul_comm t M]
    omega
  calc
    _ = t*(q*(M*(n-selectedCount S))) := by ac_rfl
    _ ≤ t*(a*((M+2*n)*p)) := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ b).trans hcost)
    _ = a*(t*(M+2*n)*p) := by ac_rfl
    _ ≤ a*(M*(t+1)*p) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ bound)
    _ = _ := by ac_rfl

end FitchCompletion
