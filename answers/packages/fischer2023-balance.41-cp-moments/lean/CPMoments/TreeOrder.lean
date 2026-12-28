module
public import CPMoments.Defs
@[expose] public noncomputable section

namespace CPMoments
open scoped BigOperators

theorem h_succ (x : ℕ) : h (x+1) = h x + x := by
  simp only [h, Nat.choose_succ_succ, Nat.choose_one_right]
  change 1 + (x+x.choose 2) = 1+x.choose 2+x
  omega

theorem h_monotone : Monotone h :=
  monotone_nat_of_le_succ fun n => by rw [h_succ]; omega

theorem h_strict {x y : ℕ} (hx : 1 ≤ x) (hxy : x < y) : h x < h y := by
  have hb := h_monotone (show x+1 ≤ y by omega)
  rw [h_succ] at hb
  omega

theorem size_positive (t : Tree) : 1 ≤ t.size := by
  induction t with
  | leaf => decide
  | fork l r hl hr => simp only [Tree.size]; omega

theorem rank_positive (t : Tree) : 1 ≤ t.rank := by
  cases t with
  | leaf => decide
  | fork l r => simp only [Tree.rank, combine, h]; omega

theorem combine_parent_cut {a c x b : ℕ}
    (ha : 1 ≤ a) (hc : 1 ≤ c) (hb : b ≤ x) :
    combine a c ≤ h x+b ↔ max a c < x ∨ (max a c = x ∧ min a c ≤ b) := by
  let m := max a c
  let s := min a c
  have hsm : s ≤ m := by dsimp [s,m]; omega
  have hs : 1 ≤ s := by dsimp [s]; omega
  change h m+s ≤ h x+b ↔ m < x ∨ (m = x ∧ s ≤ b)
  rcases lt_trichotomy m x with hl | he | hg
  · have hbound := h_monotone (show m+1 ≤ x by omega)
    rw [h_succ] at hbound
    simp only [hl,true_or,iff_true]
    omega
  · rw [he]
    simp
  · have hbound := h_monotone (show x+1 ≤ m by omega)
    rw [h_succ] at hbound
    omega

theorem size_of_mem {n : ℕ} {t : Tree} (ht : t ∈ allTrees n) : t.size = n := by
  induction n using Nat.strong_induction_on generalizing t with
  | ind n ih =>
    match n with
    | 0 => simp [allTrees] at ht
    | 1 =>
      have he : t = .leaf := by simpa [allTrees] using ht
      simp [he,Tree.size]
    | n+2 =>
      rw [allTrees] at ht
      obtain ⟨i,_,him⟩ := Finset.mem_biUnion.mp ht
      obtain ⟨⟨l,r⟩,hprod,rfl⟩ := Finset.mem_image.mp him
      obtain ⟨hl,hr⟩ := Finset.mem_product.mp hprod
      have hv := i.isLt
      have hleft := ih (i.val+1) (by omega) hl
      have hright := ih (n+1-i.val) (by omega) hr
      simp only [Tree.size,hleft,hright]
      omega

theorem mem_at_size (t : Tree) : t ∈ allTrees t.size := by
  induction t with
  | leaf => simp [Tree.size,allTrees]
  | fork l r hl hr =>
    have hL := size_positive l
    have hR := size_positive r
    let n := l.size+r.size-2
    have htotal : (Tree.fork l r).size = n+2 := by
      simp only [Tree.size,n]; omega
    rw [htotal,allTrees]
    let i : Fin (n+1) := ⟨l.size-1,by dsimp [n]; omega⟩
    have hleft : i.val+1 = l.size := by dsimp [i]; omega
    have hright : n+1-i.val = r.size := by dsimp [n,i]; omega
    refine Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_image.mpr ⟨(l,r),?_,rfl⟩⟩
    exact Finset.mem_product.mpr ⟨hleft.symm ▸ hl, hright.symm ▸ hr⟩

theorem sum_forks (n : ℕ) (f : Tree → ℝ) :
    (∑ t ∈ allTrees (n+2), f t) =
      ∑ i : Fin (n+1), ∑ a ∈ allTrees (i.val+1), ∑ b ∈ allTrees (n+1-i.val), f (.fork a b) := by
  classical
  let pieces := fun i : Fin (n+1) => ((allTrees (i.val+1)).product
    (allTrees (n+1-i.val))).image (fun p => Tree.fork p.1 p.2)
  have hd : ((Finset.univ : Finset (Fin (n+1))) : Set (Fin (n+1))).PairwiseDisjoint pieces := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro t hi hj
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨⟨c,d⟩,hcd,he⟩ := Finset.mem_image.mp hj
    injection he with h₁ h₂
    change c = a at h₁
    have ha := size_of_mem (Finset.mem_product.mp hab).1
    have hc := size_of_mem (Finset.mem_product.mp hcd).1
    change a.size = i.val + 1 at ha
    change c.size = j.val + 1 at hc
    apply hij
    apply Fin.ext
    rw [← h₁,hc] at ha
    omega
  rw [allTrees, Finset.sum_biUnion hd]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_image (fun a _ b _ he => by
    obtain ⟨al,ar⟩ := a
    obtain ⟨bl,br⟩ := b
    injection he with hl hr
    change al = bl at hl
    change ar = br at hr
    subst bl
    subst br
    rfl)]
  exact Finset.sum_product _ _ _

end CPMoments
