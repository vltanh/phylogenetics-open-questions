module

/- Adapted from the companion symmetric split toll formalization, PR #616
   (Apache-2.0), preserving the original finite probability model. -/

/- The ordered root-split and normalization proofs are adapted from the
width-increase package, commit 69ca9b02c30a9b7a2593288020e178e18f3c72f2, Apache-2.0. -/

public import Furnas.Defs
import all Furnas.Defs

@[expose] public noncomputable section
namespace Furnas
open scoped BigOperators

theorem Tree.size_pos (u : Tree) : 0 < u.size := by
  induction u <;> simp [Tree.size]; omega

theorem size_of_mem_allTrees {n : ℕ} {t : Tree} (ht : t ∈ allTrees n) : t.size = n := by
  induction n using Nat.strong_induction_on generalizing t with
  | ind n ih =>
      cases n with
      | zero => simp [allTrees] at ht
      | succ n =>
          cases n with
          | zero =>
              have he : t = Tree.leaf := by simpa [allTrees] using ht
              simp [he, Tree.size]
          | succ n =>
              rw [allTrees] at ht
              obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp ht
              obtain ⟨⟨l,r⟩, hlr, rfl⟩ := Finset.mem_image.mp hi
              have hpair := Finset.mem_product.mp hlr
              have hib := i.isLt
              rw [Tree.size, ih (i.val+1) (by omega) hpair.1,
                ih (n+1-i.val) (by omega) hpair.2]
              omega

theorem Tree.mem_allTrees (t : Tree) : t ∈ allTrees t.size := by
  induction t with
  | leaf => simp [Tree.size, allTrees]
  | fork l r hl hr =>
      have hL := l.size_pos
      have hR := r.size_pos
      let n := l.size+r.size-2
      have hsum : l.size+r.size = n+2 := by omega
      let i : Fin (n+1) := ⟨l.size-1, by omega⟩
      have hiL : i.val+1 = l.size := by dsimp [i]; omega
      have hiR : n+1-i.val = r.size := by dsimp [i, n]; omega
      rw [Tree.size, hsum, allTrees]
      apply Finset.mem_biUnion.mpr
      refine ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨(l,r), ?_, rfl⟩⟩
      exact Finset.mem_product.mpr ⟨by simpa only [hiL] using hl, by simpa only [hiR] using hr⟩

/-- The disjoint ordered root splits separate the weight sums. -/
theorem total_split (M : Model) (n : ℕ) :
    total M (n+2) =
      ∑ i : Fin (n+1), branchWeight M (n+2) (i.val+1) *
        total M (i.val+1) * total M (n+1-i.val) := by
  unfold total
  rw [allTrees, Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_image (by
      intro p _ q _ h
      exact Prod.ext (Tree.fork.inj h).1 (Tree.fork.inj h).2)]
    rw [show (∑ p ∈ (allTrees (i.val+1)).product (allTrees (n+1-i.val)),
        (Tree.fork p.1 p.2).weight M) =
          ∑ l ∈ allTrees (i.val+1), ∑ r ∈ allTrees (n+1-i.val), (Tree.fork l r).weight M from
        Finset.sum_product _ _ (fun p : Tree × Tree => (Tree.fork p.1 p.2).weight M)]
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l hl
    apply Finset.sum_congr rfl
    intro r hr
    have hls := size_of_mem_allTrees hl
    have hrs := size_of_mem_allTrees hr
    have hs : r.size + l.size = n+2 := by have := i.isLt; omega
    rw [Tree.weight, hs, hrs]
  · intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro t hti htj
    obtain ⟨⟨l,r⟩, hp, rfl⟩ := Finset.mem_image.mp hti
    obtain ⟨⟨l',r'⟩, hq, he⟩ := Finset.mem_image.mp htj
    have hleft := (Tree.fork.inj he).1
    have hi := size_of_mem_allTrees (Finset.mem_product.mp hp).1
    have hj := size_of_mem_allTrees (Finset.mem_product.mp hq).1
    have hsize := congrArg Tree.size hleft
    apply hij
    apply Fin.ext
    omega

theorem uniform_total (n : ℕ) : total .uniform (n+1) = catalan n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      cases n with
      | zero => simp [total, allTrees, Tree.weight]
      | succ n =>
          rw [total_split, catalan_succ]
          apply Finset.sum_congr rfl
          intro i _
          have hi := i.isLt
          have he : n+1-i.val = (n-i.val)+1 := by omega
          rw [ih i.val (by omega), he, ih (n-i.val) (by omega)]
          simp [branchWeight]

theorem yule_total (n : ℕ) : total .yule (n+1) = n.factorial := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      cases n with
      | zero => simp [total, allTrees, Tree.weight]
      | succ n =>
          rw [total_split, Nat.factorial_succ]
          calc
            _ = ∑ _ : Fin (n+1), n.factorial := by
              apply Finset.sum_congr rfl
              intro i _
              have hi := i.isLt
              have he : n+1-i.val = (n-i.val)+1 := by omega
              rw [ih i.val (by omega), he, ih (n-i.val) (by omega)]
              simpa [branchWeight] using Nat.choose_mul_factorial_mul_factorial (show i.val ≤ n by omega)
            _ = _ := by simp

theorem Tree.weight_pos (M : Model) (u : Tree) : 0 < u.weight M := by
  induction u with
  | leaf => simp [Tree.weight]
  | fork l r hl hr =>
    have hb : 0 < branchWeight M (l.size+r.size) l.size := by
      cases M with
      | uniform => simp [branchWeight]
      | yule =>
        apply Nat.choose_pos
        have hL := l.size_pos
        have hR := r.size_pos
        omega
    simpa only [Tree.weight] using Nat.mul_pos (Nat.mul_pos hb hl) hr

def caterpillar : ℕ → Tree
  | 0 => .leaf
  | n+1 => .fork .leaf (caterpillar n)

theorem caterpillar_size (n : ℕ) : (caterpillar n).size = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [caterpillar, Tree.size, ih, Nat.add_comm]

theorem total_pos (M : Model) {n : ℕ} (hn : 0 < n) : 0 < total M n := by
  have h : (caterpillar (n-1)).size = n := by rw [caterpillar_size]; omega
  have hm := (caterpillar (n-1)).mem_allTrees
  rw [h] at hm
  exact lt_of_lt_of_le (Tree.weight_pos M _) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hm)

theorem cat_eq (n : ℕ) : cat n = (catalan n : ℝ) := by
  have h := congrArg (fun k : Nat => (k : ℝ)) (succ_mul_catalan_eq_centralBinom n)
  push_cast at h
  unfold cat
  rw [div_eq_iff (by positivity)]
  simpa [Nat.centralBinom, Nat.succ_eq_add_one, mul_comm] using h.symm

theorem root_probability (M : Model) (n : ℕ) (i : Fin (n+1)) :
    prob M (n+2) (i.val+1) =
      (branchWeight M (n+2) (i.val+1) : ℝ) * total M (i.val+1) *
        total M (n+1-i.val) / total M (n+2) := by
  have hi := i.isLt
  have hj : n+1-i.val = (n-i.val)+1 := by omega
  cases M with
  | uniform =>
    simp [prob, branchWeight, hj, uniform_total, cat_eq]
  | yule =>
    rw [hj, yule_total, yule_total, yule_total]
    have he := Nat.choose_mul_factorial_mul_factorial (show i.val ≤ n by omega)
    have he' := congrArg (fun k : ℕ => (k : ℝ)) he
    push_cast at he'
    simp only [prob, branchWeight, Nat.add_sub_cancel] at *
    have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    rw [he', Nat.factorial_succ, Nat.cast_mul]
    have hs : (↑(n+1) : ℝ) ≠ 0 := by positivity
    rw [show n+2-1 = n+1 by omega]
    field_simp

theorem sum_root_sizes (n : ℕ) (g : ℕ → ℝ) :
    (∑ i : Fin (n+1), g (i.val+1)) = ∑ i ∈ Finset.Ico 1 (n+2), g i := by
  apply Finset.sum_bij (fun i _ => i.val+1)
  · intro i _
    have hi := i.isLt
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  · intro i _ j _ h
    exact Fin.ext (by omega)
  · intro i hi
    have hb := Finset.mem_Ico.mp hi
    exact ⟨⟨i-1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
  · intros
    rfl

theorem average_as_mass (M : Model) (n : ℕ) (f : Tree → ℝ) :
    average M n f = ∑ u ∈ allTrees n, mass M n u * f u := by
  simp only [average, mass, Finset.sum_div, div_mul_eq_mul_div]

theorem mass_sum (M : Model) (n : ℕ) (hn : 0 < n) :
    ∑ u ∈ allTrees n, mass M n u = 1 := by
  have ht : (total M n : ℝ) ≠ 0 := by exact_mod_cast (total_pos M hn).ne'
  rw [show (∑ u ∈ allTrees n, mass M n u) = (total M n : ℝ) / total M n by
    simp [mass, ← Finset.sum_div, total]]
  exact div_self ht

theorem average_fork (M : Model) (n : ℕ) (f : Tree → ℝ) :
    average M (n+2) f = ∑ i ∈ Finset.Ico 1 (n+2),
      prob M (n+2) i * average M i (fun l =>
        average M (n+2-i) (fun r => f (.fork l r))) := by
  rw [average_as_mass, ← sum_root_sizes, allTrees, Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro i _
    have hi := i.isLt
    have hj : n+2-(i.val+1) = n+1-i.val := by omega
    rw [Finset.sum_image (by
      intro p _ q _ h
      exact Prod.ext (Tree.fork.inj h).1 (Tree.fork.inj h).2),
      show (∑ x ∈ (allTrees (i.val+1)).product (allTrees (n+1-i.val)),
          mass M (n+2) (x.1.fork x.2) * f (x.1.fork x.2)) =
        ∑ l ∈ allTrees (i.val+1), ∑ r ∈ allTrees (n+1-i.val),
          mass M (n+2) (l.fork r) * f (l.fork r) from
        Finset.sum_product _ _ (fun x : Tree × Tree =>
          mass M (n+2) (.fork x.1 x.2) * f (.fork x.1 x.2)), hj]
    simp_rw [average_as_mass, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l hl
    apply Finset.sum_congr rfl
    intro r hr
    have hls := size_of_mem_allTrees hl
    have hrs := size_of_mem_allTrees hr
    have hs : l.size+r.size = n+2 := by omega
    have hleft : (total M (i.val+1) : ℝ) ≠ 0 :=
      by exact_mod_cast (total_pos M (show 0 < i.val+1 by omega)).ne'
    have hright : (total M (n+1-i.val) : ℝ) ≠ 0 :=
      by exact_mod_cast (total_pos M (show 0 < n+1-i.val by omega)).ne'
    rw [root_probability, mass, Tree.weight, hs, hls]
    simp only [mass, Nat.cast_mul]
    field_simp
  · intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro t hti htj
    obtain ⟨⟨l,r⟩, hp, rfl⟩ := Finset.mem_image.mp hti
    obtain ⟨⟨l',r'⟩, hq, he⟩ := Finset.mem_image.mp htj
    have hleft := (Tree.fork.inj he).1
    have hi := size_of_mem_allTrees (Finset.mem_product.mp hp).1
    have hj := size_of_mem_allTrees (Finset.mem_product.mp hq).1
    have hsize := congrArg Tree.size hleft
    apply hij
    apply Fin.ext
    omega

theorem average_congr (M : Model) (n : ℕ) {f g : Tree → ℝ}
    (h : ∀ t ∈ allTrees n, f t = g t) : average M n f = average M n g := by
  unfold average
  congr 1
  exact Finset.sum_congr rfl (fun u hu => by rw [h u hu])

theorem average_add (M : Model) (n : ℕ) (f g : Tree → ℝ) :
    average M n (fun t => f t + g t) = average M n f + average M n g := by
  simp_rw [average_as_mass, mul_add, Finset.sum_add_distrib]

theorem average_sub (M : Model) (n : ℕ) (f g : Tree → ℝ) :
    average M n (fun t => f t - g t) = average M n f - average M n g := by
  simp_rw [average_as_mass, mul_sub, Finset.sum_sub_distrib]

theorem average_mul (M : Model) (n : ℕ) (c : ℝ) (f : Tree → ℝ) :
    average M n (fun t => c * f t) = c * average M n f := by
  simp_rw [average_as_mass, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem average_const (M : Model) (n : ℕ) (hn : 0 < n) (c : ℝ) :
    average M n (fun _ => c) = c := by
  rw [average_as_mass, ← Finset.sum_mul, mass_sum M n hn, one_mul]

end Furnas
