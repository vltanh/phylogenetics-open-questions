module

public import CollessMoments.Branching
import all CollessMoments.Defs
import all CollessMoments.Branching

public noncomputable section
namespace CollessMoments
open scoped BigOperators

private theorem address_mem (n i j : ℕ) :
    (i,j) ∈ addresses n ↔ 1 ≤ i ∧ i < j ∧ i+j ≤ n := by
  have hp : (i,j) ∈ (Finset.Icc 1 n).product (Finset.Icc 1 n) ↔
      i ∈ Finset.Icc 1 n ∧ j ∈ Finset.Icc 1 n := Finset.mem_product
  simp only [addresses, Finset.mem_filter, hp, Finset.mem_Icc]
  omega

private theorem address_step (n : ℕ) (hn : 1 ≤ n) :
    (addresses (n+2)).card = (addresses n).card+n := by
  let first := (Finset.Icc 2 (n+1)).image (fun j => (1,j))
  let rest := (addresses n).image (fun x => (x.1+1,x.2+1))
  have hdisj : Disjoint first rest := by
    apply Finset.disjoint_left.mpr
    rintro _ h1 h2
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨⟨a,b⟩, hab, he⟩ := Finset.mem_image.mp h2
    have ha := (address_mem n a b).mp hab
    have hc : a+1 = 1 := congrArg Prod.fst he
    omega
  have hp : addresses (n+2) = first ∪ rest := by
    ext ⟨i,j⟩
    simp only [address_mem, Finset.mem_union]
    constructor
    · rintro ⟨hi,hij,hs⟩
      by_cases he : i=1
      · subst i
        exact Or.inl (Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩)
      · apply Or.inr
        exact Finset.mem_image.mpr ⟨(i-1,j-1),
          (address_mem n (i-1) (j-1)).mpr ⟨by omega, by omega, by omega⟩,
          Prod.ext (by dsimp; omega) (by dsimp; omega)⟩
    · rintro (h1 | h2)
      · obtain ⟨t, ht, he⟩ := Finset.mem_image.mp h1
        obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp ht
        have hi : 1=i := congrArg Prod.fst he
        have hj : t=j := congrArg Prod.snd he
        omega
      · obtain ⟨⟨a,b⟩, h, he⟩ := Finset.mem_image.mp h2
        obtain ⟨ha,hab,hs⟩ := (address_mem n a b).mp h
        have hi : a+1=i := congrArg Prod.fst he
        have hj : b+1=j := congrArg Prod.snd he
        omega
  have h1 : first.card = n := by
    unfold first
    rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h), Nat.card_Icc]
    omega
  have h2 : rest.card = (addresses n).card := by
    unfold rest
    apply Finset.card_image_of_injective
    intro ⟨a,b⟩ ⟨c,d⟩ he
    have hleft : a+1=c+1 := congrArg Prod.fst he
    have hright : b+1=d+1 := congrArg Prod.snd he
    exact Prod.ext (by omega) (by omega)
  rw [hp, Finset.card_union_of_disjoint hdisj, h1, h2, Nat.add_comm]

theorem query_count (n : ℕ) (hn : 1 ≤ n) : (addresses n).card = (n-1)^2/4 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hs : n ≤ 2
    · interval_cases n <;> decide
    · obtain ⟨m, rfl⟩ : ∃ m, n = m+2 := ⟨n-2, by omega⟩
      rw [address_step m (by omega), ih m (by omega) (by omega)]
      have he : (m+2-1)^2 = (m-1)^2 + 4*m := by
        obtain ⟨k, rfl⟩ : ∃ k, m=k+1 := ⟨m-1, by omega⟩
        simp only [Nat.add_sub_cancel, show k+1+2-1=k+2 by omega]
        ring
      omega

private theorem tree_index_agree (t u : Toll) (ht : Admissible t) (hu : Admissible u)
    (n : ℕ) (h : ∀ x ∈ addresses n, t x.1 x.2 = u x.1 x.2)
    (p : Tree) (hp : p.size ≤ n) : p.index t = p.index u := by
  induction p with
  | leaf => simp [Tree.index]
  | fork l r hl hr =>
    simp only [Tree.size] at hp
    rw [Tree.index, Tree.index, hl (by omega), hr (by omega)]
    have hL := l.size_pos
    have hR := r.size_pos
    by_cases he : l.size = r.size
    · rw [he, ht.2.1, hu.2.1]
    · by_cases hlt : l.size < r.size
      · rw [h (l.size,r.size) ((address_mem n _ _).mpr ⟨by omega,hlt,hp⟩)]
      · rw [ht.1 l.size r.size, hu.1 l.size r.size,
          h (r.size,l.size) ((address_mem n _ _).mpr ⟨by omega,by omega,by omega⟩)]

private def baseline : Toll := fun i j => if i=j then 0 else 1

private def boosted (a b : ℕ) : Toll := fun i j =>
  baseline i j + if (i=a ∧ j=b) ∨ (i=b ∧ j=a) then 1 else 0

private theorem baseline_admissible : Admissible baseline := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    simp [baseline, eq_comm]
  · intro i
    simp [baseline]
  · intro i j hij
    simp [baseline, hij]

private theorem boosted_admissible {a b : ℕ} (hab : a < b) : Admissible (boosted a b) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    unfold boosted
    rw [baseline_admissible.1 i j]
    have he : ((i=a ∧ j=b) ∨ (i=b ∧ j=a)) ↔ ((j=a ∧ i=b) ∨ (j=b ∧ i=a)) := by tauto
    simp only [he]
  · intro i
    have h : ¬ ((i=a ∧ i=b) ∨ (i=b ∧ i=a)) := by omega
    simp [boosted, baseline, h]
  · intro i j hij
    unfold boosted
    simp only [baseline, ite_eq_right hij]
    split <;> norm_num

private theorem boost_mono (a b i j : ℕ) : baseline i j ≤ boosted a b i j := by
  unfold boosted
  split <;> linarith

private theorem index_mono {t u : Toll} (h : ∀ i j, t i j ≤ u i j) (p : Tree) :
    p.index t ≤ p.index u := by
  induction p with
  | leaf => simp [Tree.index]
  | fork l r hl hr =>
    simp only [Tree.index]
    exact add_le_add (add_le_add hl hr) (h _ _)

private theorem embed_improvement {t u : Toll} (h : ∀ i j, t i j ≤ u i j)
    (p : Tree) (hp : p.index t < p.index u) (k : ℕ) :
    ∃ tree : Tree, tree.size = p.size+k ∧ tree.index t < tree.index u := by
  induction k with
  | zero => exact ⟨p, by simp, hp⟩
  | succ k ih =>
    obtain ⟨s,hs,ht⟩ := ih
    refine ⟨.fork .leaf s, ?_, ?_⟩
    · simp only [Tree.size, hs]; omega
    · simp only [Tree.index, Tree.size, zero_add]
      exact add_lt_add_of_lt_of_le ht (h 1 s.size)

private theorem boost_improves (M : Model) (n a b : ℕ) (ha : 1 ≤ a) (hab : a < b)
    (hs : a+b ≤ n) : mean M baseline n < mean M (boosted a b) n := by
  let l := caterpillar (a-1)
  let r := caterpillar (b-1)
  have hl : l.size=a := by dsimp [l]; rw [caterpillar_size]; omega
  have hr : r.size=b := by dsimp [r]; rw [caterpillar_size]; omega
  have hp : (l.fork r).index baseline < (l.fork r).index (boosted a b) := by
    simp only [Tree.index, hl, hr]
    apply add_lt_add_of_le_of_lt (add_le_add (index_mono (boost_mono a b) l)
      (index_mono (boost_mono a b) r))
    simp [boosted]
  obtain ⟨w,hw,hwlt⟩ := embed_improvement (boost_mono a b) (.fork l r) hp (n-(a+b))
  have hwsize : w.size=n := by rw [hw,Tree.size,hl,hr]; omega
  have hwm := w.mem_allTrees
  rw [hwsize] at hwm
  have ht : (0 : ℝ) < total M n := by exact_mod_cast (total_pos M (show 0 < n by omega))
  unfold mean average
  apply div_lt_div_of_pos_right _ ht
  apply Finset.sum_lt_sum
  · intro p _
    exact mul_le_mul_of_nonneg_left (index_mono (boost_mono a b) p) (by positivity)
  · exact ⟨w,hwm,mul_lt_mul_of_pos_left hwlt (by exact_mod_cast w.weight_pos M)⟩

theorem exact_mean_addresses (M : Model) (n : ℕ) (_hn : 1 ≤ n) (q : Finset (ℕ × ℕ))
    (horder : ∀ x ∈ q, x.1 ≤ x.2) : determinesMean M n q ↔ addresses n ⊆ q := by
  constructor
  · intro hd
    rintro ⟨a,b⟩ hab
    obtain ⟨ha,hab',hs⟩ := (address_mem n a b).mp hab
    by_contra hq
    have hagree : ∀ x ∈ q, baseline x.1 x.2 = boosted a b x.1 x.2 := by
      rintro ⟨i,j⟩ hmem
      have hle := horder (i,j) hmem
      have hneq : ¬ ((i=a ∧ j=b) ∨ (i=b ∧ j=a)) := by
        rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
        · exact hq hmem
        · exact (Nat.not_le_of_gt hab') hle
      simp [boosted, hneq]
    exact (ne_of_lt (boost_improves M n a b ha hab' hs))
      (hd baseline (boosted a b) baseline_admissible (boosted_admissible hab') hagree)
  · intro h t u ht hu hagree
    apply average_congr
    intro p hp
    exact tree_index_agree t u ht hu n (fun x hx => hagree x (h hx)) p
      (size_of_mem_allTrees hp).le

end CollessMoments
