module
public import LCSThreshold.Local
public import LCSThreshold.Diagonal
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LCSThreshold
open Finset
open scoped Classical

theorem reflected_mean {n : ℕ} (i : Fin (n+1)) : avg (diff i) = 0 := by
  have inv (p : WordPair n) : swapRev (swapRev p) = p := by simp [swapRev]
  let e : WordPair n ≃ WordPair n := ⟨swapRev,swapRev,inv,inv⟩
  have shift : (∑ p, pref i (swapRev p)) = ∑ p, pref i p := e.sum_comp (pref i)
  simp only [avg,diff,sum_sub_distrib,shift,sub_self,zero_div]

theorem get_common (x y : List Bool) :
    ∃ l : List Bool, l.length = common x y ∧ l.Sublist x ∧ l.Sublist y := by
  let S := (range (x.length+1)).filter fun k =>
    ∃ l : List Bool, l.length = k ∧ l.Sublist x ∧ l.Sublist y
  have ne : S.Nonempty := by
    refine ⟨0,mem_filter.mpr ⟨mem_range.mpr (Nat.succ_pos _),[],?_⟩⟩
    simp
  obtain ⟨k,hk,eq⟩ := S.exists_mem_eq_sup ne id
  change common x y = k at eq
  rw [eq]
  exact (mem_filter.mp hk).2

theorem below_common {l x y : List Bool} (hx : l.Sublist x) (hy : l.Sublist y) :
    l.length ≤ common x y := by
  unfold common
  refine Finset.le_sup (f := (id : ℕ → ℕ)) (b := l.length) ?_
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hx.length_le),l,rfl,hx,hy⟩

private theorem common_flip (x y : List Bool) : common x y = common y x := by
  have le (a b : List Bool) : common a b ≤ common b a := by
    obtain ⟨l,eq,ha,hb⟩ := get_common a b
    exact eq.ge.trans (below_common hb ha)
  exact le_antisymm (le x y) (le y x)

private theorem reverse_word {n : ℕ} (x : Word n) :
    (List.ofFn fun j => x j.rev) = (List.ofFn x).reverse := by
  apply List.ext_getElem (by simp)
  intro j h₁ h₂
  rw [List.getElem_ofFn,List.getElem_reverse,List.getElem_ofFn]
  apply congrArg x
  apply Fin.ext
  simp only [Fin.val_rev,List.length_ofFn]
  omega

theorem reflected_le {n : ℕ} (i : Fin (n+1)) (p : WordPair n) :
    2 * pref i p ≤ (lcs p.1 p.2 : ℝ) + diff i p := by
  have hi : i.val ≤ n := by omega
  obtain ⟨l,size,hx,hy⟩ := get_common ((List.ofFn p.1).take i.val)
    ((List.ofFn p.2).take (n-i.val))
  obtain ⟨r,size',hy',hx'⟩ := get_common ((List.ofFn (swapRev p).1).take i.val)
    ((List.ofFn (swapRev p).2).take (n-i.val))
  have ex : r.reverse.Sublist ((List.ofFn p.1).drop i.val) := by
    simpa only [swapRev,reverse_word,List.reverse_take,List.length_reverse,List.length_ofFn,
      List.reverse_reverse,Nat.sub_sub_self hi] using hx'.reverse
  have ey : r.reverse.Sublist ((List.ofFn p.2).drop (n-i.val)) := by
    simpa only [swapRev,reverse_word,List.reverse_take,List.length_reverse,List.length_ofFn,
      List.reverse_reverse] using hy'.reverse
  have h := common_le (x := p.1) (y := p.2) (l ++ r.reverse)
    (by simpa only [List.take_append_drop] using hx.append ex)
    (by simpa only [List.take_append_drop] using hy.append ey)
  rw [List.length_append,List.length_reverse,size,size'] at h
  have lim : pref i p + pref i (swapRev p) ≤ (lcs p.1 p.2 : ℝ) := by
    unfold pref
    exact_mod_cast h
  unfold diff
  linarith only [lim]

private theorem take_word {n k : ℕ} (x : Word n) (hk : k ≤ n) :
    (List.ofFn x).take k = List.ofFn (fun j : Fin k => x (j.castLE hk)) := by
  apply List.ext_getElem (by simp [min_eq_left hk])
  intro j h₁ h₂
  rw [List.getElem_take,List.getElem_ofFn,List.getElem_ofFn]
  rfl

private theorem list_lip {n : ℕ} (x y : Word n) (near : oneBitApart x y)
    (l : List Bool) :
    |(common (List.ofFn x) l : ℝ) - (common (List.ofFn y) l : ℝ)| ≤ 1 := by
  have le (a b : Word n) (h : oneBitApart a b) :
      (common (List.ofFn a) l : ℝ) ≤ (common (List.ofFn b) l : ℝ) + 1 := by
    obtain ⟨s,size,ha,hl⟩ := get_common (List.ofFn a) l
    obtain ⟨r,hr,hb,lim⟩ := trim a b h s ha
    rw [size] at lim
    exact_mod_cast lim.trans (Nat.add_le_add_right (below_common hb (hr.trans hl)) 1)
  obtain ⟨i,h⟩ := near
  have fwd := le x y ⟨i,h⟩
  have rev := le y x ⟨i,fun j ne => (h j ne).symm⟩
  exact abs_le.mpr ⟨by linarith,by linarith⟩

private theorem take_lip {n k : ℕ} (x y : Word n) (i : Fin n)
    (h : ∀ j, j ≠ i → x j = y j) (hk : k ≤ n) (l : List Bool) :
    |(common ((List.ofFn x).take k) l : ℝ) - (common ((List.ofFn y).take k) l : ℝ)| ≤
      if i.val < k then 1 else 0 := by
  rw [take_word x hk,take_word y hk]
  by_cases e : i.val < k
  · rw [ite_eq_left e]
    exact list_lip _ _ ⟨⟨i.val,e⟩,fun j ne => h _ (fun eq => ne (Fin.ext (congrArg (@Fin.val n) eq)))⟩ l
  · have eq : (fun j : Fin k => x (j.castLE hk)) = (fun j : Fin k => y (j.castLE hk)) :=
      funext fun j => h _ (fun eq => e (eq ▸ (show (j.castLE hk).val < k from j.isLt)))
    simp [e,eq]

private theorem lip_both {n k : ℕ} (x y : Word n) (h : oneBitApart x y) (hk : k ≤ n)
    (l r : List Bool) :
    |(common ((List.ofFn x).take k) l : ℝ) - (common ((List.ofFn y).take k) l : ℝ)| +
    |(common ((List.ofFn fun j => x j.rev).take (n-k)) r : ℝ) -
      (common ((List.ofFn fun j => y j.rev).take (n-k)) r : ℝ)| ≤ 1 := by
  obtain ⟨i,hi⟩ := h
  have a := take_lip x y i hi hk l
  have b := take_lip (fun j => x j.rev) (fun j => y j.rev) i.rev
    (fun j ne => hi _ (mt Fin.rev_eq_iff.mp ne)) (Nat.sub_le n k) r
  refine (add_le_add a b).trans ?_
  rw [Fin.val_rev]
  split_ifs <;> norm_num
  omega

theorem reflected_lip {n : ℕ} (i : Fin (n+1)) (p p' : WordPair n) (h : neighbors p p') :
    |diff i p - diff i p'| ≤ 1 := by
  have hi : i.val ≤ n := by omega
  unfold diff
  rw [sub_sub_sub_comm]
  refine (abs_sub _ _).trans ?_
  simp only [pref,swapRev]
  rcases h with ⟨h,e⟩ | ⟨e,h⟩
  · rw [← e,common_flip _ ((List.ofFn fun j => p.1 j.rev).take _),
      common_flip _ ((List.ofFn fun j => p'.1 j.rev).take _)]
    exact lip_both _ _ h hi _ _
  · rw [← e,common_flip _ ((List.ofFn p.2).take _),common_flip _ ((List.ofFn p'.2).take _)]
    have both := lip_both _ _ h (Nat.sub_le n i.val)
      ((List.ofFn p.1).take i.val) ((List.ofFn fun j => p.1 j.rev).take (n-i.val))
    rw [Nat.sub_sub_self hi] at both
    exact both

end LCSThreshold
