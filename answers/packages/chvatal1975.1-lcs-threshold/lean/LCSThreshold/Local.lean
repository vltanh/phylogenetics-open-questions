module
public import LCSThreshold.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LCSThreshold
open Finset Filter
open scoped Classical

theorem lcs_le {n : ℕ} (x y : Word n) : lcs x y ≤ n := by
  unfold lcs
  apply Finset.sup_le
  exact fun k hk => Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hk).1)

theorem lcs_witness {n : ℕ} (x y : Word n) :
    ∃ w : Word (lcs x y), (List.ofFn w).Sublist (List.ofFn x) ∧
      (List.ofFn w).Sublist (List.ofFn y) := by
  let S := (range (n+1)).filter fun k => ∃ w : Word k,
    (List.ofFn w).Sublist (List.ofFn x) ∧ (List.ofFn w).Sublist (List.ofFn y)
  have ne : S.Nonempty := by
    refine ⟨0,mem_filter.mpr ⟨mem_range.mpr (Nat.succ_pos n),fun _ => false,?_⟩⟩
    simp
  obtain ⟨k,hk,eq⟩ := S.exists_mem_eq_sup ne id
  change lcs x y = k at eq
  rw [eq]
  exact (mem_filter.mp hk).2

theorem common_le {n : ℕ} {x y : Word n} (l : List Bool)
    (hx : l.Sublist (List.ofFn x)) (hy : l.Sublist (List.ofFn y)) :
    l.length ≤ lcs x y := by
  have size : l.length ≤ n := by simpa using hx.length_le
  unfold lcs
  refine Finset.le_sup (f := (id : ℕ → ℕ)) (b := l.length) ?_
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le size),l.get,?_⟩
  rw [List.ofFn_get]
  exact ⟨hx,hy⟩

theorem lcs_comm {n : ℕ} (x y : Word n) : lcs x y = lcs y x := by
  have le (u v : Word n) : lcs u v ≤ lcs v u := by
    obtain ⟨w,hu,hv⟩ := lcs_witness u v
    simpa using common_le _ hv hu
  exact le_antisymm (le x y) (le y x)

theorem lcs_compl {n : ℕ} (x y : Word n) :
    lcs (fun i => !(x i)) (fun i => !(y i)) = lcs x y := by
  have le (u v : Word n) : lcs u v ≤ lcs (fun i => !(u i)) (fun i => !(v i)) := by
    obtain ⟨w,hu,hv⟩ := lcs_witness u v
    have sub (z : Word n) (h : (List.ofFn w).Sublist (List.ofFn z)) :
        ((List.ofFn w).map Bool.not).Sublist (List.ofFn fun i => !(z i)) := by
      simpa only [List.map_ofFn,Function.comp_def] using h.map Bool.not
    simpa using common_le _ (sub u hu) (sub v hv)
  exact le_antisymm (by simpa using le (fun i => !(x i)) (fun i => !(y i))) (le x y)

theorem trim {n : ℕ} (x y : Word n) (h : oneBitApart x y)
    (l : List Bool) (sub : l.Sublist (List.ofFn x)) :
    ∃ r : List Bool, r.Sublist l ∧ r.Sublist (List.ofFn y) ∧ l.length ≤ r.length + 1 := by
  induction n generalizing l with
  | zero => exact Fin.elim0 h.choose
  | succ n ih =>
    obtain ⟨i,same⟩ := h
    rw [List.ofFn_succ] at sub ⊢
    cases i using Fin.cases with
    | zero =>
      have tails : (fun j : Fin n => x j.succ) = (fun j => y j.succ) :=
        funext fun j => same _ j.succ_ne_zero
      rw [tails] at sub
      rcases List.sublist_cons_iff.mp sub with s | ⟨r,rfl,s⟩
      · exact ⟨l,List.Sublist.refl _,s.cons _,by omega⟩
      · exact ⟨r,(List.Sublist.refl _).cons _,s.cons _,by simp⟩
    | succ i =>
      have rest : oneBitApart (fun j : Fin n => x j.succ) (fun j => y j.succ) :=
        ⟨i,fun j ne => same _ (mt Fin.succ_inj.mp ne)⟩
      rw [← same 0 i.succ_ne_zero.symm]
      rcases List.sublist_cons_iff.mp sub with s | ⟨r,rfl,s⟩
      · obtain ⟨l',hl,hy,size⟩ := ih _ _ rest _ s
        exact ⟨l',hl,hy.cons _,size⟩
      · obtain ⟨r',hr,hy,size⟩ := ih _ _ rest _ s
        exact ⟨x 0 :: r',hr.cons_cons _,hy.cons_cons _,by simpa using size⟩

theorem one_bit_lipschitz {n : ℕ} (x x' y : Word n) (h : oneBitApart x x') :
    |(lcs x y : ℝ) - (lcs x' y : ℝ)| ≤ 1 := by
  have le (u v : Word n) (near : oneBitApart u v) : (lcs u y : ℝ) ≤ (lcs v y : ℝ) + 1 := by
    obtain ⟨w,hu,hy⟩ := lcs_witness u y
    obtain ⟨r,hr,hv,size⟩ := trim u v near _ hu
    rw [List.length_ofFn] at size
    exact_mod_cast size.trans (Nat.add_le_add_right (common_le r hv (hr.trans hy)) 1)
  obtain ⟨i,same⟩ := h
  have fwd := le x x' ⟨i,same⟩
  have rev := le x' x ⟨i,fun j ne => (same j ne).symm⟩
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end LCSThreshold
