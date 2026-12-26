module
public import CompleteMDC.Incidence
public import CompleteMDC.Budget
@[expose] public noncomputable section
namespace CompleteMDC
open Finset Real Filter Topology
open scoped Classical

variable {A : Type}

theorem incidence (n : ℝ) (p : Tree A → ℕ) (v : Tree A → ℝ)
    (J : Type) [Fintype J] (hn : 1024 ≤ n) (t : Tree A)
    (cap : (size t : ℝ) ≤ 2*n) (h : frequencies n p v J t) :
    localData n p v t := by
  obtain ⟨a,b,r,y,h⟩ := h
  dsimp only at h
  obtain ⟨total,prod,count,avg,hr,hx,hy,tails⟩ := h
  rw [total,Nat.cast_add] at cap
  have bound := aggregate r y (n/2) (((a:ℝ)+b)/(2*n)) (by linarith) hr hx
    ((div_le_one (by linarith)).mpr cap) tails
  obtain ⟨pairs,triplets,blocks⟩ := blockCounts n a b hn
  unfold localData
  rw [total,Nat.cast_add,prod,avg,pairs]
  exact cladeData n a b _ _ _ hn cap triplets (count.trans blocks)
    (div_nonneg (sum_nonneg fun i _ => hy i) (by positivity)) bound

theorem allData (n : ℝ) (p : Tree A → ℕ) (v : Tree A → ℝ)
    (J : Type) [Fintype J] (hn : 1024 ≤ n) (s : Tree A)
    (cap : (size s : ℝ) ≤ 2*n) (h : onClades (frequencies n p v J) s) :
    validData n p v s := by
  induction s with
  | leaf => trivial
  | fork l r il ir =>
    rw [size,Nat.cast_add] at cap
    obtain ⟨x,y,a,b⟩ := h
    have u : (size l:ℝ) ≤ 2*n := by linarith [Nat.cast_nonneg (α := ℝ) (size r)]
    have w : (size r:ℝ) ≤ 2*n := by linarith [Nat.cast_nonneg (α := ℝ) (size l)]
    exact ⟨incidence n p v J hn l u x,incidence n p v J hn r w y,il u a,ir w b⟩

end CompleteMDC
