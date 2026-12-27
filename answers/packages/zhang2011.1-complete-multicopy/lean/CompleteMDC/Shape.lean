module
public import CompleteMDC.Split
@[expose] public noncomputable section
namespace CompleteMDC
open Finset Real Filter Topology
open scoped Classical

variable {A : Type}

theorem leaves (t : Tree A) : 0 < size t := by
  induction t with
  | leaf => exact Nat.zero_lt_one
  | fork l r ih _ => exact Nat.add_pos_left ih _

theorem rigidity (n : ℝ) (hn : 1024 ≤ n) (p : Tree A → ℕ) (v : Tree A → ℝ)
    (t : Tree A) (cap : (size t : ℝ) ≤ 2*n) (h : validData n p v t) :
    (disciplined p t ∧ proper v t = ideal n (size t)) ∨
      ideal n (size t) + margin n ≤ proper v t := by
  have mp : 0 ≤ margin n := by
    unfold margin
    have : 0 < n := by linarith
    positivity
  induction t with
  | leaf => left; simp [disciplined,proper,ideal,target,cost,size]
  | fork l r il ir =>
    rw [size,Nat.cast_add] at cap
    obtain ⟨a,b,c,d⟩ := h
    have g := il (by linarith [Nat.cast_nonneg (α := ℝ) (size r)]) c
    have j := ir (by linarith [Nat.cast_nonneg (α := ℝ) (size l)]) d
    have s := split n (size l) (size r) hn (leaves _) (leaves _) cap (p l) (p r) (v l) (v r) a b
    dsimp only at s
    rw [size,Nat.cast_add,proper,disciplined]
    rcases s with ⟨eq,x,y,z⟩|u
    · rcases g with ⟨e,f⟩ | gl
      · rcases j with ⟨gr,fr⟩ | jj
        · exact Or.inl ⟨⟨eq,x,y,e,gr⟩,by linarith only [f,fr,z]⟩
        right; linarith only [f,jj,z]
      right
      rcases j with ⟨_,jr⟩|jr <;> linarith only [gl,jr,z,mp]
    right
    rcases g with ⟨_,gl⟩|gl <;> rcases j with ⟨_,jr⟩|jr <;> linarith only [gl,jr,u,mp]

theorem optimal (n : ℝ) (hn : 1024 ≤ n) (p : Tree A → ℕ) (v : Tree A → ℝ)
    (t : Tree A) (h : validData n p v t) (ok : disciplined p t) :
    proper v t = ideal n (size t) := by
  induction t with
  | leaf => simp [size,proper,ideal,target,cost]
  | fork l r il ir =>
    obtain ⟨a,b,c,d⟩ := h
    obtain ⟨eq,x,y,e,f⟩ := ok
    rw [proper,il c e,ir d f,size,Nat.cast_add,a.2.1 x,b.2.1 y,eq]
    have z := sameSize n (size r) hn (by exact_mod_cast leaves r)
    unfold ideal cost nominal
    unfold cost at z
    linarith only [z]

theorem perfect (p : Tree A → ℕ) (t : Tree A) (h : disciplined p t) : uniform t := by
  induction t with
  | leaf => trivial
  | fork l r il ir => exact ⟨h.1,il h.2.2.2.1,ir h.2.2.2.2⟩

theorem perfectCost (n k : ℝ) (h : ℕ) (hk : k = 2^h) :
    ideal n k = (1+1/(4*(n-1)))*k*h - k*(k-1)/(4*(n-1))-2*(k-1) := by
  have l : log k = h*log 2 := by rw [hk,log_pow]
  unfold ideal target cost
  rw [l,← mul_assoc k (h:ℝ) _,mul_div_cancel_right₀ _ (log_pos (by norm_num : (1:ℝ) < 2)).ne']
  by_cases e : n-1 = 0
  · rw [e]; ring
  field_simp
  ring

end CompleteMDC
