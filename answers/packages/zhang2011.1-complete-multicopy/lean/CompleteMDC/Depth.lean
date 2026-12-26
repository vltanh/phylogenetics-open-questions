module
public import CompleteMDC.Decision
@[expose] public noncomputable section
namespace CompleteMDC
open Finset Real Filter Topology
open scoped Classical

variable {A : Type}

theorem height (t : Tree A) (u : uniform t) :
    ∃ h : ℕ, size t = 2^h ∧ levels t = size t*h := by
  induction t with
  | leaf => exact ⟨0,rfl,rfl⟩
  | fork l r il ir =>
    obtain ⟨eq,x,y⟩ := u
    obtain ⟨a,p,q⟩ := il x
    obtain ⟨b,j,k⟩ := ir y
    have e := (pow_right_strictMono₀ (by decide : (1:ℕ)<2)).injective (p.symm.trans (eq.trans j))
    subst b
    refine ⟨a+1,?_,?_⟩
    · rw [size,← eq,p,pow_succ]; omega
    rw [levels,size,q,k]
    ring

theorem linearDepth (t : Tree A) (h : ℕ) :
    size t*(h+1) ≤ levels t + 2^h ∧
    (size t*(h+1) = levels t + 2^h →
      size t ≤ 2^h ∧ (size t = 2^h → uniform t)) := by
  induction t generalizing h with
  | leaf x =>
    have p (n : ℕ) : n+1 ≤ 2^n := by
      induction n with
      | zero => decide
      | succ n ih => rw [pow_succ]; omega
    cases h with
    | zero => exact ⟨by simp [size,levels],fun _ => ⟨le_rfl,fun _ => trivial⟩⟩
    | succ h =>
      have : h+2 ≤ 2^(h+1) := p _
      simp only [size,levels,one_mul,zero_add]
      exact ⟨this,fun _ => ⟨by omega,fun _ => trivial⟩⟩
  | fork l r il ir =>
    rw [size,levels]
    cases h with
    | zero => simp only [pow_zero,zero_add,mul_one]; omega
    | succ h =>
      rw [pow_succ,Nat.mul_succ,add_mul]
      obtain ⟨lp,le⟩ := il h
      obtain ⟨rp,re⟩ := ir h
      refine ⟨by omega, ?_⟩
      intro h
      obtain ⟨a,b⟩ := le (by omega)
      obtain ⟨c,d⟩ := re (by omega)
      exact ⟨by omega,fun s => ⟨by omega,b (by omega),d (by omega)⟩⟩

theorem minimize (t : Tree A) (h : ℕ) (n : size t = 2^h) :
    size t*h ≤ levels t ∧ (size t*h = levels t ↔ uniform t) := by
  obtain ⟨x,y⟩ := linearDepth t h
  rw [Nat.mul_succ] at x y
  refine ⟨by omega,fun u => (y (by omega)).2 n,fun u => ?_⟩
  obtain ⟨b,p,q⟩ := height t u
  have e := (pow_right_strictMono₀ (by decide : (1:ℕ)<2)).injective (n.symm.trans p)
  rw [e,q]

end CompleteMDC
