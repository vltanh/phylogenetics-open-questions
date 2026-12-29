module

public import ThinBinets.LocalGap
public import ThinBinets.Variance

set_option autoImplicit false

@[expose] public section

namespace ThinBinets
noncomputable section
open scoped Classical
open Finset Function

variable {M : Type} [Fintype M]
open Equiv

theorem perm_rank (f : M → ℕ) (π : Perm M) (x : M) :
    Rank (f ∘ π) x = Rank f (π x) := by
  unfold Rank
  rw [← Fintype.card_subtype,← Fintype.card_subtype]
  exact Fintype.card_congr (π.subtypeEquiv (fun _ => Iff.rfl))

theorem perm_collision (k : ℕ) (f : M → ℕ) (π : Perm M) (x y : M) :
    collision k (f ∘ π) x y = collision k f (π x) (π y) := by
  simp [collision,block,perm_rank]

theorem leading_bound (x : M) {f : M → ℕ} (h : Injective f) :
    FieldSize M * (∑ π : Perm M, if leads (f ∘ π) x then (1:ℝ) else 0) ≤ FieldSize (Perm M) := by
  let l (z) : ℝ := if leads f z then 1 else 0
  have e (π : Perm M) : (if leads (f ∘ π) x then (1:ℝ) else 0) = l (π x) := by
    have key : leads (f ∘ π) x ↔ leads f (π x) := by
      exact ⟨fun p y => by simpa using p (π.symm y), fun p z => p (π z)⟩
    simp [key,l]
  have c (z : M) : (∑ π : Perm M, l (π x)) = ∑ π : Perm M, l (π z) := by
    symm
    simpa using Equiv.sum_comp (Equiv.mulRight (Equiv.swap x z)) (fun π : Perm M => l (π x))
  have total : (∑ z, l z) ≤ 1 := by
    have : (univ.filter (leads f)).card ≤ 1 := by
      apply card_le_one.mpr
      intro a ha b hb
      exact h (le_antisymm ((mem_filter.mp ha).2 b) ((mem_filter.mp hb).2 a))
    unfold l
    rw [sum_boole]
    exact_mod_cast this
  simp_rw [e]
  calc
    _ = ∑ _ : M, ∑ π : Perm M, l (π x) := by simp [FieldSize,nsmul_eq_mul]
    _ = ∑ z, ∑ π : Perm M, l (π z) := sum_congr rfl fun z _ => c z
    _ = ∑ _π : Perm M, ∑ z, l z := by
        rw [sum_comm]
        exact sum_congr rfl fun π _ => Equiv.sum_comp π l
    _ ≤ ∑ _π : Perm M, (1:ℝ) := sum_le_sum fun _ _ => total
    _ = _ := by simp [FieldSize]

/-- `lem:randompair` A fixed distinct pair collides in a uniformly permuted order with probability at most twice the reciprocal block count. -/
theorem random_pair {k : ℕ} (hk : 0 < k) (hm : 2 ≤ Fintype.card M)
    {f : M → ℕ} (h : Injective f) {x y : M} (ne : x ≠ y) :
    (∑ π : Perm M, collision k (f ∘ π) x y) ≤ FieldSize (Perm M) * (2 / (k:ℝ)) := by
  let V (z : M) := ∑ π : Perm M, collision k (f ∘ π) x z
  have same {z} (hz : z ≠ x) : V y = V z := by
    unfold V
    simp only [perm_collision]
    symm
    simpa [Equiv.swap_apply_of_ne_of_ne ne hz.symm] using
      Equiv.sum_comp (Equiv.mulRight (Equiv.swap y z)) (fun π : Perm M => collision k f (π x) (π y))
  have lower : (2:ℝ) ≤ FieldSize M := by unfold FieldSize; exact_mod_cast hm
  have mass : (FieldSize M-1) * V y ≤ FieldSize (Perm M) * (FieldSize M / k) := by
    calc
      _ = ∑ _z ∈ (univ.erase x), V y := by
        rw [sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,
          Nat.cast_sub (by omega),Nat.cast_one]
      _ = ∑ z ∈ univ.erase x, V z := sum_congr rfl fun z hz => same (mem_erase.mp hz).1
      _ = ∑ z, V z := by rw [sum_erase_eq_sub (mem_univ _)]; simp [V,collision]
      _ ≤ ∑ _π : Perm M, (FieldSize M / k) := by
        unfold V
        rw [sum_comm]
        refine sum_le_sum fun π _ => (one_collision (h.comp π.injective) k x).trans ?_
        apply (le_div_iff₀ (by positivity : (0:ℝ) < k)).mpr
        unfold FieldSize
        exact_mod_cast Nat.div_mul_le_self (Fintype.card M) k
      _ = _ := by simp [FieldSize,nsmul_eq_mul]
  apply le_of_mul_le_mul_left _ (show 0 < FieldSize M - 1 by linarith)
  refine mass.trans ?_
  have hp := field_pos (Perm M)
  field_simp
  linarith

/-- `thm:envelope` Under a random relative order the expected payoff is at most twice the reciprocal block count, for any dependence of tree shape on order. -/
theorem random_order {k : ℕ} (p : Probe M) (hk : 0 < k)
    (hm : 2 ≤ Fintype.card M) (l : k ≤ Fintype.card M)
    {f : M → ℕ} (h : Injective f) (a : Perm M → ℝ)
    (u : ∀ π, a π ≤ p.envelope k (f ∘ π)) :
    (∑ π, a π) ≤ FieldSize (Perm M) * (2 / (k:ℝ)) := by
  have lead := leading_bound p.first h
  let e (π : Perm M) := if leads (f ∘ π) p.first then (1:ℝ) else 0
  have lead' : (∑ π, e π) ≤ FieldSize (Perm M) * (1 / (k:ℝ)) := by
    have n : (k:ℝ) ≤ FieldSize M := by unfold FieldSize; exact_mod_cast l
    have pos : 0 ≤ ∑ π, e π := sum_nonneg fun π _ => by unfold e; split <;> norm_num
    rw [← mul_div_assoc,le_div_iff₀ (by positivity : (0:ℝ)<k)]
    unfold e at *
    linarith [mul_le_mul_of_nonneg_right n pos]
  have ties : (∑ π : Perm M, p.ties k (f ∘ π)) ≤ FieldSize (Perm M) * (2 / (k:ℝ)) := by
    let w := FieldSize (Perm M) * (2 / (k:ℝ))
    unfold Probe.ties Probe.avg Law.mean
    rw [sum_comm]
    refine le_trans ?_ (mean_const p.law w).le
    unfold Law.mean
    refine sum_le_sum ?_
    rintro ⟨x,y,z⟩ _
    rw [← mul_sum]
    rcases (p.law.pos (x,y,z)).eq_or_lt with e|v
    · simp [← e]
    apply mul_le_mul_of_nonneg_left _ v.le
    obtain ⟨a,b,c⟩ := p.distinct _ _ _ v
    dsimp only
    simp only [div_eq_mul_inv,← sum_mul,sum_add_distrib]
    unfold w
    linarith [random_pair hk hm h a,random_pair hk hm h b,random_pair hk hm h c]
  have all := sum_le_sum (s:=univ) (fun π _ => u π)
  unfold Probe.envelope at all
  rw [sum_add_distrib] at all
  simp only [div_eq_mul_inv,← sum_mul] at all
  unfold e at lead'
  simp only [div_eq_mul_inv] at lead' ties ⊢
  norm_num at all lead'
  linarith

theorem under_envelope (p : Probe M) (k : ℕ) (f : M → ℕ) (P : Prop) :
    (if P ∧ leads f p.first then (1 : ℝ) else p.ties k f / 2) ≤ p.envelope k f := by
  have l : 0 ≤ p.ties k f := by
    rw [← mean_const p.law 0]
    apply mean_mono
    intro v _
    simp only [collision]
    split_ifs <;> norm_num
  unfold Probe.envelope
  split_ifs <;> first | tauto | linarith

end
end ThinBinets
