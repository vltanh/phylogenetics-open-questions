module

public import SplitRecall.Information

open scoped Classical

@[expose] public section

namespace SplitRecall

open Finset Real

variable {A B C I : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype I]
variable {p q : A → ℝ} {K L : I → A → ℝ} {u v : I → ℝ} {pi : A → ℝ} {P : A → A → ℝ}

variable {T U : A → B → ℝ} {eta : ℝ}


theorem block_zero (x : A) (f : Block A 0 → ℝ) :
    avg (blockLaw P 0 x) f = f (fun _ => x) := by
  simp [avg,blockLaw]

theorem block_successor (P : A → A → ℝ) (h : ℕ) (x : A) :
    blockLaw P (h+1) x = pairLaw (step P (blockLaw P h) x) (step P (blockLaw P h) x)
      ∘ halves A h := by
  ext y; rw [blockLaw]; rfl

theorem block_valid (hP : stationary pi P) (h : ℕ) (x : A) :
    validLaw (blockLaw P h x) := by
  induction h generalizing x with
  | zero =>
    constructor
    · intro a; rw [blockLaw]; split <;> norm_num
    simp [blockLaw]
  | succ h ih =>
    rw [block_successor]
    exact equiv_valid _ (pair_valid (step_valid hP ih x) (step_valid hP ih x))

private theorem zero_kl (_hP : stationary pi P) (x : A) :
    relEntropy (blockLaw P 0 x) (mix pi (blockLaw P 0)) = -log (pi x) := by
  have inj : Function.Injective (fun a : A => fun _ : Fin (2^0) => a) := by
    intro a b e
    exact congrFun e ⟨0,by decide⟩
  have eq : mix pi (blockLaw P 0) (fun _ => x) = pi x := by
    simp only [mix,blockLaw,inj.eq_iff]
    simp
  change avg (blockLaw P 0 x)
    (fun y => log (blockLaw P 0 x y / mix pi (blockLaw P 0) y)) = _
  rw [block_zero,eq,blockLaw]
  simp

theorem block_step (hP : stationary pi P) (h : ℕ) :
    info pi (blockLaw P (h+1)) ≤
    info pi (step P (blockLaw P h)) + info pi (step P (blockLaw P h)) := by
  let T := step P (blockLaw P h)
  have hT : ∀ x, validLaw (T x) := step_valid hP (block_valid hP h)
  have hU := mix_valid hP.2.1 hT
  have s := support_stationary hP hT
  let Q := pairLaw (mix pi T) (mix pi T) ∘ halves A h
  have k := info_le hP (block_valid hP (h+1)) (Q := Q)
    (equiv_valid _ (pair_valid hU hU)) (fun x => by
      rw [block_successor]
      exact support_equiv _ (support_pair (hT x) (hT x) (s x) (s x)))
  have d (x : A) : relEntropy (blockLaw P (h+1) x) Q =
      relEntropy (T x) (mix pi T) + relEntropy (T x) (mix pi T) := by
    unfold Q
    rw [block_successor,kl_equiv]
    exact kl_pair (hT x) (hT x) (s x) (s x)
  simp_rw [d] at k
  rw [avg_add] at k
  exact k

theorem block_info (hP : stationary pi P) (hη : 0 ≤ eta)
    (contract : contractsEntropy pi P eta) (h : ℕ) :
    info pi (blockLaw P h) ≤ entropy pi * (2 * eta) ^ h := by
  induction h with
  | zero =>
    simp only [info,zero_kl hP,avg,entropy,pow_zero,mul_one,mul_neg,sum_neg_distrib]
    exact le_rfl
  | succ h ih =>
    let T := step P (blockLaw P h)
    have k := block_step hP h
    have c : info pi T ≤ eta * (entropy pi * (2 * eta)^h) :=
      (step_info hP (block_valid hP h) contract).trans (mul_le_mul_of_nonneg_left ih hη)
    rw [pow_succ (2*eta)]
    refine k.trans ((add_le_add c c).trans_eq ?_)
    ring

theorem entropy_nonneg (hp : validLaw p) : 0 ≤ entropy p := by
  apply neg_nonneg.mpr
  apply sum_nonpos
  intro x _
  exact mul_nonpos_of_nonneg_of_nonpos (hp.1 x) (log_nonpos (hp.1 x) (hp.le_one x))

end SplitRecall
