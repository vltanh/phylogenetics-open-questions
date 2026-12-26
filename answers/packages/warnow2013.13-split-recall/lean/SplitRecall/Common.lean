module

public import SplitRecall.Blocks
public import SplitRecall.Spine

open scoped Classical

@[expose] public section

namespace SplitRecall

open Finset Real

variable {A B C I : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype I]
variable {p q : A → ℝ} {K L : I → A → ℝ} {u v : I → ℝ} {pi : A → ℝ} {P : A → A → ℝ}


abbrev Spine (A : Type*) (r p : ℕ) := Fin (p+2*r+1+1) → A

noncomputable def emission {r p h : ℕ} (P : A → A → ℝ) (bits : Fin r → Bool)
    (c : Spine A r p) :=
  pairLaw (productLaw (fun a => P (c (anchor (p := p) r a))))
    (productLaw (fun b => step P (blockLaw P h) (c (slot p bits b))))

theorem leaf_eq (pi : A → ℝ) (P : A → A → ℝ) (r p h : ℕ) (bits : Fin r → Bool) :
    leafLaw pi P (p := p) (h := h) bits =
      mix (spineLaw pi P (p+2*r+1)) (emission (p := p) (h := h) P bits) ∘ observed A r p h := by
  rfl

theorem leaf_valid (hP : stationary pi P) (r p h : ℕ) (bits : Fin r → Bool) :
    validLaw (leafLaw pi P (p := p) (h := h) bits) := by
  rw [leaf_eq]
  apply equiv_valid (observed A r p h)
  apply mix_valid (spine_valid hP _)
  intro c
  unfold emission
  apply pair_valid
  · apply product_valid; intro a; exact hP.1 _
  apply product_valid; intro b; exact step_valid hP (block_valid hP h) _

theorem avg_sum {C : Type*} [Fintype C] (p : A → ℝ) (f : A → C → ℝ) :
    avg p (fun x => ∑ i, f x i) = ∑ i, avg p (fun x => f x i) := by
  simp only [avg,mul_sum]
  exact sum_comm

end SplitRecall

namespace SplitRecallResult

open SplitRecall Finset

set_option maxHeartbeats 600000 in
theorem stem_information {A : Type*} [Fintype A] (pi : A → ℝ) (P : A → A → ℝ)
    (r p h : ℕ) (hP : stationary pi P) :
    ∃ Q : (Leaf r p h → A) → ℝ, validLaw Q ∧
      ∀ bits : Fin r → Bool, supportedBy (leafLaw pi P bits) Q ∧
        relEntropy (leafLaw pi P bits) Q ≤ 2 * r * info pi (step P (blockLaw P h)) := by
  let core (c : Spine A r p) :=
    productLaw (fun a : Fin (p+4) => P (c (anchor r a)))
  let T := step P (blockLaw P h)
  let B (s : Fin r → Bool) (c : Spine A r p) :=
    productLaw (fun b => T (c (slot p s b)))
  let q := productLaw (fun _ : Slot r => mix pi T)
  let V := spineLaw pi P (p+2*r+1)
  let e := observed A r p h
  have vt : ∀ x, validLaw (T x) := step_valid hP (block_valid hP h)
  have w (c : Spine A r p) : validLaw (core c) := product_valid fun a : Fin (p+4) => hP.1 (c (anchor r a))
  have t (s : Fin r → Bool) (c : Spine A r p) : validLaw (B s c) :=
    product_valid fun b => vt (c (slot p s b))
  have vq : validLaw q := product_valid fun _ => mix_valid hP.2.1 vt
  have vv : validLaw V := spine_valid hP _
  let R (c : Spine A r p) := pairLaw (core c) q
  have vr (c : Spine A r p) : validLaw (R c) := pair_valid (w c) vq
  refine ⟨mix V R ∘ e,equiv_valid _ (mix_valid vv vr),?_⟩
  intro s
  let F (c : Spine A r p) := pairLaw (core c) (B s c)
  have vf (c : Spine A r p) : validLaw (F c) := pair_valid (w c) (t s c)
  have sup := support_stationary hP vt
  have sb (c : Spine A r p) : supportedBy (B s c) q :=
    support_product (fun b => vt (c (slot p s b))) (fun b => sup (c (slot p s b)))
  have sf (c : Spine A r p) : supportedBy (F c) (R c) :=
    support_pair (w c) (t s c) (fun _ => id) (sb c)
  rw [leaf_eq]
  change supportedBy (mix V F ∘ e) _ ∧ relEntropy (mix V F ∘ e) _ ≤ _
  refine ⟨support_equiv _ (support_mix vv vf vr sf),?_⟩
  rw [kl_equiv]
  refine (kl_mix vv vf vr sf).trans_eq ?_
  let g (x : A) := relEntropy (T x) (mix pi T)
  have idc (c : Spine A r p) :
      relEntropy (F c) (R c) = ∑ b, g (c (slot p s b)) := by
    unfold F R
    rw [kl_pair (w c) (t s c) (fun _ => id) (sb c),kl_self,zero_add]
    exact kl_product (fun b => vt (c (slot p s b))) (fun b => sup (c (slot p s b)))
  simp_rw [idc]
  rw [avg_sum]
  have idv (i : Fin (p+2*r+1+1)) : avg V (fun c => g (c i)) = info pi T :=
    spine_marginal hP _ _ _
  simp only [idv,sum_const,card_univ,Slot,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
    nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
  rfl

theorem common_leaf_law_stem {A : Type*} [Fintype A] (pi : A → ℝ) (P : A → A → ℝ)
    (eta : ℝ) (hP : stationary pi P) (hη : 0 ≤ eta)
    (hcontract : contractsEntropy pi P eta) (r p h : ℕ) :
    ∃ Q : (Leaf r p h → A) → ℝ, validLaw Q ∧
      ∀ bits : Fin r → Bool, supportedBy (leafLaw pi P bits) Q ∧
        relEntropy (leafLaw pi P bits) Q ≤ 2 * r * min 1 eta * entropy pi * (2 * eta) ^ h := by
  obtain ⟨Q,v,k⟩ := stem_information pi P r p h hP
  refine ⟨Q,v,fun bits => ⟨(k bits).1,(k bits).2.trans ?_⟩⟩
  have c : info pi (step P (blockLaw P h)) ≤ min 1 eta * info pi (blockLaw P h) := by
    rcases min_choice (1 : ℝ) eta with e|e
    · rw [e,one_mul]; exact info_step_le hP (block_valid hP h)
    rw [e]; exact step_info hP (block_valid hP h) hcontract
  refine (mul_le_mul_of_nonneg_left (c.trans (mul_le_mul_of_nonneg_left
    (block_info hP hη hcontract h) (by positivity))) (by positivity : 0 ≤ 2 * (r : ℝ))).trans_eq ?_
  ring

theorem common_leaf_law {A : Type*} [Fintype A] (pi : A → ℝ) (P : A → A → ℝ)
    (eta : ℝ) (hP : stationary pi P) (hη : 0 ≤ eta)
    (hcontract : contractsEntropy pi P eta) (r p h : ℕ) (hr : 0 < r) :
    ∃ Q : (Leaf r p h → A) → ℝ, validLaw Q ∧
      ∀ bits : Fin r → Bool, supportedBy (leafLaw pi P bits) Q ∧
        relEntropy (leafLaw pi P bits) Q ≤ 2 * r * entropy pi * (2 * eta) ^ h := by
  obtain ⟨Q,v,k⟩ := common_leaf_law_stem pi P eta hP hη hcontract r p h
  refine ⟨Q,v,fun bits => ⟨(k bits).1,(k bits).2.trans ?_⟩⟩
  have h1 := entropy_nonneg hP.2.1
  have h2 : 0 < (r : ℝ) := by exact_mod_cast hr
  have le := mul_le_mul_of_nonneg_left (min_le_left (1 : ℝ) eta)
    (by positivity : 0 ≤ 2 * (r : ℝ) * entropy pi * (2*eta)^h)
  linarith

end SplitRecallResult
