module

public import SplitRecall.Common
public import SplitRecall.BlockMoment

open scoped Classical

@[expose] public section

namespace SplitRecall

open Finset Real

variable {A B C I : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype I]
variable {p q : A → ℝ} {K L : I → A → ℝ} {u v : I → ℝ} {pi : A → ℝ} {P : A → A → ℝ}


variable {t : ℝ}

theorem spine_correlation (ht : 0 < t) (u : t < 1) (n : ℕ) (i : Fin (n+1)) :
    avg (spineLaw uniformBit (cfn t) n) (fun c => sign (c 0) * sign (c i)) = t ^ i.val := by
  have st := cfn_stationary ht u
  induction n with
  | zero =>
    rw [spine_zero]
    simp only [← sq,spin_square,avg_const st.2.1]
    fin_cases i; rfl
  | succ n ih =>
    rw [spine_sum]
    cases i using Fin.lastCases with
    | cast j =>
      simp only [append_start,append_before,fun a z => avg_const (st.1 a) z]
      exact ih j
    | last =>
      simp only [append_start,append_last]
      have e (c : Fin (n+1) → Bool) :
          avg (cfn t (c (Fin.last n))) (fun a => sign (c 0) * sign a) =
            t * (sign (c 0) * sign (c (Fin.last n))) := by
        rw [avg_mul,spin_step]; ring
      simp_rw [e]
      rw [avg_mul,ih]
      simp [pow_succ,mul_comm]

variable {r p h : ℕ}

private theorem emission_mean (ht : 0 < t) (u : t < 1) (j : Fin r)
    (bits : Fin r → Bool) (c : Spine Bool r p) :
    avg (emission (h := h) (cfn t) bits c)
      (fun z => sign (z.1 ⟨0,by omega⟩) * totalSpin (z.2 (false,j))) =
      ((2*t)^h * t^2) * (sign (c 0) * sign (c (slot p bits (false,j)))) := by
  have st := cfn_stationary ht u
  let core := fun a : Fin (p+4) => cfn t (c (anchor r a))
  let block := fun b => step (cfn t) (blockLaw (cfn t) h) (c (slot p bits b))
  have vc : ∀ a, validLaw (core a) := fun _ => st.1 _
  have vb : ∀ b, validLaw (block b) :=
    fun _ => step_valid st (block_valid st _) _
  rw [emission,avg_pair (productLaw core) (productLaw block)
    (fun a => sign (a ⟨0,by omega⟩)) (fun b => totalSpin (b (false,j))),
    avg_coord core vc _ sign,avg_coord block vb _ totalSpin]
  have e : anchor (p := p) r ⟨0,by omega⟩ = 0 := by ext; simp [anchor,attachment]
  unfold core block step
  rw [e,spin_step,avg_mix]
  simp_rw [block_mean ht u]
  rw [avg_mul,spin_step]
  ring

private theorem emission_second (ht : 0 < t) (u : t < 1) (j : Fin r)
    (bits : Fin r → Bool) (c : Spine Bool r p) :
    avg (emission (h := h) (cfn t) bits c)
      (fun z => (sign (z.1 ⟨0,by omega⟩) * totalSpin (z.2 (false,j)))^2) =
      2^h * varianceFactor t h := by
  have st := cfn_stationary ht u
  let core := fun a : Fin (p+4) => cfn t (c (anchor r a))
  let block := fun b => step (cfn t) (blockLaw (cfn t) h) (c (slot p bits b))
  have vc : ∀ a, validLaw (core a) := fun _ => st.1 _
  have vb : ∀ b, validLaw (block b) :=
    fun _ => step_valid st (block_valid st _) _
  simp only [mul_pow,spin_square]
  rw [emission,avg_pair (productLaw core) (productLaw block)
    (fun _ => 1) (fun b => totalSpin (b (false,j))^2),
    avg_const (product_valid vc),one_mul,avg_coord block vb _ (fun z => totalSpin z ^ 2)]
  unfold block step
  rw [avg_mix]
  simp_rw [block_second ht u]
  rw [avg_const (st.1 _)]

end SplitRecall

namespace SplitRecallResult

open SplitRecall Finset

theorem marker_score_exact (r p h : ℕ) (theta : ℝ)
    (ht : 0 < theta) (ht' : theta < 1) (j : Fin r) (bits : Fin r → Bool) :
    (∑ y : Leaf r p h → Bool, leafLaw uniformBit (cfn theta) bits y * markerScore j y) =
      (2 * theta) ^ h * theta ^ (j.val + 3 + if bits j then r + p else 0) ∧
    (∑ y : Leaf r p h → Bool, leafLaw uniformBit (cfn theta) bits y * markerScore j y ^ 2) =
      (2 : ℝ) ^ h * (1 + theta ^ 2 * ∑ i ∈ Finset.range h, (2 * theta ^ 2)^i) := by
  let e := observed Bool r p h
  let V := spineLaw uniformBit (cfn theta) (p+2*r+1)
  let F := emission (h := h) (p := p) (cfn theta) bits
  let f (z : (Fin (p+4) → Bool) × (Slot r → Block Bool h)) :=
    sign (z.1 ⟨0,by omega⟩) * totalSpin (z.2 (false,j))
  change avg (mix V F ∘ e) (f ∘ e) = _ ∧
    avg (mix V F ∘ e) ((fun z => f z ^ 2) ∘ e) = _
  rw [avg_equiv,avg_equiv,avg_mix,avg_mix]
  unfold F f
  simp_rw [emission_mean ht ht',emission_second ht ht']
  constructor
  · unfold V
    rw [avg_mul,spine_correlation ht ht']
    have s : (slot p bits (false,j)).val = j.val+1 + if bits j then r+p else 0 := by
      cases b : bits j <;> simp [slot,slotIndex,b]
    rw [s]
    simp only [pow_add]
    ring
  exact avg_const (spine_valid (cfn_stationary ht ht') _) _

theorem marker_score_bounds (r p h : ℕ) (theta : ℝ)
    (ht : 0 < theta) (ht' : 2 * theta ^ 2 < 1) (j : Fin r) (bits : Fin r → Bool) :
    (∑ y : Leaf r p h → Bool, leafLaw uniformBit (cfn theta) bits y * markerScore j y) =
      (2 * theta) ^ h * theta ^ (j.val + 3 + if bits j then r + p else 0) ∧
    (∑ y : Leaf r p h → Bool, leafLaw uniformBit (cfn theta) bits y * markerScore j y ^ 2) ≤
      (2 : ℝ) ^ h * (1 + theta ^ 2 / (1 - 2 * theta ^ 2)) := by
  have u : theta < 1 := by nlinarith
  obtain ⟨m,v⟩ := marker_score_exact r p h theta ht u j bits
  refine ⟨m,v.trans_le ?_⟩
  exact mul_le_mul_of_nonneg_left (factor_le h ht') (by positivity)

end SplitRecallResult
