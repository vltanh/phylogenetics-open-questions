module

public import LevelTwoMarkers.NoiseDefs

@[expose] public noncomputable section

namespace LevelTwoMarkers

open Finset
open scoped Classical

variable {Ω : Type} [Fintype Ω] {k : ℕ} {ρ η : ℝ}

def tilt (η : ℝ) (z : Option Bool) : ℝ :=
  (if z = some false then 1+2*η else 1) / (if z = some true then 1+2*η else 1)

lemma tilt_nonneg (h : 0 ≤ η) (z : Option Bool) : 0 ≤ tilt η z := by
  unfold tilt
  split_ifs <;> positivity

private lemma moment (u : ℝ) (hu : 0 ≤ u) (p : Ω → ℝ) (z : Ω → Option Bool)
    (ht : ∑ x, p x = 1) :
    ∑ x, p x * tilt u (z x) =
      1 + 2*u*voteMass p z false - (2*u/(1+2*u))*voteMass p z true := by
  have ha : 0 < 1 + 2*u := by linarith
  unfold voteMass
  nth_rw 1 [← ht]
  rw [Finset.mul_sum,Finset.mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro x _
  rcases hx : z x with _|(_|_) <;> simp [tilt]
  all_goals field_simp
  ring

lemma tilt_vote (p : Ω → ℝ) (z : Ω → Option Bool)
    (ht : ∑ x, p x = 1) (he : 0 ≤ η) (h : Reliable p z ρ η) :
    ∑ x, p x * tilt η (z x) ≤ 1 - 2*ρ*η^2 := by
  let c := voteMass p z true
  let b := voteMass p z false
  obtain ⟨hρ,hc⟩ := h
  change ρ ≤ c + b at hρ
  change (1/2 + η) * (c+b) ≤ c at hc
  have ha : 0 < 1 + 2*η := by linarith
  have e : ∑ x, p x * tilt η (z x) =
      1 + 2*η*b - (2*η/(1 + 2*η))*c := by
    exact moment η he p z ht
  rw [e]
  have hbc : 0 ≤ c / (1+2*η) - (c+b)/2 := by
    rw [sub_nonneg,le_div_iff₀ ha]
    linarith
  have h₁ := mul_nonneg he hbc
  have h₂ := mul_nonneg he (sub_nonneg.mpr hc)
  have h₃ := mul_le_mul_of_nonneg_right hρ (sq_nonneg η)
  have eq : 2*η / (1+2*η)*c = 2*η*(c / (1+2*η)) := by ring
  rw [eq]
  linarith

lemma tilt_bad (z : Fin k → Option Bool) (he : 0 ≤ η)
    (h : voteCount z true ≤ voteCount z false) :
    1 ≤ ∏ i, tilt η (z i) := by
  have h₁ : 1 ≤ 1 + 2*η := by linarith
  have ha : 0 < 1 + 2*η := by linarith
  unfold tilt
  rw [prod_div_distrib,← prod_filter,← prod_filter,prod_const,prod_const]
  rw [one_le_div (by positivity)]
  exact pow_le_pow_right₀ h₁ h

lemma prod_cap {ι : Type} (s : Finset ι) (a : ι → ℝ) (b : ℝ)
    (h : ∀ i, 0 ≤ a i ∧ a i ≤ b) : ∏ i ∈ s, a i ≤ b ^ s.card := by
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,card_insert_of_notMem hi,pow_succ']
    exact mul_le_mul (h i).2 ih (prod_nonneg fun j _ => (h j).1) ((h i).1.trans (h i).2)

lemma tilt_product (p : Fin k → Ω → ℝ) (z : Fin k → Ω → Option Bool)
    (hp : ∀ i x, 0 ≤ p i x) (ht : ∀ i, ∑ x, p i x = 1)
    (he : 0 ≤ η) (h : ∀ i, Reliable (p i) (z i) ρ η) :
    (∑ x : Fin k → Ω, (∏ i, p i (x i)) * ∏ i, tilt η (z i (x i))) ≤
      (1 - 2*ρ*η^2)^k := by
  simp_rw [← prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ => Ω) (fun i x => p i x * tilt η (z i x))]
  have hb := prod_cap univ (fun i => ∑ x, p i x * tilt η (z i x)) (1 - 2*ρ*η^2)
    fun i => ⟨sum_nonneg fun x _ => mul_nonneg (hp i x) (tilt_nonneg he _),
      tilt_vote (p i) (z i) (ht i) he (h i)⟩
  simpa using hb

/-- A union over the exact request trace works under arbitrary dependence between
markers in a single repetition. Repetitions may have different laws. -/
theorem trace_failure {Ω Q : Type} [Fintype Ω] {k : ℕ}
    (p : Fin k → Ω → ℝ) (z : Q → Fin k → Ω → Option Bool)
    (hp : ∀ i x, 0 ≤ p i x) (ht : ∀ i, ∑ x, p i x = 1)
    (ρ η : ℝ) (he : 0 ≤ η) (T : Finset Q)
    (h : ∀ q ∈ T, ∀ i, Reliable (p i) (z q i) ρ η)
    (success : (Fin k → Ω) → Prop)
    (hs : ∀ x, (∀ q ∈ T, voteCount (fun i => z q i (x i)) false <
      voteCount (fun i => z q i (x i)) true) → success x) :
    failureMass p success ≤ T.card * (1 - 2*ρ*η^2)^k := by
  classical
  let M (x : Fin k → Ω) := ∏ i, p i (x i)
  let R (x : Fin k → Ω) (q : Q) := M x * ∏ i, tilt η (z q i (x i))
  have hm (x) : 0 ≤ M x := prod_nonneg fun i _ => hp i _
  have hr (x q) : 0 ≤ R x q :=
    mul_nonneg (hm x) (prod_nonneg fun i _ => tilt_nonneg he _)
  calc
    failureMass p success ≤ ∑ x : Fin k → Ω, ∑ q ∈ T, R x q := by
      apply sum_le_sum
      intro x _
      split
      · exact sum_nonneg fun q _ => hr x q
      next he' =>
        obtain ⟨q,hq,hbad⟩ : ∃ q ∈ T, voteCount (fun i => z q i (x i)) true ≤
            voteCount (fun i => z q i (x i)) false := by
          have hn := mt (hs x) he'
          push Not at hn
          exact hn
        have hle : M x ≤ R x q :=
          le_mul_of_one_le_right (hm x) (tilt_bad _ he hbad)
        exact hle.trans (single_le_sum (fun r _ => hr x r) hq)
    _ = ∑ q ∈ T, ∑ x : Fin k → Ω, R x q := sum_comm
    _ ≤ ∑ _ ∈ T, (1 - 2*ρ*η^2)^k :=
      sum_le_sum fun q hq => tilt_product p (z q) hp ht he (h q hq)
    _ = _ := by simp


lemma count_change (u v : Fin k → Option Bool) (b : Bool) :
    voteCount u b ≤ voteCount v b + (univ.filter fun i => u i ≠ v i).card := by
  unfold voteCount
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro i hi
  have hb := (mem_filter.mp hi).2
  by_cases h : u i = v i
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h.symm.trans hb⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩)

theorem vote_replacements {k t : ℕ} (u v : Fin k → Option Bool)
    (hd : (Finset.univ.filter fun i => u i ≠ v i).card ≤ t)
    (hg : voteCount u false + 2*t < voteCount u true) :
    voteCount v false < voteCount v true := by
  have h₁ := count_change u v true
  have h₂ := count_change v u false
  have hdif : (univ.filter fun i => v i ≠ u i) = (univ.filter fun i => u i ≠ v i) := by
    ext i
    simp only [mem_filter,mem_univ,true_and]
    exact ne_comm
  rw [hdif] at h₂
  omega

private lemma reserve (u : ℝ) (hu : 0 ≤ u) (z : Fin k → Option Bool) (t : ℕ)
    (h : voteCount z true ≤ voteCount z false + 2*t) :
    1 ≤ (1+2*u)^(2*t) * ∏ i, tilt u (z i) := by
  have ha : 1 ≤ 1 + 2*u := by linarith
  unfold tilt
  rw [prod_div_distrib,← prod_filter,← prod_filter,prod_const,prod_const,
    ← mul_div_assoc,← pow_add, one_le_div (by positivity),add_comm (2*t)]
  exact pow_le_pow_right₀ ha h

theorem robust_trace {Ω Q : Type} [Fintype Ω] {k : ℕ}
    (p : Fin k → Ω → ℝ) (z : Q → Fin k → Ω → Option Bool)
    (hp : ∀ i x, 0 ≤ p i x) (ht : ∀ i, ∑ x, p i x = 1)
    (u : Q → ℝ) (hu : ∀ q, 0 ≤ u q) (t : Q → ℕ) (T : Finset Q)
    (success : (Fin k → Ω) → Prop)
    (hs : ∀ x, (∀ q ∈ T, voteCount (fun i => z q i (x i)) false + 2*t q <
      voteCount (fun i => z q i (x i)) true) → success x) :
    failureMass p success ≤ ∑ q ∈ T, (1+2*u q)^(2*t q) * ∏ i,
      (1 + 2*u q*voteMass (p i) (z q i) false -
        (2*u q/(1+2*u q))*voteMass (p i) (z q i) true) := by
  classical
  let M (x : Fin k → Ω) := ∏ i, p i (x i)
  let A (q : Q) := (1+2*u q)^(2*t q)
  let R (x : Fin k → Ω) (q : Q) := M x * (A q * ∏ i, tilt (u q) (z q i (x i)))
  have hm (x) : 0 ≤ M x := prod_nonneg fun i _ => hp i _
  have hr (x q) : 0 ≤ R x q := by
    have h := hu q
    exact mul_nonneg (hm x) (mul_nonneg (by unfold A; positivity)
      (prod_nonneg fun i _ => tilt_nonneg h _))
  calc
    failureMass p success ≤ ∑ x : Fin k → Ω, ∑ q ∈ T, R x q := by
      apply sum_le_sum
      intro x _
      split
      · exact sum_nonneg fun q _ => hr x q
      next he' =>
        obtain ⟨q,hq,hbad⟩ : ∃ q ∈ T, voteCount (fun i => z q i (x i)) true ≤
            voteCount (fun i => z q i (x i)) false + 2*t q := by
          have hn := mt (hs x) he'
          push Not at hn
          exact hn
        have hle : M x ≤ R x q :=
          le_mul_of_one_le_right (hm x) (reserve _ (hu q) _ _ hbad)
        exact hle.trans (single_le_sum (fun r _ => hr x r) hq)
    _ = ∑ q ∈ T, ∑ x : Fin k → Ω, R x q := sum_comm
    _ = _ := by
      refine sum_congr rfl fun q _ => ?_
      simp only [R,M,mul_left_comm (∏ i, p i _ : ℝ) (A q), ← Finset.mul_sum,
        ← prod_mul_distrib]
      rw [← Fintype.prod_sum (κ := fun _ => Ω) (fun i x => p i x * tilt (u q) (z q i x))]
      exact congrArg (A q * ·) (prod_congr rfl fun i _ => moment (u q) (hu q) _ _ (ht i))

end LevelTwoMarkers
