module

public import IndependentSwitching.Persistent
public import IndependentSwitching.TripodDefs

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace IndependentSwitching

open Finset

variable {X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
    {S : Set X} {a : A} {K : Type*}

theorem arm_centered (μ : Mutation A) (a c : A) (d : ℕ) :
    armTest μ d (centered a) c = fidelity μ ^ d * centered a c := by
  simp only [armTest, centered, mul_sub, mul_one, sum_sub_distrib, path_channel_total]
  simp only [mul_left_comm (pathChannel μ.val c _ d) (Fintype.card A : ℝ), ← mul_sum]
  have hp : ∑ t, pathChannel μ.val c t d * indicator t a = pathChannel μ.val c a d := by
    simp [indicator]
  rw [hp]
  simpa only [fidelity,mul_sub,mul_one] using path_channel_contrast μ.val c a d

theorem centered_moment (a : A) :
    uniformMean (fun c => centered a c * centered a c * centered a c) =
      (Fintype.card A - 1 : ℝ) * (Fintype.card A - 2 : ℝ) := by
  have : Nonempty A := ⟨a⟩
  let k := (Fintype.card A : ℝ)
  have h (c : A) : centered a c * centered a c * centered a c =
      k * (k^2 - 3*k + 3) * indicator c a - 1 := by
    unfold centered indicator k
    split <;> ring
  simp only [h, uniformMean_sub, uniformMean_const, uniformMean_mul]
  have h1 : uniformMean (fun c => indicator c a) = uniformWeight A := by
    simp [uniformMean, indicator]
  rw [h1]
  change k * _ * _ - 1 = (k-1)*(k-2)
  have hw : uniformWeight A * k = 1 := uniformWeight_mul_card
  linear_combination (k^2 - 3*k + 3) * hw

theorem tripod_value (hk : 2 < Fintype.card A) (C : Channel S a) (μ : Mutation A)
    (hl : tripodLaw C μ) (b : Fin C.r → Bool) (T : Triple S) :
    ∃ n : ℕ, tripodScore a T (C.emission μ b).mass = fidelity μ ^ n ∧
      2 * n = distance C b T.xy + distance C b T.yz + distance C b T.xz := by
  obtain ⟨l,m,n,hxy,hyz,hxz,h⟩ := hl b T
  refine ⟨l+m+n,?_,by omega⟩
  have he (c : A) : armTest μ l (centered a) c * armTest μ m (centered a) c *
      armTest μ n (centered a) c =
      fidelity μ ^ (l+m+n) * (centered a c * centered a c * centered a c) := by
    simp only [arm_centered, pow_add]
    ring
  rw [tripodScore,h]
  simp only [he, uniformMean_mul, centered_moment]
  have hk' : (2:ℝ) < Fintype.card A := by exact_mod_cast hk
  have hp : (Fintype.card A - 1 : ℝ) ≠ 0 := by linarith
  have hq : (Fintype.card A - 2 : ℝ) ≠ 0 := by linarith
  field_simp

/-- `lem:tripod` The squared centered triple moment factors into the pair scores. -/
theorem tripod_identity (hk : 2 < Fintype.card A) (C : Channel S a) (μ : Mutation A)
    (hl : tripodLaw C μ) (b : Fin C.r → Bool) (T : Triple S) :
    tripodScore a T (C.emission μ b).mass ^ 2 =
      pairScore a T.xy (C.emission μ b).mass * pairScore a T.yz (C.emission μ b).mass *
        pairScore a T.xz (C.emission μ b).mass := by
  obtain ⟨n,he,hn⟩ := tripod_value hk C μ hl b T
  have hk' : 1 < Fintype.card A := by omega
  simp only [he,channel_score hk',← pow_mul,← pow_add]
  rw [mul_comm n,hn]

theorem averaged_tripod {I : Type*} [Fintype I] (T : Triple S)
    (P : I → (X → A) → ℝ) :
    tripodScore a T (fun s => uniformMean (fun t => P t s)) =
      uniformMean (fun t => tripodScore a T (P t)) := by
  unfold tripodScore
  rw [uniformMean_test, uniformMean_mul]

theorem uniformMean_bit {I : Type*} [Fintype I] [DecidableEq I] (i : I) (r s : ℝ) :
    uniformMean (fun t : I → Bool => if t i then r else s) = (r+s)/2 := by
  let f := fun t : I → Bool => if t i then r else s
  have hi : Function.Involutive (fun t => cubeFlip t i) := by
    intro t
    funext j
    by_cases h : j = i <;> simp [cubeFlip,h]
  have h : uniformMean (fun t => f (cubeFlip t i)) = uniformMean f :=
    congrArg (fun u => uniformWeight (I → Bool) * u)
      (Fintype.sum_equiv hi.toPerm _ _ (fun _ => rfl))
  have e (t : I → Bool) : f t + f (cubeFlip t i) = r+s := by
    cases ht : t i <;> simp [f, cubeFlip, ht, add_comm]
  have he := uniformMean_add f (fun t => f (cubeFlip t i))
  simp only [e,uniformMean_const,h] at he
  change uniformMean f = _
  linarith

theorem earliest_fresh {r : ℕ} (p : Switches r) (hf : ∃ i, p.val i = 1/2) :
    ∃ i : Fresh p, ∀ j : Fin r, j < i.val → p.val j ≠ 1/2 := by
  obtain ⟨i,hi⟩ := hf
  have he : (univ : Finset (Fresh p)).Nonempty := ⟨⟨i,not_not.mpr hi⟩,mem_univ _⟩
  obtain ⟨j,_,hj⟩ := exists_min_image _ Subtype.val he
  exact ⟨j,fun t ht he => ht.not_ge (hj ⟨t,not_not.mpr he⟩ (mem_univ _))⟩

/-- `lem:tripod` A fresh coordinate gives a strict triple inequality in each conditional row. -/
theorem fresh_tripod (hk : 2 < Fintype.card A) (C : Channel S a) (μ : Mutation A)
    (hl : tripodLaw C μ) (ho : oppositePaths C) (p : Switches C.r)
    (hf : ∃ i, p.val i = 1/2) (x : Persistent p → Bool) :
    ∃ T : Triple S, tripodScore a T (conditioned C μ p x) ^ 2 <
      pairScore a T.xy (conditioned C μ p x) * pairScore a T.yz (conditioned C μ p x) *
        pairScore a T.xz (conditioned C μ p x) := by
  obtain ⟨i,hi⟩ := earliest_fresh p hf
  let y₀ : Fresh p → Bool := fun _ => false
  obtain ⟨T,l,m,n,d,hd,h⟩ := ho i (joinBits p x y₀)
  have hr (y : Fresh p → Bool) := h (joinBits p x y) (fun j hj =>
    (join_persistent p x y ⟨j,hi j hj⟩).trans (join_persistent p x y₀ ⟨j,hi j hj⟩).symm)
  let P := fun y => (C.emission μ (joinBits p x y)).mass
  have ha (y : Fresh p → Bool) :
      fidelity μ ^ distance C (joinBits p x y) T.xy =
      if y i then fidelity μ ^ (l+d) else fidelity μ ^ l := by
    rw [(hr y).1,join_fresh]
    split <;> rfl
  have hb (y : Fresh p → Bool) :
      fidelity μ ^ distance C (joinBits p x y) T.yz =
      if y i then fidelity μ ^ m else fidelity μ ^ (m+d) := by
    rw [(hr y).2.1,join_fresh]
    split <;> rfl
  have hc (y : Fresh p → Bool) : distance C (joinBits p x y) T.xz = n := (hr y).2.2
  have ht (y : Fresh p → Bool) : ∃ u : ℕ, tripodScore a T (P y) = fidelity μ ^ u ∧
      2*u = l+m+n+d := by
    obtain ⟨u,hu,he⟩ := tripod_value hk C μ hl (joinBits p x y) T
    rw [(hr y).1,(hr y).2.1,hc] at he
    exact ⟨u,hu,by split at he <;> omega⟩
  obtain ⟨u,_,hu⟩ := ht y₀
  have ht' (y : Fresh p → Bool) : tripodScore a T (P y) = fidelity μ ^ u := by
    obtain ⟨v,hv,he⟩ := ht y
    rwa [show u = v by omega]
  have hk' : 1 < Fintype.card A := by omega
  refine ⟨T,?_⟩
  rw [conditioned_score hk',conditioned_score hk',conditioned_score hk']
  unfold conditioned
  rw [averaged_tripod T P]
  simp only [ha,hb,hc,ht',uniformMean_bit,uniformMean_const,← pow_mul,mul_comm u,hu,pow_add]
  let z := fidelity μ
  have hp : 0 < z := fidelity_pos μ
  have hd' : z^d < 1 := pow_lt_one₀ hp.le (fidelity_lt (by omega) μ) hd.ne'
  have hv : 0 < z^l * z^m * z^n * (1-z^d)^2 := by
    have h₁ : 0 < 1-z^d := sub_pos.mpr hd'
    positivity
  change z^l * z^m * z^n * z^d < (z^l * z^d + z^l)/2 * ((z^m + z^m * z^d)/2) * z^n
  linarith

/-- `thm:tripod` On at least three letters no half-rate competitor can mimic a nonhalf fit. -/
theorem tripod_identification (hk : 2 < Fintype.card A) (D : K → Channel S a)
    (pick : Set (X × X) → X × X) (m : ℕ) (hd : familyValid D pick m)
    (θ φ : Parameters D) (hp : ∀ i, θ.2.2.val i ≠ 1/2)
    (ht : tripodLaw (D θ.1) θ.2.1) (hu : tripodLaw (D φ.1) φ.2.1)
    (ho : oppositePaths (D φ.1)) (n : ℕ)
    (hb : 2 ^ (D θ.1).r + 2 ^ Fintype.card (Persistent φ.2.2) ≤ n + 1)
    (h : ∀ w : List (X → A), w.length = n →
      wordProbability (familyModel D θ) w = wordProbability (familyModel D φ) w) :
    θ = φ := by
  have hk' : 1 < Fintype.card A := by omega
  obtain ⟨hw,e,he⟩ := pure_comparison hk' D θ φ hp n hb h
  apply nonhalf_equality hk' D pick m hd θ φ hp _ hw
  intro i hi
  let b : Fin (D θ.1).r → Bool := fun _ => false
  obtain ⟨T,hT⟩ := fresh_tripod hk _ _ hu ho φ.2.2 ⟨i,hi⟩ (e b)
  rw [← he] at hT
  exact hT.ne (tripod_identity hk _ _ ht b T)

end IndependentSwitching
