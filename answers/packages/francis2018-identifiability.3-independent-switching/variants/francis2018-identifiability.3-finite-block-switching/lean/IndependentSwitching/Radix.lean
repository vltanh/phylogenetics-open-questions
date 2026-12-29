module

public import IndependentSwitching.Mutation

@[expose] public section
namespace IndependentSwitching

section

open Finset

universe u
variable {X : Type u} [DecidableEq X]

private theorem residual_step (w : List (Peel X)) (f : (X → X → ℕ) → ℕ) (r : ℕ) (z : ℝ) :
    resolutionMean w (fun d => z ^ (f d - r)) =
      (1 - z) * resolutionMean w (fun d => if f d ≤ r then 1 else 0) +
      z * resolutionMean w (fun d => z ^ (f d - (r + 1))) := by
  induction w generalizing f with
  | nil =>
    simp only [resolutionMean]
    by_cases he : f (fun _ _ => 4) ≤ r
    · simp [he, Nat.sub_eq_zero_of_le he, Nat.sub_eq_zero_of_le (Nat.le_succ_of_le he)]
    rw [ite_eq_right he, show f (fun _ _ => 4) - r =
      (f (fun _ _ => 4) - (r + 1)) + 1 from by omega, pow_succ]
    ring
  | cons t w ih =>
    simp only [resolutionMean]
    have h₁ := ih (f ∘ insertDistances t false)
    have h₂ := ih (f ∘ insertDistances t true)
    simp only [Function.comp_def] at h₁ h₂ ⊢
    cases ht : t.hybrid <;>
      simp only [ite_true, Bool.false_eq_true, ite_false, h₁, h₂]
    ring

private theorem residual_close (w : List (Peel X)) (f : (X → X → ℕ) → ℕ)
    (r : ℕ) (z : ℝ) (hz : 0 < z) (hz' : z < 1) :
    let c := resolutionMean w (fun d => if f d ≤ r then 1 else 0)
    c ≤ resolutionMean w (fun d => z ^ (f d - r)) ∧
      resolutionMean w (fun d => z ^ (f d - r)) ≤ c + z := by
  induction w generalizing f with
  | nil =>
    simp only [resolutionMean]
    by_cases he : f (fun _ _ => 4) ≤ r
    · simp [he, Nat.sub_eq_zero_of_le he, hz.le]
    have h := (pow_right_strictAnti₀ hz hz').antitone
      (show 1 ≤ f (fun _ _ => 4) - r by omega)
    rw [pow_one] at h
    simp only [he, ite_false, zero_add]
    exact ⟨by positivity, h⟩
  | cons t w ih =>
    simp only [resolutionMean]
    have h₁ := ih (f ∘ insertDistances t false)
    have h₂ := ih (f ∘ insertDistances t true)
    simp only [Function.comp_def] at h₁ h₂ ⊢
    cases ht : t.hybrid <;>
      simp only [ite_true, Bool.false_eq_true, ite_false]
    · exact h₁
    constructor <;> linarith

private theorem cumulative_integer (w : List (Peel X)) (f : (X → X → ℕ) → ℕ) (r R : ℕ)
    (hR : (w.filter Peel.hybrid).length ≤ R) :
    ∃ k : ℕ, (2 : ℝ) ^ R * resolutionMean w (fun d => if f d ≤ r then 1 else 0) = k := by
  induction w generalizing f R with
  | nil =>
    rw [resolutionMean]
    split
    · exact ⟨2 ^ R, by simp⟩
    · exact ⟨0, by simp⟩
  | cons t w ih =>
    rw [resolutionMean]
    cases ht : t.hybrid
    · simp [ht] at hR
      exact ih (f ∘ insertDistances t false) R hR
    · simp [ht] at hR
      cases R with
      | zero => omega
      | succ R =>
        obtain ⟨u,hu⟩ := ih (f ∘ insertDistances t false) R (by omega)
        obtain ⟨v,hv⟩ := ih (f ∘ insertDistances t true) R (by omega)
        refine ⟨u+v, ?_⟩
        simp only [Function.comp_def, ite_true, Nat.cast_add] at hu hv ⊢
        rw [←hu, ←hv,pow_succ]
        ring

private theorem equal_cumulative {w v : List (Peel X)} {x y : X} {r R : ℕ} {z : ℝ}
    (hw : (w.filter Peel.hybrid).length ≤ R) (hv : (v.filter Peel.hybrid).length ≤ R)
    (hz : 0 < z) (hs : (2 : ℝ)^R * z < 1)
    (h : resolutionMean w (fun d => z ^ (d x y - r)) =
      resolutionMean v (fun d => z ^ (d x y - r))) :
    resolutionMean w (fun d => if d x y ≤ r then 1 else 0) =
      resolutionMean v (fun d => if d x y ≤ r then 1 else 0) := by
  have h1 : (1 : ℝ) ≤ 2^R := one_le_pow₀ (by norm_num)
  have hz' : z < 1 := by nlinarith
  obtain ⟨m, hm⟩ := cumulative_integer w (fun d => d x y) r R hw
  obtain ⟨n, hn⟩ := cumulative_integer v (fun d => d x y) r R hv
  obtain ⟨a,b⟩ := residual_close w (fun d => d x y) r z hz hz'
  obtain ⟨c,d⟩ := residual_close v (fun d => d x y) r z hz hz'
  have hmn : m < n + 1 := by
    have hm' : (m : ℝ) < n + 1 := by
      have hle := mul_le_mul_of_nonneg_left (a.trans (h.le.trans d)) (by positivity : (0 : ℝ) ≤ 2 ^ R)
      rw [mul_add, hm, hn] at hle
      linarith
    exact_mod_cast hm'
  have hnm : n < m + 1 := by
    have hn' : (n : ℝ) < m + 1 := by
      have hle := mul_le_mul_of_nonneg_left (c.trans (h.ge.trans b)) (by positivity : (0 : ℝ) ≤ 2 ^ R)
      rw [mul_add, hm, hn] at hle
      linarith
    exact_mod_cast hn'
  apply mul_left_cancel₀ (by positivity : (2 : ℝ)^R ≠ 0)
  rw [hm,hn,show m = n by omega]

private theorem residual_one (w : List (Peel X)) (c : ℕ) (z : ℝ) (r : ℕ) (h : c ≤ r) :
    resolutionMean w (fun _ => z ^ (c-r)) = 1 := by
  rw [Nat.sub_eq_zero_of_le h, pow_zero]
  simpa using resolution_affine w (fun _ => 0) 0 1

private theorem residual_end (w : List (Peel X)) (x y : X) (r : ℕ) (z : ℝ)
    (hr : 2*w.length+4 ≤ r) :
    resolutionMean w (fun d => z ^ (d x y - r)) = 1 := by
  induction w generalizing x y r with
  | nil =>
    simp only [List.length_nil] at hr
    rw [resolutionMean, Nat.sub_eq_zero_of_le (by omega : 4 ≤ r), pow_zero]
  | cons t w ih =>
    simp only [List.length_cons] at hr
    have shift (a b : X) (c : ℕ) (hc : c ≤ 2) :
        resolutionMean w (fun d => z ^ (d a b + c - r)) = 1 := by
      have eq (k : ℕ) : k + c - r = k - (r - c) := by omega
      simp_rw [eq]
      exact ih a b (r-c) (by omega)
    have off (s : Bool) :
        resolutionMean w ((fun d => z ^ (d x y - r)) ∘ insertDistances t s) = 1 := by
      simp only [Function.comp_def, insertDistances]
      split_ifs <;>
        first | exact shift _ _ _ (by omega)
              | exact residual_one _ _ _ _ (by omega)
              | exact ih _ _ _ (by omega)
    rw [resolutionMean]
    cases ht : t.hybrid <;> norm_num [off]

theorem radial_extension (w v : List (Peel X)) (x y : X) (R : ℕ) (z : ℝ)
    (hw : (w.filter Peel.hybrid).length ≤ R) (hv : (v.filter Peel.hybrid).length ≤ R)
    (hz : 0 < z) (hs : (2 : ℝ)^R * z < 1)
    (h : pairSignal z w x y = pairSignal z v x y) (t : ℝ) :
    pairSignal t w x y = pairSignal t v x y := by
  let f := fun d : X → X → ℕ => d x y
  have aux (n r : ℕ) (hn : 2*w.length + 2*v.length + 4 ≤ r+n)
      (he : resolutionMean w (fun d => z ^ (f d - r)) =
            resolutionMean v (fun d => z ^ (f d - r))) :
      resolutionMean w (fun d => t ^ (f d - r)) =
      resolutionMean v (fun d => t ^ (f d - r)) := by
    induction n generalizing r with
    | zero =>
      exact (residual_end w x y r t (by omega)).trans (residual_end v x y r t (by omega)).symm
    | succ n ih =>
      have hc := equal_cumulative (x:=x) (y:=y) (r:=r) hw hv hz hs he
      unfold f at he ⊢
      rw [residual_step w (fun d => d x y), residual_step v (fun d => d x y), hc] at he
      rw [residual_step w (fun d => d x y), residual_step v (fun d => d x y), hc]
      exact congrArg (fun a => (1-t) * resolutionMean v (fun d => if d x y ≤ r then 1 else 0)
          + t * a) (ih (r+1) (by omega) (mul_left_cancel₀ hz.ne' (add_left_cancel he)))
  rw [← resolution_signal, ← resolution_signal] at h ⊢
  exact aux (2*w.length + 2*v.length + 4) 0 (by omega) h

theorem explicit_history_recovery (pick : Set (X × X) → X × X) (S : Set X)
    (w v : List (Peel X)) (R : ℕ) (z : ℝ)
    (hw : (w.filter Peel.hybrid).length ≤ R) (hv : (v.filter Peel.hybrid).length ≤ R)
    (ow : orderedHistory pick S w) (ov : orderedHistory pick S v)
    (hz : 0 < z) (hs : (2 : ℝ)^R * z < 1) (h : sameSignals S z w v) :
    w = v := by
  have all (t : ℝ) : sameSignals S t w v := by
    intro x hx y hy hxy
    exact radial_extension w v x y R z hw hv hz hs (h x hx y hy hxy) t
  exact ordered_history_unique pick S w v ow ov (all _) (all _)

private theorem cumulative_span (w : List (Peel X)) (f : (X → X → ℕ) → ℕ)
    (r s : ℕ) (hrs : r ≤ s) :
    let gap := resolutionMean w (fun d => if f d ≤ s then 1 else 0) -
      resolutionMean w (fun d => if f d ≤ r then 1 else 0)
    0 ≤ gap ∧ gap ≤ 1 := by
  induction w generalizing f with
  | nil =>
    simp only [resolutionMean]
    split_ifs <;> first | omega | norm_num
  | cons t w ih =>
    have h₁ := ih (f ∘ insertDistances t false)
    have h₂ := ih (f ∘ insertDistances t true)
    simp only [Function.comp_def,resolutionMean] at h₁ h₂ ⊢
    split
    · constructor <;> linarith
    exact h₁

private theorem excursion (a b : ℕ) (ha : 0 < a) (c : ℕ → ℤ)
    (bound : ∀ i j, c i - c j < (a : ℤ) + b)
    (r : ℕ) (q p : ℤ) (eq : c r = b*q - a*p)
    (hp : 0 < p → ∃ i, (b : ℤ) ≤ c i)
    (hn : p < 0 → ∃ i, c i ≤ -(b : ℤ)) :
    (0 < q → ∃ i, (b : ℤ) ≤ c i) ∧
    (q < 0 → ∃ i, c i ≤ -(b : ℤ)) ∧ (q = 0 → p = 0) := by
  have bt : 0 ≤ (b : ℤ) := by omega
  have at' : 0 ≤ (a : ℤ) := by omega
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩
  · by_cases pos : 0 < p
    · exact hp pos
    have h1 := mul_le_mul_of_nonneg_left (show 1 ≤ q by omega) bt
    have h2 := mul_le_mul_of_nonneg_left (show p ≤ 0 by omega) at'
    exact ⟨r,by linarith⟩
  · by_cases neg : p < 0
    · exact hn neg
    have h1 := mul_le_mul_of_nonneg_left (show q ≤ -1 by omega) bt
    have h2 := mul_le_mul_of_nonneg_left (show 0 ≤ p by omega) at'
    exact ⟨r,by linarith⟩
  · rw [h,mul_zero] at eq
    rcases lt_trichotomy p 0 with h|h|h
    · obtain ⟨i,hi⟩ := hn h
      have lo := mul_le_mul_of_nonneg_left (show p ≤ -1 by omega) at'
      linarith [bound r i]
    · exact h
    · obtain ⟨i,hi⟩ := hp h
      have hi' := mul_le_mul_of_nonneg_left (show 1 ≤ p by omega) at'
      linarith [bound i r]

private theorem denominator_test (a b : ℕ) (ha : 0 < a) (hab : a < b) (hc : a.Coprime b)
    (D : ℕ → ℝ → ℝ) (c : ℕ → ℤ) (bound : ∀ i j, c i - c j < (a : ℤ) + b)
    (step : ∀ r t, D r t = (1-t) * c r + t * D (r+1) t)
    (init : D 0 (a / (b : ℝ)) = 0)
    (B : ℕ) (last : ∀ t, D B t = 0) (t : ℝ) : D 0 t = 0 := by
  let z : ℝ := a / (b : ℝ)
  have bp : 0 < (b : ℝ) := by exact_mod_cast ha.trans hab
  have zn : 1-z ≠ 0 := sub_ne_zero.mpr (ne_of_gt
    ((div_lt_one bp).mpr (by exact_mod_cast hab) : z < 1))
  have bz : (b : ℝ) * z = a := mul_div_cancel₀ _ bp.ne'
  have mult (r : ℕ) : ∃ j : ℤ, (a : ℝ)^r * D r z = b * (1-z) * j := by
    induction r with
    | zero =>
      refine ⟨0, ?_⟩
      change D 0 z = 0 at init
      simp [init]
    | succ r ih =>
      obtain ⟨j,hj⟩ := ih
      refine ⟨(b : ℤ)*j - (a : ℤ)^r * c r, ?_⟩
      push_cast
      rw [pow_succ,← bz]
      rw [step r z, ← bz] at hj
      have scaled := congrArg (fun u : ℝ => (b : ℝ) * u) hj
      linarith only [scaled]
  have back (n r : ℕ) (h : r+n=B) :
      ∃ q : ℤ, D r z = (1-z)*(b : ℝ)*q ∧
        (0 < q → ∃ i, (b : ℤ) ≤ c i) ∧
        (q < 0 → ∃ i, c i ≤ -(b : ℤ)) ∧ (q = 0 → D r t = 0) := by
    induction n generalizing r with
    | zero =>
      rw [Nat.add_zero] at h
      refine ⟨0,by simp [h,last],by omega,by omega,fun _ => ?_⟩
      exact h ▸ last t
    | succ n ih =>
      obtain ⟨p,hp,pos,neg,zt⟩ := ih (r+1) (by omega)
      have value : D r z = (1-z) * ((c r : ℝ) + a*p) := by
        rw [step r z,hp]
        have hmul := congrArg (fun u : ℝ => (1-z) * u * (p : ℝ)) bz
        linarith only [hmul]
      obtain ⟨j,hj⟩ := mult r
      rw [value] at hj
      have he : (a : ℝ)^r * ((c r : ℝ) + a*p) = b * j := by
        apply mul_left_cancel₀ zn
        linarith only [hj]
      have eq : (a : ℤ)^r * (c r + a*p) = (b : ℤ)*j := by exact_mod_cast he
      have cop : IsCoprime (b : ℤ) ((a : ℤ)^r) := by
        exact_mod_cast (hc.symm.pow_right r).isCoprime
      obtain ⟨q,hq⟩ := cop.dvd_of_dvd_mul_left (show (b : ℤ) ∣ (a : ℤ)^r * (c r + a*p)
        from ⟨j,eq⟩)
      have hq' : (c r : ℝ) + a*p = b*q := by exact_mod_cast hq
      obtain ⟨up,dn,same⟩ := excursion a b ha c bound r q p (by linarith only [hq]) pos neg
      refine ⟨q,by rw [value,hq',mul_assoc],up,dn,fun zero => ?_⟩
      have zp := same zero
      have cz : c r = 0 := by simpa [zero,zp] using hq
      rw [step r t,zt zp,cz]
      simp
  obtain ⟨q,hq,_,_,ht⟩ := back B 0 (by omega)
  change D 0 z = 0 at init
  rw [init] at hq
  have q0 : (q : ℝ) = 0 := (mul_eq_zero.mp hq.symm).resolve_left (mul_ne_zero zn bp.ne')
  exact ht (by exact_mod_cast q0)

theorem rational_extension (w v : List (Peel X)) (x y : X) (R a b : ℕ)
    (hw : (w.filter Peel.hybrid).length ≤ R) (hv : (v.filter Peel.hybrid).length ≤ R)
    (ha : 0 < a) (hab : a < b) (hc : a.Coprime b) (hb : 2^R < a+b)
    (h : pairSignal (a / (b : ℝ)) w x y = pairSignal (a / (b : ℝ)) v x y) (t : ℝ) :
    pairSignal t w x y = pairSignal t v x y := by
  let f := fun d : X → X → ℕ => d x y
  let D := fun r : ℕ => fun t : ℝ => (2 : ℝ)^R *
    (resolutionMean w (fun d => t ^ (f d - r)) - resolutionMean v (fun d => t ^ (f d - r)))
  choose m hm using fun r => cumulative_integer w f r R hw
  choose n hn using fun r => cumulative_integer v f r R hv
  let c (r : ℕ) := (m r : ℤ) - n r
  have hc' (r : ℕ) : (2 : ℝ)^R *
      (resolutionMean w (fun d => if f d ≤ r then 1 else 0) -
       resolutionMean v (fun d => if f d ≤ r then 1 else 0)) = c r := by
    rw [mul_sub,hm,hn]
    simp [c]
  have gap (i j : ℕ) : c i - c j < (a : ℤ) + b := by
    have small : (2 : ℝ)^R < a + (b : ℝ) := by exact_mod_cast hb
    have le : (c i : ℝ) - c j ≤ 2^R := by
      rw [← hc',← hc']
      have scale := fun {x : ℝ} (h : x ≤ 1) =>
        mul_le_of_le_one_right (show 0 ≤ (2:ℝ)^R by positivity) h
      rcases le_total i j with ij|ji
      · have h₁ := cumulative_span w f i j ij
        have h₂ := cumulative_span v f i j ij
        rw [← mul_sub]
        apply scale
        linarith only [h₁.1,h₂.2]
      · have h₁ := cumulative_span w f j i ji
        have h₂ := cumulative_span v f j i ji
        rw [← mul_sub]
        apply scale
        linarith only [h₁.2,h₂.1]
    exact_mod_cast lt_of_le_of_lt le small
  have step (r : ℕ) (s : ℝ) : D r s = (1-s) * c r + s * D (r+1) s := by
    unfold D
    rw [residual_step w f,residual_step v f,← hc']
    ring
  let B := 2*w.length + 2*v.length + 4
  have last (s : ℝ) : D B s = 0 := by
    unfold D f
    rw [residual_end w x y B s (by unfold B; omega),
        residual_end v x y B s (by unfold B; omega),sub_self,mul_zero]
  rw [← resolution_signal, ← resolution_signal] at h ⊢
  have init : D 0 (a / (b : ℝ)) = 0 := by
    unfold D f
    simp only [Nat.sub_zero,h,sub_self,mul_zero]
  have eq := denominator_test a b ha hab hc D c gap
    step init B last t
  exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (by positivity))

theorem rational_history_recovery (pick : Set (X × X) → X × X) (S : Set X)
    (w v : List (Peel X)) (R a b : ℕ)
    (hw : (w.filter Peel.hybrid).length ≤ R) (hv : (v.filter Peel.hybrid).length ≤ R)
    (ow : orderedHistory pick S w) (ov : orderedHistory pick S v)
    (ha : 0 < a) (hab : a < b) (hc : a.Coprime b) (hb : 2^R < a+b)
    (h : sameSignals S (a / (b : ℝ)) w v) : w = v := by
  have all (t : ℝ) : sameSignals S t w v := by
    intro x hx y hy hxy
    exact rational_extension w v x y R a b hw hv ha hab hc hb (h x hx y hy hxy) t
  exact ordered_history_unique pick S w v ow ov (all _) (all _)

theorem rational_mass_collision (N a b : ℕ) (ha : 0 < a) (hab : a < b) (h : a+b ≤ N) :
    let f := fun z : ℝ => (a : ℝ) * z^2 + (N-a-b : ℕ) * z^3 + (b : ℝ) * z^4
    let g := fun z : ℝ => (N : ℝ) * z^3
    a + (N-a-b) + b = N ∧ f (a / (b : ℝ)) = g (a / (b : ℝ)) ∧ f 2 ≠ g 2 := by
  dsimp
  have pos : 0 < (b : ℝ) := by exact_mod_cast ha.trans hab
  have less : (a : ℝ) < b := by exact_mod_cast hab
  rw [Nat.cast_sub (by omega : b ≤ N-a),Nat.cast_sub (by omega : a ≤ N)]
  refine ⟨by omega,?_,?_⟩
  · have roots (z : ℝ) : (a : ℝ) * z^2 + (N-a-b : ℝ) * z^3 + (b : ℝ) * z^4 -
        (N : ℝ) * z^3 = z^2 * (1-z) * (a - (b : ℝ)*z) := by ring
    apply sub_eq_zero.mp
    rw [roots,mul_div_cancel₀ _ pos.ne',sub_self,mul_zero]
  · intro eq
    linarith

end

end IndependentSwitching
