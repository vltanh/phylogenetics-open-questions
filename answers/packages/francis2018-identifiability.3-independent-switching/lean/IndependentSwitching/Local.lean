module

public import IndependentSwitching.Tripod
public import IndependentSwitching.LocalDefs

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace IndependentSwitching

variable {X : Type*} [DecidableEq X]

theorem distance_minimum (w : List (Peel X)) (s : Bits (hybridCount w)) (x y : X) :
    2 ≤ resolutionDistance w s x y := by
  induction w generalizing x y with
  | nil => norm_num [resolutionDistance]
  | cons t w ih =>
    rcases t with ⟨u,v,_|_⟩
    · simp only [resolutionDistance,insertDistances,Bool.false_eq_true,ite_false]
      have h := ih s x y
      have h₁ := ih s u y
      have h₂ := ih s x u
      split_ifs <;> omega
    · simp only [resolutionDistance,insertDistances,ite_true]
      have h := ih s.2 x y
      have h₁ := ih s.2 u y
      have h₂ := ih s.2 x u
      split_ifs <;> omega

theorem ordinary_fixed (w : List (Peel X)) (s t : Bits (hybridCount w)) (x y : X)
    (h : resolutionDistance w s x y = 2) : resolutionDistance w t x y = 2 := by
  induction w generalizing x y with
  | nil => norm_num [resolutionDistance] at h
  | cons z w ih =>
    rcases z with ⟨u,v,_|_⟩
    · simp only [resolutionDistance,insertDistances,Bool.false_eq_true,ite_false] at h ⊢
      have h₀ := distance_minimum w s x y
      have h₁ := distance_minimum w s u y
      have h₂ := distance_minimum w s x u
      split_ifs at h ⊢ <;> first | omega | exact ih s t x y h
    · simp only [resolutionDistance,insertDistances,ite_true] at h ⊢
      have h₀ := distance_minimum w s.2 x y
      have h₁ := distance_minimum w s.2 u y
      have h₂ := distance_minimum w s.2 x u
      split_ifs at h ⊢ <;> first | omega | exact ih s.2 t.2 x y h

theorem head_profile (S : Set X) (w : List (Peel X)) (pick : Set (X × X) → X × X)
    (hw : w ≠ []) (ho : orderedHistory pick S w) :
    ∃ (i : ActivePair S) (b : Bits (hybridCount w)),
      lengthProfile S w i b = 2 ∨
      (lengthProfile S w i b = 3 ∧ ∃ b', 3 < lengthProfile S w i b') := by
  cases w with
  | nil => contradiction
  | cons t w =>
    rcases t with ⟨u,v,_|_⟩ <;> rw [orderedHistory] at ho
    · refine ⟨⟨(u,v),ho.1,ho.2.1,ho.2.2.1⟩,zeroBits _,.inl ?_⟩
      simp [lengthProfile,resolutionDistance,insertDistances]
    · let b := zeroBits (hybridCount w)
      refine ⟨⟨(u,v),ho.1,ho.2.1,ho.2.2.1⟩,(false,b),.inr ⟨?_,(true,b),?_⟩⟩
      · simp [lengthProfile,resolutionDistance,insertDistances]
      · have h := distance_minimum w b u v
        simp [lengthProfile,resolutionDistance,insertDistances]
        omega

variable [Fintype X] {A : Type*} [Fintype A] [DecidableEq A]
    {S : Set X} {a : A}

theorem conditioned_upper (hk : 1 < Fintype.card A) (C : Channel S a) (μ : Mutation A)
    (p : Switches C.r) (x : Persistent p → Bool) (i : ActivePair S)
    (n : ℕ) (h : ∀ b, n ≤ distance C b i) :
    pairScore a i (conditioned C μ p x) ≤ fidelity μ ^ n := by
  rw [conditioned_score hk]
  exact (uniformMean_le _ (fun _ => fidelity μ ^ n) (fun _ =>
    (pow_right_strictAnti₀ (fidelity_pos μ) (fidelity_lt (by omega) μ)).antitone (h _))).trans_eq
      (uniformMean_const _)

theorem comparable_fidelity (hk : 1 < Fintype.card A) (C B : Channel S a)
    (μ ν : Mutation A) (p : Switches B.r) (pick : Set (X × X) → X × X)
    (hw : C.history ≠ []) (ho : orderedHistory pick S C.history)
    (e : (Fin C.r → Bool) ≃ (Persistent p → Bool))
    (he : ∀ b, (C.emission μ b).mass = conditioned B ν p (e b)) :
    fidelity μ ≤ fidelity ν := by
  by_contra! hx
  have hm (i : ActivePair S) (b : Fin C.r → Bool) :
      fidelity μ ^ distance C b i = pairScore a i (conditioned B ν p (e b)) := by
    rw [← channel_score hk,he]
  have hs (i : ActivePair S) (b : Fin C.r → Bool)
      (h : ∀ t, distance C b i ≤ distance B t i) : False := by
    have hpos : 0 < distance C b i := resolution_positive _ _ _ _
    have hl := pow_lt_pow_left₀ hx (fidelity_pos ν).le hpos.ne'
    have hu := conditioned_upper hk B ν p (e b) i (distance C b i) h
    exact hl.not_ge ((hm i b).trans_le hu)
  obtain ⟨i,s,h⟩ := head_profile S C.history pick hw ho
  obtain ⟨b,rfl⟩ := C.labels.surjective s
  change distance C b i = 2 ∨ (distance C b i = 3 ∧ ∃ b', 3 < lengthProfile S C.history i b') at h
  rcases h with h₂|⟨h₃,s',h'⟩
  · exact hs i b (fun _ => h₂.trans_le (distance_minimum _ _ _ _))
  obtain ⟨b',rfl⟩ := C.labels.surjective s'
  by_cases h₂ : ∃ t, distance B t i = 2
  · obtain ⟨t,ht⟩ := h₂
    have hc (v : Fin B.r → Bool) : distance B v i = 2 :=
      ordinary_fixed B.history (B.labels t) (B.labels v) i.val.1 i.val.2 ht
    have eq (u : Fin C.r → Bool) : fidelity μ ^ distance C u i = fidelity ν ^ 2 := by
      rw [hm,conditioned_score hk]
      simp only [hc, uniformMean_const]
    have hlt : distance C b i < distance C b' i := h₃.trans_lt h'
    exact ((pow_right_strictAnti₀ (fidelity_pos μ) (fidelity_lt (by omega) μ)) hlt).ne
      ((eq b').trans (eq b).symm)
  apply hs i b
  intro t
  have hmin : 2 ≤ distance B t i := distance_minimum _ _ _ _
  have hne : distance B t i ≠ 2 := fun h => h₂ ⟨t,h⟩
  omega

theorem short_interval {z : ℝ} (hz : 0 < z) (hz' : z < 1) {n d : ℕ}
    (hd : 0 < d) (hd' : d ≤ 2) :
    z^(n+1) < (z^(n+d)+z^n)/2 ∧ (z^(n+d)+z^n)/2 < z^n := by
  have hl : z^2 ≤ z^d := (pow_right_strictAnti₀ hz hz').antitone hd'
  have hu : z^d < 1 := pow_lt_one₀ hz.le hz' hd.ne'
  have hm : 0 < (1-z)^2 := by have : 0 < 1-z := sub_pos.mpr hz'; positivity
  have hp : 0 < z^n := pow_pos hz n
  rw [pow_succ, pow_add]
  constructor
  · linarith [mul_lt_mul_of_pos_left (show 2*z < z^d + 1 by linarith) hp]
  · linarith [mul_lt_mul_of_pos_left hu hp]

theorem swing_interval (hk : 1 < Fintype.card A) (B : Channel S a)
    (ν : Mutation A) (p : Switches B.r) (hs : shortSwing B p) :
    ∃ (x : Persistent p → Bool) (i : ActivePair S) (n : ℕ),
      fidelity ν ^ (n+1) < pairScore a i (conditioned B ν p x) ∧
        pairScore a i (conditioned B ν p x) < fidelity ν ^ n := by
  obtain ⟨x,i,k,n,d,hd,hd',h⟩ := hs
  refine ⟨x,i,n,?_⟩
  have he (y : Fresh p → Bool) :
      fidelity ν ^ distance B (joinBits p x y) i =
        if y k then fidelity ν ^ (n+d) else fidelity ν ^ n := by
    rw [show distance _ _ _ = _ from h y]
    split <;> rfl
  simp only [conditioned_score hk,he,uniformMean_bit]
  exact short_interval (fidelity_pos ν) (fidelity_lt (by omega) ν) hd hd'

theorem uniformMean_bit_eq {I : Type*} [Fintype I] [DecidableEq I] (i : I) (o : Bool) (r s : ℝ) :
    uniformMean (fun t : I → Bool => if t i = o then r else s) = (r+s)/2 := by
  cases o
  · have h (t : I → Bool) : (if t i = false then r else s) = if t i then s else r := by
      cases t i <;> simp
    simp only [h,uniformMean_bit,add_comm s r]
  · exact uniformMean_bit i r s

theorem peel_scores (hk : 1 < Fintype.card A) (B : Channel S a) (ν : Mutation A)
    (p : Switches B.r) (hp : localPeel B p) :
    ∃ (x : Persistent p → Bool) (i : ActivePair S),
      pairScore a i (conditioned B ν p x) = fidelity ν ^ 2 ∨
      ∃ j : ActivePair S,
        fidelity ν * pairScore a j (conditioned B ν p x) ≤ pairScore a i (conditioned B ν p x) ∧
        pairScore a i (conditioned B ν p x) < pairScore a j (conditioned B ν p x) := by
  obtain ⟨x,i,h⟩ := hp
  refine ⟨x,i,?_⟩
  have hz := fidelity_pos ν
  have hz' := fidelity_lt (by omega) ν
  have hpow := pow_right_strictAnti₀ hz hz'
  have hv (j : ActivePair S) : pairScore a j (conditioned B ν p x) =
      uniformMean (fun y => fidelity ν ^ conditionalDistance B p x j y) :=
    conditioned_score hk B ν p x j
  rcases h with h|⟨j,hl,y,hy⟩|⟨j,k,o,n,hn⟩
  · left
    simp only [hv,h,uniformMean_const]
  · right
    refine ⟨j,?_⟩
    rw [hv,hv,← uniformMean_mul]
    constructor
    · apply uniformMean_le
      intro t
      rw [mul_comm, ← pow_succ]
      exact hpow.antitone (hl t).2
    · exact uniformMean_lt _ _ (fun t => hpow.antitone (hl t).1) ⟨y,hpow hy⟩
  · right
    refine ⟨j,?_⟩
    have he (t : Fresh p → Bool) :
        fidelity ν ^ conditionalDistance B p x j t =
          if t k = o then fidelity ν ^ (n+2) else fidelity ν ^ n := by
      rw [(hn t).2]
      split <;> rfl
    have hf (t : Fresh p → Bool) := (hn t).1
    simp only [hv,hf,he,uniformMean_const,uniformMean_bit_eq]
    have hgap := short_interval hz hz' (n := n) (d := 2) (by decide) le_rfl
    exact ⟨by rw [pow_succ,mul_comm (fidelity ν)]; exact (mul_lt_mul_of_pos_right hgap.2 hz).le,
      hgap.1⟩

/-- `lem:local` A short swing and a local peel prevent every matching with pure rows. -/
theorem local_obstruction (hk : 1 < Fintype.card A) (C B : Channel S a)
    (μ ν : Mutation A) (p : Switches B.r) (pick : Set (X × X) → X × X)
    (hw : C.history ≠ []) (ho : orderedHistory pick S C.history)
    (hs : shortSwing B p) (hp : localPeel B p)
    (e : (Fin C.r → Bool) ≃ (Persistent p → Bool))
    (he : ∀ b, (C.emission μ b).mass = conditioned B ν p (e b)) :
    False := by
  have hz := fidelity_pos μ
  have hz' := fidelity_lt (by omega) μ
  have hpow := pow_right_strictAnti₀ hz hz'
  have hle := comparable_fidelity hk C B μ ν p pick hw ho e he
  have hlt : fidelity μ < fidelity ν := by
    apply hle.lt_of_ne
    intro heq
    obtain ⟨x,i,n,hl,hu⟩ := swing_interval hk B ν p hs
    obtain ⟨b,rfl⟩ := e.surjective x
    rw [← he,channel_score hk,← heq] at hl hu
    have hgt : n < distance C b i := lt_of_not_ge (fun h => hu.not_ge (hpow.antitone h))
    have hlt : distance C b i < n+1 := lt_of_not_ge (fun h => hl.not_ge (hpow.antitone h))
    omega
  obtain ⟨x,i,h⟩ := peel_scores hk B ν p hp
  obtain ⟨b,rfl⟩ := e.surjective x
  simp only [← he b,channel_score hk] at h
  rcases h with h|⟨j,h₁,h₂⟩
  · have hd : 2 ≤ distance C b i := distance_minimum _ _ _ _
    exact (pow_lt_pow_left₀ hlt hz.le (show (2:ℕ) ≠ 0 by decide)).not_ge
      (h.symm.trans_le (hpow.antitone hd))
  · have hgt : distance C b j < distance C b i := lt_of_not_ge (fun h => h₂.not_ge (hpow.antitone h))
    have hle' := hpow.antitone (show distance C b j + 1 ≤ distance C b i from hgt)
    rw [pow_succ,mul_comm] at hle'
    exact (mul_lt_mul_of_pos_right hlt (pow_pos hz _)).not_ge (h₁.trans hle')

end IndependentSwitching
