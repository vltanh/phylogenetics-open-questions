module

public import JointAncestry.Laws
public import JointAncestry.ScheduleDefs

@[expose] public section
noncomputable section
open scoped Classical
namespace JointAncestry

theorem surviving {S : Type*} [Fintype S] (V : Set S) (M : S → S → ℝ)
    (h : founder V M) (q : ℝ) (t : List (Law (Routing S)))
    (hk : ∀ r ∈ t, keeps V r) (x : S) (hx : x ∈ V) : moments q M t x x = 1 := by
  induction t generalizing x with
  | nil => simp [moments,h x hx x hx]
  | cons r t ih =>
    simp only [moments,update,attenuation,ite_true,one_mul]
    apply Eq.trans _ (avg_const r 1)
    apply avg_eq
    intro u hu
    obtain ⟨z,hz,e⟩ := hk r (by simp) u hu x hx
    rw [e,extendPair]
    exact ih (fun s hs => hk s (List.mem_cons_of_mem _ hs)) z hz

theorem waiting_moment {S : Type*} [Fintype S] (V : Set S) (M : S → S → ℝ)
    (h : founder V M) (q ρ : ℝ) (t : List (Law (Routing S)))
    (hk : ∀ r ∈ t, keeps V r) (x y : S) (hx : x ∈ V) (hy : y ∈ V)
    (d : ℕ) (hs : schedule ρ t x y d) :
    moments q M t x y = reference q ρ t.length d := by
  induction t generalizing x y d with
  | nil =>
    have hxy : x ≠ y := hs
    simp [moments,h x hx y hy,hxy,reference]
  | cons r t ih =>
    obtain ⟨hxy,hh,hu⟩ := hs
    have ht : ∀ s ∈ t, keeps V s := fun s hs => hk s (List.mem_cons_of_mem _ hs)
    let C := reference q ρ t.length (d-1)
    have aux : avg r (fun u => extendPair (moments q M t) (u x) (u y)) =
        avg r (fun u => (1-C) * hit x y u + C) := by
      apply avg_eq
      intro u hp
      obtain ⟨a,ha,ea⟩ := hk r (by simp) u hp x hx
      obtain ⟨b,hb,eb⟩ := hk r (by simp) u hp y hy
      unfold hit
      rw [ea,eb,extendPair]
      by_cases hab : a = b
      · subst b
        simp [surviving V M h q t ht a ha]
      · simp [hab,ih ht a b ha hb (d-1) (hu u hp a b ea eb hab),C]
    simp only [moments,update,attenuation,hxy,ite_false,aux,avg_affine,hh,
      List.length_cons,reference]
    dsimp [C]
    ring

theorem reference_bounds (q ρ : ℝ) (h : 0 ≤ q) (hu : q ≤ 1)
    (hr : 0 ≤ ρ) (hr' : ρ ≤ 1) (n d : ℕ) :
    0 ≤ reference q ρ n d ∧ reference q ρ n d ≤ q := by
  induction n generalizing d with
  | zero => exact ⟨le_rfl,h⟩
  | succ n ih =>
    obtain ⟨a,b⟩ := ih (d-1)
    have hw : 0 ≤ waitProb ρ d ∧ waitProb ρ d ≤ 1 := by
      unfold waitProb
      split <;> constructor <;> linarith
    rw [reference]
    refine ⟨mul_nonneg h (add_nonneg hw.1 (mul_nonneg (sub_nonneg.mpr hw.2) a)),?_⟩
    apply mul_le_of_le_one_right h
    linarith [mul_le_of_le_one_right (sub_nonneg.mpr hw.2) (b.trans hu)]

theorem reference_gap (q ρ : ℝ) (h : 0 ≤ q) (hu : q ≤ 1)
    (hr : 0 ≤ ρ) (hr' : ρ ≤ 1) (n d e : ℕ) (hd : d < n) (he : d < e) :
    q^(d+1)*ρ*(1-q) ≤ reference q ρ n d - reference q ρ n e := by
  induction n generalizing d e with
  | zero => omega
  | succ n ih =>
    cases e with
    | zero => omega
    | succ e =>
      cases d with
      | zero =>
        have ht := reference_bounds q ρ h hu hr hr' n 0
        have hi : reference q ρ n e ≤ reference q ρ n 0 := by
          by_cases hn : n = 0
          · simp [hn,reference]
          by_cases he' : e = 0
          · simp [he']
          have := ih 0 e (by omega) (by omega)
          exact sub_nonneg.mp (le_trans
            (mul_nonneg (mul_nonneg (pow_nonneg h _) hr) (sub_nonneg.mpr hu)) this)
        simp [reference,waitProb]
        nlinarith [mul_nonneg h (sub_nonneg.mpr hi),
          mul_nonneg (mul_nonneg h hr) (sub_nonneg.mpr ht.2)]
      | succ d =>
        have hh := mul_le_mul_of_nonneg_left (ih d e (by omega) (by omega)) h
        simp [reference,waitProb,pow_succ]
        linarith [show q*(q^(d+1)*ρ*(1-q)) = q^d*q*q*ρ*(1-q) by ring]


end JointAncestry
end
