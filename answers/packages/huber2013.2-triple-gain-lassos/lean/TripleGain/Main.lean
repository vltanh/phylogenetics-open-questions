import TripleGain.Defs

namespace TripleGain

variable {V E : Type*} {S : System V E}

/-- Every homogeneous solution propagates along the actual forest observations. -/
theorem kernel_propagates (F : Forest S) (z : V → ℝ) (hz : S.Kernel z) :
    ∀ v, z v = F.scale v * z (F.root v) := by
  have aux : ∀ n : ℕ, ∀ v : V, F.depth v = n →
      z v = F.scale v * z (F.root v) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro v hv
      by_cases hr : v = F.root v
      · have hs : F.scale v = 1 := by
          simpa only [← hr] using F.root_scale v
        rw [hs, one_mul, ← hr]
      · have hp : z (F.parent v) =
            F.scale (F.parent v) * z (F.root v) := by
          have hd : F.depth (F.parent v) < n := by
            simpa only [hv] using F.depth_parent v hr
          simpa only [F.root_parent v] using
            ih (F.depth (F.parent v)) hd (F.parent v) rfl
        obtain ⟨e, he, hs⟩ := F.parent_step v hr
        have hez := hz e
        unfold System.eval at hs hez
        rcases he with ⟨hl, hu⟩ | ⟨hl, hu⟩
        · rw [hl, hu] at hs hez
          rw [hp] at hez
          have hscaled := congrArg (fun a : ℝ => a * z (F.root v)) hs
          nlinarith only [hez, hscaled]
        · rw [hl, hu] at hs hez
          rw [hp] at hez
          have hscaled := congrArg (fun a : ℝ => a * z (F.root v)) hs
          have heq : S.factor e *
              (z v - F.scale v * z (F.root v)) = 0 := by
            nlinarith only [hez, hscaled]
          exact sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left
            (S.factor_ne_zero e))
  intro v
  exact aux (F.depth v) v rfl

/-- Substitution into any observation leaves precisely one root residual. -/
theorem eval_lift (F : Forest S) (t : V → ℝ) (e : E) :
    S.eval (F.lift t) e = F.residual e * t (F.root (S.lower e)) := by
  unfold Forest.residual System.eval Forest.lift
  rw [← F.edge_root e]
  ring

theorem lift_kernel_iff (F : Forest S) (t : V → ℝ) :
    S.Kernel (F.lift t) ↔ F.RootAdmissible t := by
  unfold System.Kernel Forest.RootAdmissible
  simp only [eval_lift]

/-- Complete kernel description, not only a sufficient certificate. -/
theorem kernel_iff (F : Forest S) (z : V → ℝ) :
    S.Kernel z ↔
      (∀ v, z v = F.scale v * z (F.root v)) ∧ F.RootAdmissible z := by
  constructor
  · intro hz
    have hp := kernel_propagates F z hz
    refine ⟨hp, ?_⟩
    have hfun : F.lift z = z := by
      funext v
      exact (hp v).symm
    exact (lift_kernel_iff F z).mp (by simpa only [hfun] using hz)
  · rintro ⟨hp, hr⟩
    have hfun : F.lift z = z := by
      funext v
      exact (hp v).symm
    simpa only [hfun] using (lift_kernel_iff F z).mpr hr

theorem lift_at_root (F : Forest S) (t : V → ℝ) (v : V) :
    F.lift t (F.root v) = t (F.root v) := by
  simp only [Forest.lift, F.root_scale, F.root_fixed, one_mul]

/-- Exact injectivity test for general nonzero two-term coefficients. -/
theorem injective_iff_anchored (F : Forest S) :
    Function.Injective S.eval ↔ F.Anchored := by
  constructor
  · intro hinj r hr
    classical
    by_contra hnone
    have hz : ∀ e, F.root (S.lower e) = r → F.residual e = 0 := by
      intro e he
      by_contra hne
      exact hnone ⟨e, he, hne⟩
    let t : V → ℝ := fun v => if v = r then 1 else 0
    have ht : F.RootAdmissible t := by
      intro e
      by_cases he : F.root (S.lower e) = r
      · simp only [t, he, if_pos rfl, mul_one, hz e he]
      · simp only [t, if_neg he, mul_zero]
    have hk := (lift_kernel_iff F t).mpr ht
    have heq : S.eval (F.lift t) = S.eval (fun _ => 0) := by
      funext e
      simpa only [System.eval, mul_zero, add_zero] using hk e
    have hfun := hinj heq
    have hv := congrFun hfun r
    have hs : F.scale r = 1 := by simpa only [hr] using F.root_scale r
    norm_num [Forest.lift, t, hr, hs] at hv
  · intro ha x y hxy
    let z : V → ℝ := fun v => x v - y v
    have hz : S.Kernel z := by
      intro e
      have he := congrFun hxy e
      dsimp only [System.eval] at he ⊢
      dsimp only [z]
      nlinarith only [he]
    obtain ⟨hp, ht⟩ := (kernel_iff F z).mp hz
    have hroot : ∀ v, z (F.root v) = 0 := by
      intro v
      obtain ⟨e, he, hn⟩ := ha (F.root v) (F.root_fixed v)
      have hx := ht e
      rw [he] at hx
      exact (mul_eq_zero.mp hx).resolve_left hn
    funext v
    have hv := hp v
    rw [hroot v, mul_zero] at hv
    exact sub_eq_zero.mp hv

/-- All solutions of a consistent data table are the particular solution plus
    exactly the allowed root parameters. -/
theorem equal_observations_iff (F : Forest S) (h h₀ : V → ℝ) :
    S.eval h = S.eval h₀ ↔
      ∃ t : V → ℝ, F.RootAdmissible t ∧
        ∀ v, h v = h₀ v + F.scale v * t (F.root v) := by
  constructor
  · intro heq
    let z : V → ℝ := fun v => h v - h₀ v
    have hz : S.Kernel z := by
      intro e
      have hval := congrFun heq e
      dsimp only [System.eval] at hval ⊢
      dsimp only [z]
      nlinarith only [hval]
    obtain ⟨hp, ht⟩ := (kernel_iff F z).mp hz
    refine ⟨z, ht, ?_⟩
    intro v
    have hv := hp v
    dsimp only [z] at hv ⊢
    linarith only [hv]
  · rintro ⟨t, ht, hp⟩
    have hk := (lift_kernel_iff F t).mpr ht
    funext e
    have he := hk e
    unfold System.eval Forest.lift at he
    unfold System.eval
    rw [hp (S.lower e), hp (S.upper e)]
    nlinarith only [he]

end TripleGain
