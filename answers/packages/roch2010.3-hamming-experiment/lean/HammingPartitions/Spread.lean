module

public import HammingPartitions.Model

/-! Failure of a Boolean restriction has a witness on at most two coordinates.
The spread condition bounds the mass of a passing word at each history. -/

@[expose] public noncomputable section

namespace HammingPartitions

open Classical

variable {m n k r : ℕ}

private lemma ev_difference (v : Coefficient k r) (x y : Word k r) (s : Fin k)
    (h : ∀ u, u ≠ s → x u = y u) :
    ev v x - ev v y = v (s, x s) - v (s, y s) := by
  unfold ev
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single s]
  · intro u _ hu
    rw [h u hu, sub_self]
  · simp

private lemma bit_rectangle {x y z u : ℝ}
    (hx : bit x) (hy : bit y) (hz : bit z) (hu : bit u)
    (h : x - y = z - u) (hxy : x ≠ y) (hxz : x ≠ z) : False := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    rcases hz with rfl | rfl <;> rcases hu with rfl | rfl <;> norm_num at *

private lemma varying_pair (v : Coefficient k r) (s t : Fin k) (hst : s ≠ t)
    (a b c d : Fin r) (hab : v (s, a) ≠ v (s, b)) (hcd : v (t, c) ≠ v (t, d))
    (w : Word k r) :
    ∃ w', outside s t w' = outside s t w ∧ ¬ bit (ev v w') := by
  let fill (i j : Fin r) : Word k r := fun u => if u = s then i else if u = t then j else w u
  have h₁ (j : Fin r) : ev v (fill a j) - ev v (fill b j) = v (s, a) - v (s, b) := by
    rw [ev_difference v _ _ s (by intro u hu; simp [fill, hu])]
    simp [fill]
  have h₂ : ev v (fill a c) - ev v (fill a d) = v (t, c) - v (t, d) := by
    rw [ev_difference v _ _ t (by intro u hu; simp [fill, hu])]
    simp [fill, hst.symm]
  by_contra h
  have hbit (i j : Fin r) : bit (ev v (fill i j)) := by
    by_contra he
    refine h ⟨fill i j, ?_, he⟩
    funext u
    by_cases hs : u = s <;> by_cases ht : u = t <;> simp [outside, fill, hs, ht]
  apply bit_rectangle (hbit a c) (hbit b c) (hbit a d) (hbit b d) ((h₁ c).trans (h₁ d).symm)
  · exact sub_ne_zero.mp ((h₁ c).symm ▸ sub_ne_zero.mpr hab)
  · exact sub_ne_zero.mp (h₂.symm ▸ sub_ne_zero.mpr hcd)

/-- An offending completion on at most two sites. Paper `lem:local`. -/
theorem local_obstruction (v : Coefficient k r) (hk : 1 ≤ k)
    (hv : ¬ ∀ w, bit (ev v w)) :
    ∃ s t : Fin k, ∀ w : Word k r, ∃ w', outside s t w' = outside s t w ∧ ¬ bit (ev v w') := by
  let varies (s : Fin k) := ∃ a b, v (s, a) ≠ v (s, b)
  by_cases hpair : ∃ s t, s ≠ t ∧ varies s ∧ varies t
  · obtain ⟨s, t, hst, ⟨a, b, hab⟩, c, d, hcd⟩ := hpair
    exact ⟨s, t, varying_pair v s t hst a b c d hab hcd⟩
  obtain ⟨s, hs⟩ : ∃ s : Fin k, ∀ u, u ≠ s → ∀ a b, v (u, a) = v (u, b) := by
    by_cases hex : ∃ s, varies s
    · obtain ⟨s, h⟩ := hex
      refine ⟨s, fun u hu a b => ?_⟩
      by_contra he
      exact hpair ⟨s, u, hu.symm, h, a, b, he⟩
    · refine ⟨⟨0, hk⟩, fun u _ a b => ?_⟩
      by_contra he
      exact hex ⟨u, a, b, he⟩
  obtain ⟨bad, hbad⟩ := not_forall.mp hv
  refine ⟨s, s, fun w => ⟨Function.update w s (bad s), ?_, ?_⟩⟩
  · funext u
    by_cases hu : u = s <;> simp [outside, hu]
  · have he : ev v (Function.update w s (bad s)) = ev v bad := by
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hu : u = s
      · simp [hu]
      · exact hs u hu _ _
    rwa [he]

lemma spread_mass_total {Ω W : Type} [Fintype Ω] [Fintype W] (p : Ω → ℝ)
    (f : Ω → W) (C : Ω → Prop) :
    ∑ w, mass p (fun x => C x ∧ f x = w) = mass p C := by
  unfold mass
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : C x <;> simp [hx]

/-- Survival of a fixed additive function. Paper `lem:local`. -/
theorem test_bound (p : Alignment n k r → ℝ) (hp : law p)
    (order : Fin m → Fin n) (γ : ℝ) (hs : spread p order γ)
    (i : Fin m) (z : Alignment m k r) (v : Coefficient k r) (hk : 1 ≤ k)
    (hv : ¬ ∀ w, bit (ev v w)) :
    mass p (fun x => history order i.val z x ∧ bit (ev v (x (order i)))) ≤
      (1 - γ) * mass p (history order i.val z) := by
  obtain ⟨s, t, hst⟩ := local_obstruction v hk hv
  let H := history order i.val z
  let F (x : Alignment n k r) := outside s t (x (order i))
  let B (x : Alignment n k r) := bit (ev v (x (order i)))
  have hfail : γ * mass p H ≤ mass p (fun x => H x ∧ ¬ B x) := by
    rw [← spread_mass_total p F H, ← spread_mass_total p F (fun x => H x ∧ ¬ B x),
      Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    by_cases hb : ∃ w, outside s t w = b
    · obtain ⟨w, rfl⟩ := hb
      obtain ⟨w', he, hw'⟩ := hst w
      have lower := hs i z s t w'
      rw [he] at lower
      refine lower.trans (Finset.sum_le_sum fun x _ => ?_)
      by_cases hx : H x ∧ x (order i) = w'
      · have hb' : ¬ B x := by simpa only [B, hx.2] using hw'
        have hf : F x = outside s t w := by simpa only [F, hx.2] using he
        rw [ite_eq_left hx, ite_eq_left (And.intro (And.intro hx.1 hb') hf)]
      · rw [ite_eq_right hx]
        split <;> [exact hp.1 x; exact le_rfl]
    · have hf (x) : F x ≠ b := fun e => hb ⟨x (order i), e⟩
      simp [mass, hf]
  have hsplit : mass p (fun x => H x ∧ B x) + mass p (fun x => H x ∧ ¬ B x) = mass p H := by
    unfold mass
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : B x <;> simp [h]
  change mass p (fun x => H x ∧ B x) ≤ (1 - γ) * mass p H
  linarith only [hfail, hsplit]

end HammingPartitions
