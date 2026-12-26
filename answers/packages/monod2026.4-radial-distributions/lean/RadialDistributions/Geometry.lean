import RadialDistributions.Defs

noncomputable section
open scoped BigOperators

namespace RadialDistributions

variable {E : Type*} [Fintype E] [Nonempty E]

theorem difference_le_spread (x : E → ℝ) (a b : E) : x a - x b ≤ spread x := by
  have ha := Finset.le_sup' x (Finset.mem_univ a)
  have hb := Finset.inf'_le x (Finset.mem_univ b)
  unfold spread
  linarith

theorem spread_le_of_bounds (x : E → ℝ) (lo hi : ℝ)
    (hlo : ∀ e, lo ≤ x e) (hhi : ∀ e, x e ≤ hi) : spread x ≤ hi - lo := by
  have ha := Finset.sup'_le Finset.univ_nonempty x (fun e _ => hhi e)
  have hb := Finset.le_inf' Finset.univ_nonempty x (fun e _ => hlo e)
  unfold spread
  linarith

theorem spread_eq_of_bounds (x : E → ℝ) (a b : E)
    (hlo : ∀ e, x b ≤ x e) (hhi : ∀ e, x e ≤ x a) :
    spread x = x a - x b := by
  exact le_antisymm (spread_le_of_bounds x (x b) (x a) hlo hhi)
    (difference_le_spread x a b)

theorem spread_comp_surjective {F : Type*} [Fintype F] [Nonempty F]
    (r : E → F) (hr : Function.Surjective r) (h : F → ℝ) :
    spread (h ∘ r) = spread h := by
  classical
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty h
  obtain ⟨b, _, hb⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty h
  obtain ⟨ea, hea⟩ := hr a
  obtain ⟨eb, heb⟩ := hr b
  have heq : spread (h ∘ r) = h a - h b := by
    rw [spread_eq_of_bounds (h ∘ r) ea eb]
    · simp [hea, heb]
    · intro e
      simp only [Function.comp_apply, heb]
      rw [← hb]
      exact Finset.inf'_le h (Finset.mem_univ _)
    · intro e
      simp only [Function.comp_apply, hea]
      rw [← ha]
      exact Finset.le_sup' h (Finset.mem_univ _)
  simpa [spread, ha, hb] using heq

theorem within_cone_distance {k : ℕ} [NeZero k]
    (r : E → Fin k) (hr : Function.Surjective r) (h g : Fin k → ℝ) :
    tropicalDistance (embed r h) (embed r g) = spread (fun i => h i - g i) := by
  exact spread_comp_surjective r hr (fun i => h i - g i)

theorem star_radius {d : ℕ} (r : E → Fin (d + 1))
    (hr : Function.Surjective r) (h : Fin (d + 1) → ℝ)
    (hmono : Monotone h) (hzero : h 0 = 0) :
    tropicalDistance (embed r h) (fun _ => 0) = h (Fin.last d) := by
  have hdist := within_cone_distance r hr h (fun _ => 0)
  simp only [sub_zero] at hdist
  change tropicalDistance (embed r h) (embed r (fun _ => 0)) = h (Fin.last d)
  rw [hdist, spread_eq_of_bounds h (Fin.last d) 0]
  · simp [hzero]
  · intro i
    exact hmono (Fin.zero_le i)
  · intro i
    exact hmono (Fin.le_last i)

theorem nearby_preserves_order {k : ℕ} (r : E → Fin k) (h : Fin k → ℝ)
    (v : E → ℝ) (δ : ℝ) (hsep : Separated h δ)
    (hnear : tropicalDistance (embed r h) v < δ)
    (e f : E) (hef : r e < r f) : v e < v f := by
  have hs := hsep (r e) (r f) hef
  have hd := difference_le_spread (fun i => embed r h i - v i) f e
  change (h (r f) - v f) - (h (r e) - v e) ≤
    tropicalDistance (embed r h) v at hd
  linarith

/-- A nearby point with at most the same number of ordered levels cannot split any level.
No tree-specific topological hypothesis is hidden in this statement. -/
theorem nearby_rank_rigidity {k : ℕ} (r s : E → Fin k)
    (hr : Function.Surjective r) (h g : Fin k → ℝ)
    (hg : Monotone g) (δ : ℝ) (hsep : Separated h δ)
    (hnear : tropicalDistance (embed r h) (embed s g) < δ) : r = s := by
  classical
  choose representative hrep using hr
  have hstrict : StrictMono (fun i => s (representative i)) := by
    intro i j hij
    have hv := nearby_preserves_order r h (embed s g) δ hsep hnear
      (representative i) (representative j) (by simpa [hrep] using hij)
    by_contra hn
    have hm := hg (le_of_not_gt hn)
    exact (not_le_of_gt hv) hm
  have hsr (i : Fin k) : s (representative i) = i := hstrict.apply_eq
  funext e
  apply le_antisymm
  · by_contra hn
    have hlt : s e < r e := lt_of_not_ge hn
    have hv := nearby_preserves_order r h (embed s g) δ hsep hnear
      (representative (s e)) e (by simpa [hrep] using hlt)
    simpa [embed, hsr] using hv
  · by_contra hn
    have hlt : r e < s e := lt_of_not_ge hn
    have hv := nearby_preserves_order r h (embed s g) δ hsep hnear
      e (representative (s e)) (by simpa [hrep] using hlt)
    simpa [embed, hsr] using hv

theorem anchored_difference (x y : E → ℝ) :
    (fun a => anchored x a - anchored y a) = anchored (fun i => x i - y i) := by
  funext a
  cases a <;> simp [anchored]

theorem anchored_distance (x y : E → ℝ) :
    tropicalDistance (anchored x) (anchored y) = variation (fun i => x i - y i) := by
  unfold tropicalDistance variation
  rw [anchored_difference]

theorem normalized_coordinate_bound (u v : E → ℝ)
    (eu ev : E) (hu : u eu = 0) (hv : v ev = 0)
    (hu_nonpos : ∀ e, u e ≤ 0) (hv_nonpos : ∀ e, v e ≤ 0)
    (r : ℝ) (hd : tropicalDistance u v ≤ r) :
    ∀ e, -r ≤ u e - v e ∧ u e - v e ≤ r := by
  intro e
  have h1 := difference_le_spread (fun i => u i - v i) e ev
  have h2 := difference_le_spread (fun i => u i - v i) eu e
  change (u e - v e) - (u ev - v ev) ≤ tropicalDistance u v at h1
  change (u eu - v eu) - (u e - v e) ≤ tropicalDistance u v at h2
  rw [hv] at h1
  rw [hu] at h2
  constructor <;> linarith [hu_nonpos ev, hv_nonpos eu]

end RadialDistributions
