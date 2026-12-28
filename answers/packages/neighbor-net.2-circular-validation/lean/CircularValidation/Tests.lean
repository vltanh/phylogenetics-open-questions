module

public import CircularValidation.Errors

set_option autoImplicit false

@[expose] public section

namespace CircularValidation
noncomputable section
open Finset
open scoped Classical

variable {n : ℕ} {d o f : Distance n} {p q u v : Chord n} {x y a b c e : Fin n}
  {ε η : ℝ} {t : Quartet n} {w z : Chord n → ℝ}


/-- `lem:best` A strongest crossing exists when there are at least four taxa. -/
theorem Proof.strongest_pair_exists {n : ℕ} (hn : 4 ≤ n) (w : Chord n → ℝ) :
    ∃ p q : Chord n, strongestPair w p q := by
  let P : Chord n := (⟨0,by omega⟩,⟨2,by omega⟩)
  let Q : Chord n := (⟨1,by omega⟩,⟨3,by omega⟩)
  let S := ((chords n) ×ˢ (chords n)).filter fun a => crossing a.1 a.2
  have m (x : Chord n × Chord n) :
      x ∈ S ↔ (x.1 ∈ chords n ∧ x.2 ∈ chords n) ∧ crossing x.1 x.2 := by simp [S]
  have k : (P,Q) ∈ S := by
    apply (m _).mpr
    exact ⟨⟨chord_iff.mpr (by exact Nat.zero_lt_succ 1),
      chord_iff.mpr (by exact Nat.succ_lt_succ (Nat.zero_lt_succ 1))⟩,
      .inl ⟨Nat.zero_lt_succ _,Nat.lt_succ_self _,Nat.lt_succ_self _⟩⟩
  obtain ⟨⟨p,q⟩,e,g⟩ := S.exists_max_image (fun t => min (w t.1) (w t.2)) ⟨_,k⟩
  obtain ⟨⟨a,b⟩,c⟩ := (m _).mp e
  exact ⟨p,q,a,b,c,fun x u y v t => g (x,y) ((m _).mpr ⟨⟨u,v⟩,t⟩)⟩

/-- `thm:sound` One distance event controls all orders and quartet witnesses. -/
theorem Proof.selected_order_joint_soundness {n : ℕ} (d observed : Distance n)
    (ε : ℝ) (h : within ε observed d) (σ : Order n) (q : Quartet n) :
    ¬ reportsError ε (inOrder σ d) (inOrder σ observed) q := by
  rintro (⟨p,_,x⟩|⟨u,p,m,k⟩|⟨f,y,g⟩)
  · exact x.not_ge (Proof.coordinate_error d observed ε h σ p)
  · have v := (Proof.circular_coordinates _ u.dis).2.2.mp u p m
    linarith [abs_le.mp (Proof.coordinate_error d observed ε h σ p)]
  · have b := abs_le.mp (Proof.quartet_gap_error _ _ _ (h.reindex σ) q)
    rw [f q y] at b
    linarith

/-- `thm:level` Simultaneous calibration survives data-dependent order and quartet selection. -/
theorem Proof.selected_order_level {n : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (d : Distance n) (observed : Ω → Distance n) (σ : Ω → Order n)
    (picked : Ω → Quartet n) (ε : ℝ) (α : ENNReal)
    (hconf : μ {ω | ¬ within ε (observed ω) d} ≤ α) :
    μ {ω | reportsError ε (inOrder (σ ω) d) (inOrder (σ ω) (observed ω)) (picked ω)} ≤ α := by
  apply le_trans _ hconf
  apply MeasureTheory.measure_mono
  exact fun ω e k => Proof.selected_order_joint_soundness _ _ _ k _ _ e

/-- `thm:power` The selected crossing has power under the population minimum-weight margin. -/
theorem Proof.selected_order_power {n : ℕ} (d observed : Distance n) (ε : ℝ)
    (h : within ε observed d) (hc : circular d) (p q u v : Chord n)
    (hbest : strongestPair (coefficient observed) p q)
    (hu : u ∈ chords n) (hv : v ∈ chords n) (hx : crossing u v)
    (hmargin : 8 * ε < min (coefficient d u) (coefficient d v)) :
    4 * ε < gap observed (witness p q) := by
  obtain ⟨a,b,j,k⟩ := hbest
  have l := k u hu v hv hx
  have c := (lt_min_iff.mp hmargin)
  have z : 6 * ε < min (coefficient observed u) (coefficient observed v) :=
    lt_min (by linarith [abs_le.mp (h.coeff u)]) (by linarith [abs_le.mp (h.coeff v)])
  obtain ⟨s,t⟩ := lt_min_iff.mp (z.trans_le l)
  have x : 4*ε < min (coefficient d p) (coefficient d q) :=
    lt_min (by linarith [abs_le.mp (h.coeff p)]) (by linarith [abs_le.mp (h.coeff q)])
  have g := (Proof.crossing_quartet_lower_bound d hc p q a b j).2
  linarith [abs_le.mp (Proof.quartet_gap_error _ _ _ h (witness p q))]

end
end CircularValidation
