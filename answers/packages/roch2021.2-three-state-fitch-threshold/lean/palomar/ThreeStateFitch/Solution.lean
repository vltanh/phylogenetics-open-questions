import ThreeStateFitch.Strengthened


namespace ThreeStateFitchChallenge
open ThreeStateFitch ThreeStateFitch.Tube
noncomputable section

/-- Proposition 2: literal set operation. -/
theorem fitch_is_literal (a b : StateSet) :
    elements (fitch a b) =
      if (elements a ∩ elements b).Nonempty then elements a ∩ elements b
      else elements a ∪ elements b := by
  exact ThreeStateFitch.fitch_is_literal a b

/-- Proposition 2: exact finite-law recurrence. -/
theorem merge_reduction (θ : ℝ) (m : Message) :
    mergeLaw θ (symmetricLaw m) = symmetricLaw (next θ m) := by
  exact ThreeStateFitch.merge_reduction θ m

/-- Proposition 2: complete exact-leaf experiment. -/
theorem treeLaw_eq (θ : ℝ) (n : ℕ) :
    treeLaw θ n = symmetricLaw (trajectory θ n) := by
  exact ThreeStateFitch.treeLaw_eq θ n

/-- Proposition 2: uniform-tie accuracy. -/
theorem accuracy_formula {m : Message} (hn : 3*x m+3*y m+z m=1) :
    accuracy (symmetricLaw m) = 1/3+(2*d m+e m)/3 := by
  exact ThreeStateFitch.accuracy_formula hn

/-- Lemma 3: exact-leaf initial region. -/
theorem initial_good : good initial := by
  exact ThreeStateFitch.initial_good

/-- Lemma 3: invariant region. -/
theorem good_next {θ : ℝ} {m : Message}
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (hm : good m) : good (next θ m) := by
  exact ThreeStateFitch.good_next hθ hθ' hm

/-- Lemma 3: all complete-tree depths. -/
theorem trajectory_good {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (n : ℕ) :
    good (trajectory θ n) := by
  exact ThreeStateFitch.trajectory_good hθ hθ' n

/-- Lemma 3: global signal lower bound. -/
theorem signal_next_lower {θ w : ℝ} {m : Message}
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (hw : 0 ≤ w) (hw' : w ≤ 1) (hm : good m) :
    θ/12*signal w m ≤ signal w (next θ m) := by
  exact ThreeStateFitch.signal_next_lower hθ hθ' hw hw' hm

/-- Definition of constants and Proposition 4. -/
theorem equilibriumData_exists : ∃ r w, equilibriumData r w := by
  exact ThreeStateFitch.equilibriumData_exists

/-- Proposition 4: algebraic blind equilibrium. -/
theorem equilibrium_fixed {r : ℝ} (hr : 29/50 ≤ r) (hr' : r ≤ 7/12)
    (hroot : cubic r=0) (θ : ℝ) : next θ (equilibrium r)=equilibrium r := by
  exact ThreeStateFitch.equilibrium_fixed hr hr' hroot θ

/-- Proposition 4: positive weighted multiplier. -/
theorem perron_identities {r w : ℝ} (h : equilibriumData r w) :
    let s := equilibrium r
    let k := multiplier r w
    2*(x s+2*y s+z s)+w*(2*x s)=k ∧
    2*(x s+y s)+w*(2*(y s+z s))=k*w ∧ 1<k ∧ k≤2 := by
  exact ThreeStateFitch.perron_identities h

/-- Lemma 5: neutral entry after one step. -/
theorem neutral_entry {θ : ℝ} {m : Message}
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (hm : good m)
    (hd : d m=0) (he : e m=0) : 1/3 ≤ ratio (next θ m) := by
  exact ThreeStateFitch.neutral_entry hθ hθ' hm hd he

/-- Lemma 5: uniform blind attraction. -/
theorem blind_uniform_bound {r θ : ℝ}
    (hr : 29/50 ≤ r) (hr' : r ≤ 7/12) (hroot : cubic r=0)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) {m : Message} (hm : good m) (n : ℕ) :
    baseDistance r (iterate θ (n+1) (blind m)) ≤ 200*(99/100:ℝ)^n := by
  exact ThreeStateFitch.blind_uniform_bound hr hr' hroot hθ hθ' hm n

/-- Lemma 6: one-step Lipschitz bound. -/
theorem next_close {θ ε : ℝ} {m n : Message}
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (hε : 0 ≤ ε)
    (hm : good m) (hn : good n) (hclose : close ε m n) :
    close (32*ε) (next θ m) (next θ n) := by
  exact ThreeStateFitch.next_close hθ hθ' hε hm hn hclose

/-- Lemma 6: finite-step perturbation bound. -/
theorem iterate_close {θ ε : ℝ} {m n : Message}
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (hε : 0 ≤ ε)
    (hm : good m) (hn : good n) (hclose : close ε m n) (k : ℕ) :
    close ((32:ℝ)^k*ε) (iterate θ k m) (iterate θ k n) := by
  exact ThreeStateFitch.iterate_close hθ hθ' hε hm hn hclose k

/-- Lemma 6: initial shadow error. -/
theorem blind_close {w : ℝ} {m : Message} (hw : 0 ≤ w) (hm : good m) :
    close (signal w m) m (blind m) := by
  exact ThreeStateFitch.blind_close hw hm

/-- Lemma 7: local signal growth. -/
theorem local_signal_growth {r w θ ε : ℝ} {m : Message}
    (hs : equilibriumData r w) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hε : 0 ≤ ε) (hm : good m) (hbase : baseDistance r m ≤ ε)
    (hsmall : signal w m ≤ ε) :
    (θ*multiplier r w-20*ε)*signal w m ≤ signal w (next θ m) := by
  exact ThreeStateFitch.local_signal_growth hs hθ hθ' hε hm hbase hsmall

/-- Lemma 7: local barrier. -/
theorem local_signal_nondecrease {r w θ ε : ℝ} {m : Message}
    (hs : equilibriumData r w) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hε : 0 ≤ ε) (hm : good m) (hbase : baseDistance r m ≤ ε)
    (hsmall : signal w m ≤ ε) (hgap : 100*ε ≤ θ*multiplier r w-1) :
    signal w m ≤ signal w (next θ m) := by
  exact ThreeStateFitch.local_signal_nondecrease hs hθ hθ' hε hm hbase hsmall hgap

/-- Lemma 8: scalar persistence. -/
theorem scalar_persistence_explicit (L : ℕ → ℝ) (K : ℕ) (m δ : ℝ)
    (hm : 0 < m) (hm1 : m ≤ 1) (hδ : 0 < δ) (hzero : 0 < L 0)
    (hstep : ∀ n, m * L n ≤ L (n + 1))
    (hsmall : ∀ n, K ≤ n → L n ≤ δ → L n ≤ L (n + 1)) :
    0 < min (m ^ K * L 0) (m * δ) ∧
      ∀ n, min (m ^ K * L 0) (m * δ) ≤ L n := by
  exact ThreeStateFitch.scalar_persistence_explicit L K m δ hm hm1 hδ hzero hstep hsmall

/-- Theorem 1 proof: uniform signal. -/
theorem uniform_signal {r w θ : ℝ} (hs : equilibriumData r w)
    (hθ : 0 < θ) (hθ' : θ ≤ 1) (hcritical : 1 < θ*multiplier r w) :
    ∃ c > 0, ∀ n, c ≤ signal w (trajectory θ n) := by
  exact ThreeStateFitch.uniform_signal hs hθ hθ' hcritical

/-- Theorem 1: actual exact-leaf reconstruction. -/
theorem three_state_reconstruction {r w θ : ℝ} (hs : equilibriumData r w)
    (hθ : 0 < θ) (hθ' : θ ≤ 1) (hcritical : 1 < θ*multiplier r w) :
    ∃ η > 0, ∀ n, 1/3+η ≤ accuracy (treeLaw θ n) := by
  exact ThreeStateFitch.three_state_reconstruction hs hθ hθ' hcritical

/-- Proposition 9: finite exact parameter-tube certificate. -/
theorem certificate_valid : Certificate basis inverseBasis frames := by
  exact ThreeStateFitch.Tube.certificate_valid

/-- Theorem 10: explicit accuracy below and across linear criticality. -/
theorem parameter_interval_accuracy {θ : ℝ}
    (hlo : 19/25 ≤ θ) (hhi : θ ≤ 61/80) (n : ℕ) :
    (9/20:ℝ) ≤ accuracy (treeLaw θ n) := by
  exact ThreeStateFitch.parameter_interval_accuracy hlo hhi n

/-- Corollary 11: rational sufficient condition. -/
theorem rational_reconstruction {θ : ℝ}
    (hlo : 19/25 ≤ θ) (hhi : θ ≤ 1) :
    ∃ η > 0, ∀ n, 1/3+η ≤ accuracy (treeLaw θ n) := by
  exact ThreeStateFitch.rational_reconstruction hlo hhi

/-- Corollary 12: linear instability is not necessary. -/
theorem linear_boundary_not_necessary {r w : ℝ} (hs : equilibriumData r w) :
    (19/25:ℝ)*multiplier r w < 1 ∧
      ∀ n, (9/20:ℝ) ≤ accuracy (treeLaw (19/25) n) := by
  exact ThreeStateFitch.linear_boundary_not_necessary hs

/-- Corollary 12: reconstruction at linear criticality. -/
theorem critical_accuracy {r w : ℝ} (hs : equilibriumData r w) (n : ℕ) :
    (9/20:ℝ) ≤ accuracy (treeLaw (1/multiplier r w) n) := by
  exact ThreeStateFitch.critical_accuracy hs n

/-- Theorem 13: exponential accuracy bound. -/
theorem decay_estimate {θ : ℝ} (hθ : 0 ≤ θ) (ht : θ ≤ 1887/2500) (n : ℕ) :
    0 ≤ accuracy (treeLaw θ n) - 1/3 ∧
    accuracy (treeLaw θ n) - 1/3 ≤ 2 * (9999/10000:ℝ)^n := by
  exact ThreeStateFitch.decay_estimate hθ ht n

/-- Theorem 13: convergence to chance. -/
theorem accuracy_limit {θ : ℝ} (hθ : 0 ≤ θ) (ht : θ ≤ 1887/2500) :
    Filter.Tendsto (fun n => accuracy (treeLaw θ n)) Filter.atTop (nhds (1/3 : ℝ)) := by
  exact ThreeStateFitch.accuracy_limit hθ ht

end
end ThreeStateFitchChallenge
