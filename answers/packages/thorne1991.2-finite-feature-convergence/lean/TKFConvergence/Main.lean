import TKFConvergence.Compact

namespace TKFConvergence

open scoped BigOperators

theorem outputs_extinct (x : List Letter) : outputs (x.map Block.extinct) = [] := by
  induction x with
  | nil => rfl
  | cons a x ih => simp [outputs, Block.output, ih]

theorem histories_nonempty (x y : List Letter) : ∃ h : History, Fits x y h := by
  refine ⟨⟨y, x.map Block.extinct⟩, ?_, ?_⟩
  · change (x.map Block.extinct).map Block.source = x
    rw [List.map_map, show Block.source ∘ Block.extinct = id from rfl, List.map_id]
  · simp [History.output, outputs_extinct]

theorem realized_nonempty (x y : List Letter) : Nonempty (RealizedFeature x y) := by
  obtain ⟨h, hh⟩ := histories_nonempty x y
  obtain ⟨f, _⟩ := history_has_realized_feature h hh
  exact ⟨f⟩

theorem representatives_exist (x y : List Letter) :
    ∃ r : RealizedFeature x y → History, RepresentativeSystem x y r := by
  classical
  choose r hr using fun f : RealizedFeature x y => f.property
  exact ⟨r, hr⟩

theorem representative_likelihood (a b : ℕ) (pi : Letter → ℝ)
    (hpi : ∀ c, pi c ≠ 0) (x y : List Letter)
    (r : RealizedFeature x y → History) (hr : RepresentativeSystem x y r)
    (f : RealizedFeature x y) (t : Square) :
    rawLikelihood ((a : ℝ) / b) (squareParameters a b pi t) (r f) =
      squareScore a b pi x y (natFeature f.val) t := by
  rw [raw_feature ((a : ℝ) / b) (squareParameters a b pi t)
    (fun c => hpi c) (r f), (hr f).1.1, (hr f).1.2, (hr f).2]
  rfl

/-- An alignment step on realized features is a literal Viterbi alignment step. -/
theorem canonical_history_optimal (a b : ℕ) (pi : Letter → ℝ)
    (hpi : ∀ c, pi c ≠ 0) (x y : List Letter)
    (r : RealizedFeature x y → History) (hr : RepresentativeSystem x y r)
    (rank : RealizedFeature x y → ℕ) (t : Square) (f : RealizedFeature x y)
    (hf : CanonicalMaximum
      (fun g u => squareScore a b pi x y (natFeature g.val) u) rank t f) :
    ∀ h : History, Fits x y h →
      rawLikelihood ((a : ℝ) / b) (squareParameters a b pi t) h ≤
      rawLikelihood ((a : ℝ) / b) (squareParameters a b pi t) (r f) := by
  intro h hh
  obtain ⟨g, hg⟩ := history_has_realized_feature h hh
  rw [representative_likelihood a b pi hpi x y r hr f t,
    raw_feature ((a : ℝ) / b) (squareParameters a b pi t) (fun c => hpi c) h,
    hh.1, hh.2, ← hg]
  exact hf.1 g

/-- Concrete TKF91 stopping bound; global profile fits exist on the square. -/
theorem tkf_termination (a b : ℕ) (hab : a < b) (pi : Letter → ℝ)
    (x y : List Letter) (rank : RealizedFeature x y → ℕ)
    (hrank : Function.Injective rank) (run : ℕ → RealizedFeature x y) (t : ℕ → Square)
    (hm : ∀ k u, squareScore a b pi x y (natFeature (run k).val) u ≤
      squareScore a b pi x y (natFeature (run k).val) (t k))
    (hv : ∀ k, CanonicalMaximum
      (fun f u => squareScore a b pi x y (natFeature f.val) u)
      rank (t k) (run (k + 1))) :
    ∃ k < (min x.length y.length + 6).choose 6, run (k + 1) = run k := by
  obtain ⟨fit, hfit⟩ := square_exact_fit_exists a b hab pi x y
  let score : RealizedFeature x y → Square → ℝ :=
    fun f u => squareScore a b pi x y (natFeature f.val) u
  obtain ⟨k, hk, heq⟩ := canonical_termination (F := RealizedFeature x y)
    (Θ := Square) score fit hfit rank hrank run t hm hv
  exact ⟨k, lt_of_lt_of_le hk (realized_card_bound x y), heq⟩

/-- The stopping feature returns an unchanged, coordinate-optimal actual alignment. -/
theorem tkf_terminal_alignment (a b : ℕ) (hab : a < b) (pi : Letter → ℝ)
    (hpi : ∀ c, pi c ≠ 0) (x y : List Letter)
    (r : RealizedFeature x y → History) (hr : RepresentativeSystem x y r)
    (rank : RealizedFeature x y → ℕ) (hrank : Function.Injective rank)
    (run : ℕ → RealizedFeature x y) (t : ℕ → Square)
    (hm : ∀ k u, squareScore a b pi x y (natFeature (run k).val) u ≤
      squareScore a b pi x y (natFeature (run k).val) (t k))
    (hv : ∀ k, CanonicalMaximum
      (fun f u => squareScore a b pi x y (natFeature f.val) u)
      rank (t k) (run (k + 1))) :
    ∃ k < (min x.length y.length + 6).choose 6,
      r (run (k + 1)) = r (run k) ∧
      (∀ u, rawLikelihood ((a : ℝ) / b) (squareParameters a b pi u) (r (run k)) ≤
        rawLikelihood ((a : ℝ) / b) (squareParameters a b pi (t k)) (r (run k))) ∧
      (∀ h, Fits x y h →
        rawLikelihood ((a : ℝ) / b) (squareParameters a b pi (t k)) h ≤
        rawLikelihood ((a : ℝ) / b) (squareParameters a b pi (t k)) (r (run k))) := by
  obtain ⟨k, hk, heq⟩ := tkf_termination a b hab pi x y rank hrank run t hm hv
  refine ⟨k, hk, congrArg r heq, ?_, ?_⟩
  · intro u
    rw [representative_likelihood a b pi hpi x y r hr,
      representative_likelihood a b pi hpi x y r hr]
    exact hm k u
  · apply canonical_history_optimal a b pi hpi x y r hr rank (t k) (run k)
    simpa [heq] using hv k

theorem jc_termination (a b : ℕ) (hab : a < b) (x y : List Letter)
    (rank : RealizedJcFeature x y → ℕ) (hrank : Function.Injective rank)
    (run : ℕ → RealizedJcFeature x y) (t : ℕ → Square)
    (hm : ∀ k u, squareScore a b jcPi x y (jcLift (natFeature (run k).val)) u ≤
      squareScore a b jcPi x y (jcLift (natFeature (run k).val)) (t k))
    (hv : ∀ k, CanonicalMaximum
      (fun f u => squareScore a b jcPi x y (jcLift (natFeature f.val)) u)
      rank (t k) (run (k + 1))) :
    ∃ k < (min x.length y.length + 3).choose 3, run (k + 1) = run k := by
  classical
  choose fit hf using fun f : RealizedJcFeature x y =>
    square_profile_attained a b hab jcPi x y (jcLift (natFeature f.val))
  let score : RealizedJcFeature x y → Square → ℝ :=
    fun f u => squareScore a b jcPi x y (jcLift (natFeature f.val)) u
  obtain ⟨k, hk, heq⟩ := canonical_termination (F := RealizedJcFeature x y)
    (Θ := Square) score fit hf rank hrank run t hm hv
  exact ⟨k, lt_of_lt_of_le hk (realized_jc_card_bound x y), heq⟩

/-- Exhaustively fitting the finitely many realized features gives a global optimum. -/
theorem tkf_global_optimum (a b : ℕ) (hab : a < b) (pi : Letter → ℝ)
    (hpi : ∀ c, pi c ≠ 0) (x y : List Letter) :
    ∃ h : History, ∃ t : Square, Fits x y h ∧
      ∀ k : History, Fits x y k → ∀ u : Square,
        rawLikelihood ((a : ℝ) / b) (squareParameters a b pi u) k ≤
        rawLikelihood ((a : ℝ) / b) (squareParameters a b pi t) h := by
  classical
  letI : Nonempty (RealizedFeature x y) := realized_nonempty x y
  obtain ⟨r, hr⟩ := representatives_exist x y
  obtain ⟨fit, hfit⟩ := square_exact_fit_exists a b hab pi x y
  let score : RealizedFeature x y → Square → ℝ :=
    fun f u => squareScore a b pi x y (natFeature f.val) u
  obtain ⟨best, hb⟩ := global_profile_exists (F := RealizedFeature x y)
    (Θ := Square) score fit hfit
  refine ⟨r best, fit best, (hr best).1, ?_⟩
  intro k hk u
  obtain ⟨f, hf⟩ := history_has_realized_feature k hk
  rw [representative_likelihood a b pi hpi x y r hr best (fit best),
    raw_feature ((a : ℝ) / b) (squareParameters a b pi u) (fun c => hpi c) k,
    hk.1, hk.2, ← hf]
  exact hb f u

end TKFConvergence
