import CompressedDCT.Runs

namespace CompressedDCT

/-- Strict integer ordering gives a quantitative spacing bound. -/
theorem clock_spacing {N : ℕ} {u : Profile} (hu : ClockValid N u)
    {i j : ℕ} (hij : i ≤ j) (hj : j < N) :
    u i + (j - i) ≤ u j := by
  have h : ∀ d, i + d < N → u i + d ≤ u (i + d) := by
    intro d
    induction d with
    | zero => intro h; simp
    | succ d ih =>
        intro hlast
        have hprev : i + d < N := by omega
        have h1 := ih hprev
        have h2 := hu.2 (i + d) (i + (d + 1)) (by omega) hlast
        omega
  have eq : i + (j - i) = j := by omega
  simpa only [eq] using h (j - i) (by omega)

/-- The coordinate formula is exactly the source's consecutive-block push. -/
theorem source_push_eq {N k : ℕ} {u : Profile} (hu : ClockValid N u)
    (lower : ∀ j, j < N → k + j ≤ u j) :
    ∀ j, j < N → sourcePush k u j = clearOne k u j := by
  intro j hj
  have iff : (∀ i ≤ j, u i = k + i) ↔ u j = k + j := by
    constructor
    · intro h; exact h j (le_refl j)
    · intro h i hij
      exact occupied_prefix lower (fun i j hij hj => clock_spacing hu hij hj) hij hj h
  simp only [sourcePush, clearOne, iff]

/-- A valid source profile always begins above its zero-based internal rank. -/
theorem clock_baseline {N : ℕ} {u : Profile} (hu : ClockValid N u) :
    ∀ j, j < N → j + 1 ≤ u j := by
  intro j hj
  have hN : 0 < N := by omega
  have h0 := hu.1 0 hN
  have hs := clock_spacing hu (Nat.zero_le j) hj
  omega

/-- Every remaining target rank fits under the supplied height bound. -/
theorem target_room {N : ℕ} {r : Profile} (hr : ClockValid N r)
    {m i : ℕ} (hi : i < N) (top : ∀ j, j < N → r j ≤ m) :
    r i + (N - i) ≤ m + 1 := by
  have hlast : N - 1 < N := by omega
  have hile : i ≤ N - 1 := by omega
  have hs := clock_spacing hr hile hlast
  have hm := top (N - 1) hlast
  omega

/-- Once the input profile is already clear below k, no artificial initial
raising changes any internal node of the raw input tree. -/
theorem sweep_on_domain {N k s : ℕ} {u : Profile}
    (lower : ∀ j, j < N → k + j ≤ u j) :
    ∀ j, j < N → sweep k s u j = raised (k + s) u j := by
  have hlocal : ∀ {a b : Profile}, (∀ j, j < N → a j = b j) →
      ∀ q j, j < N → sweep k q a j = sweep k q b j := by
    intro a b hab q
    induction q with
    | zero => intro j hj; exact hab j hj
    | succ q ih =>
        intro j hj
        simp only [sweep, clearOne, ih j hj]
  intro j hj
  have heq : ∀ j, j < N → u j = raised k u j := by
    intro l hl
    exact (raised_eq_self lower l hl).symm
  calc
    sweep k s u j = sweep k s (raised k u) j := hlocal heq s j hj
    _ = raised (k + s) u j := congrFun (sweep_raised k s u) j

end CompressedDCT
