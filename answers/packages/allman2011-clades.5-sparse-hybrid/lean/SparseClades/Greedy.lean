module

public import SparseClades.Recovery
public import SparseClades.CompareDefs

public section
noncomputable section
namespace SparseClades
open SparseCladesChallenge Finset Filter Topology

variable {α : Type*} [DecidableEq α] {U : Finset α} {S H G : Family α} {p q : Table α}

private theorem scan_aux (q : Table α) (t : List (Finset α))
    (hs : t.Pairwise (fun A B => q B ≤ q A)) (G : Family α) (hg : Laminar G)
    (earlier : ∀ A ∈ t, ∀ B ∈ G, q A ≤ q B) :
    G ⊆ scan t G ∧ Greedy (t.toFinset ∪ G) q (scan t G) := by
  classical
  induction t generalizing G with
  | nil =>
    simp only [scan, List.toFinset_nil, empty_union]
    exact ⟨Subset.rfl, Subset.rfl, hg, fun _ h hn => (hn h).elim⟩
  | cons A t ih =>
    obtain ⟨hab, ht⟩ := List.pairwise_cons.mp hs
    have tailEarlier : ∀ C ∈ t, ∀ B ∈ G, q C ≤ q B :=
      fun C h => earlier C (List.mem_cons_of_mem A h)
    simp only [scan, List.toFinset_cons, insert_union]
    by_cases h : ∀ B ∈ G, Compatible A B
    · rw [ite_eq_left h, ← union_insert]
      have ht' : Laminar (insert A G) := by
        intro B hB C hC
        rcases mem_insert.mp hB with e | b <;> rcases mem_insert.mp hC with f | c
        · subst B C
          exact Or.inr (Or.inl Subset.rfl)
        · subst B
          exact h C c
        · subst C
          exact compatible_symm _ _ (h _ b)
        · exact hg _ b _ c
      have he : ∀ C ∈ t, ∀ B ∈ insert A G, q C ≤ q B := by
        intro C hC B hB
        rcases mem_insert.mp hB with rfl | hB
        · exact hab _ hC
        exact tailEarlier _ hC _ hB
      obtain ⟨hs', hc⟩ := ih ht _ ht' he
      exact ⟨Subset.trans (subset_insert _ _) hs', hc⟩
    · rw [ite_eq_right h]
      obtain ⟨hs', hc⟩ := ih ht G hg tailEarlier
      refine ⟨hs', Subset.trans hc.sub (subset_insert _ _), hc.tree, ?_⟩
      intro C hC hn
      rcases mem_insert.mp hC with rfl | hC
      · push Not at h
        obtain ⟨B, hb, bad⟩ := h
        exact ⟨B, hs' hb, bad, earlier _ (List.mem_cons_self) B hb⟩
      exact hc.blocked _ hC hn

theorem scan_greedy (q : Table α) (t : List (Finset α))
    (hs : t.Pairwise (fun A B => q B ≤ q A)) :
    Greedy t.toFinset q (scan t ∅) := by
  simpa using (scan_aux q t hs ∅ (by simp [Laminar]) (by simp)).2

omit [DecidableEq α] in
theorem anomaly_failure (h : Anomaly S H p 0) (g : Greedy S p G) : G ≠ H := by
  rintro rfl
  obtain ⟨A,ha,hn,hp⟩ := h
  obtain ⟨B,hb,hc,hle⟩ := g.blocked A ha hn
  have := hp B hb hc
  linarith

theorem protected_exact (sub : H ⊆ S) (tree : Laminar H)
    (h : Protected S H p 0) (g : Greedy S p G) : G = H := by
  have hsub : G ⊆ H := by
    by_contra bad
    obtain ⟨A,ha,hmax⟩ := exists_max_image (G \ H) p (sdiff_nonempty.mpr bad)
    obtain ⟨ag, an⟩ := mem_sdiff.mp ha
    obtain ⟨B, bh, incompatible, lower⟩ := h A (g.sub ag) an
    have bn : B ∉ G := fun bg => incompatible (g.tree _ ag _ bg)
    obtain ⟨D, dg, conf, upper⟩ := g.blocked B (sub bh) bn
    have dn : D ∉ H := fun dh => conf (tree _ bh _ dh)
    have := hmax D (mem_sdiff.mpr ⟨dg, dn⟩)
    linarith
  apply Subset.antisymm hsub
  intro A ha
  by_contra bad
  obtain ⟨B, hb, hc, _⟩ := g.blocked A (sub ha) bad
  exact hc (tree _ ha _ (hsub hb))

theorem side_stable {τ : ℝ} {z : Bool} (h : Side S H p z τ)
    (err : ∀ A ∈ S, |q A - p A| ≤ τ) (sub : H ⊆ S) (tree : Laminar H)
    (g : Greedy S q G) : decide (G ≠ H) = z := by
  cases z
  · simp only [Side, Bool.false_eq_true, ↓reduceIte] at h
    have hq : Protected S H q 0 := by
      intro A ha hn
      obtain ⟨B,hb,hc,hp⟩ := h A ha hn
      exact ⟨B,hb,hc,by linarith [(abs_le.mp (err A ha)).2,(abs_le.mp (err B (sub hb))).1]⟩
    simp [protected_exact sub tree hq g]
  · simp only [Side, ↓reduceIte] at h
    have hq : Anomaly S H q 0 := by
      obtain ⟨A,ha,hn,hp⟩ := h
      refine ⟨A,ha,hn,?_⟩
      intro B hb hc
      linarith [hp B hb hc,(abs_le.mp (err A ha)).1,(abs_le.mp (err B (sub hb))).2]
    exact decide_eq_true (anomaly_failure hq g)

omit [DecidableEq α] in
theorem l1_coordinate (S : Family α) (p q : Table α) (A : Finset α) (ha : A ∈ S) :
    |q A - p A| ≤ l1Error S q p :=
  single_le_sum (f := fun D => |q D - p D|) (fun _ _ => abs_nonneg _) ha

theorem hybrid_recovery {τ : ℝ} (hs : Signal U S H p τ) (herr : l1Error S q p ≤ τ) :
    hybrid U S q τ = H := by
  have err : ∀ A ∈ S, |q A - p A| ≤ τ :=
    fun A ha => (l1_coordinate S p q A ha).trans herr
  refine hybrid_exact U S H p q τ hs.sub hs.tree err hs.positive hs.safe hs.zero hs.gap ?_
  exact fun A _ C a b _ => (invariant_error_bound S q p A C a b).trans herr

theorem joint_recovery {τ : ℝ} {z : Bool} (hs : Signal U S H p τ)
    (hz : Side S H p z τ) (herr : l1Error S q p ≤ τ) (hg : Greedy S q G) :
    hybrid U S q τ = H ∧ decide (G ≠ H) = z := by
  have err : ∀ A ∈ S, |q A - p A| ≤ τ :=
    fun A ha => (l1_coordinate S p q A ha).trans herr
  exact ⟨hybrid_recovery hs herr, side_stable hz err hs.sub hs.tree hg⟩

theorem signal_eventually (one : Signal U S H p 0)
    (τ : ℕ → ℝ) (decay : Tendsto τ atTop (𝓝 0)) :
    ∀ᶠ m in atTop, Signal U S H p (τ m) := by
  classical
  have small : Tendsto (fun m => 2 * τ m) atTop (𝓝 0) := by
    simpa using decay.const_mul 2
  have pos : ∀ᶠ m in atTop, ∀ A ∈ H, τ m < p A :=
    (Finset.eventually_all H).mpr fun A ha => decay.eventually_lt_const (one.positive A ha)
  have gap : ∀ᶠ m in atTop, ∀ A ∈ S, A ∉ H → ∃ C a b, Admissible U A C a b ∧
      2 * τ m < |invariant S p A C a b| := by
    apply (Finset.eventually_all S).mpr
    intro A ha
    by_cases ha' : A ∈ H
    · simp [ha']
    obtain ⟨C,a,b,had,hg⟩ := one.gap A ha ha'
    filter_upwards [small.eventually_lt_const (by simpa using hg : 0 < |invariant S p A C a b|)]
      with m hm
    exact fun _ => ⟨C,a,b,had,hm⟩
  filter_upwards [pos,gap] with m hp hg
  exact ⟨one.sub,one.tree,hp,one.safe,one.zero,hg⟩

theorem untied_regular (one : Signal U S H p 0)
    (hne : ∀ A ∈ S, A ∉ H → ∀ B ∈ H, ¬Compatible A B → p A ≠ p B) :
    Regular U S H p := by
  classical
  refine ⟨one, ?_⟩
  by_cases bad : Anomaly S H p 0
  · exact Or.inl bad
  right
  intro A ha hn
  have notAll : ¬∀ B ∈ H, ¬Compatible A B → p B + 2*0 < p A :=
    fun hp => bad ⟨A,ha,hn,hp⟩
  push Not at notAll
  obtain ⟨B,bh,hc,hb⟩ := notAll
  have lt : p A < p B := lt_of_le_of_ne (by linarith) (hne A ha hn B bh hc)
  exact ⟨B,bh,hc,by linarith⟩

theorem regular_eventually (h : Regular U S H p)
    (τ : ℕ → ℝ) (decay : Tendsto τ atTop (𝓝 0)) :
    ∀ᶠ m in atTop, Signal U S H p (τ m) ∧ Side S H p (zone S H p) (τ m) := by
  classical
  have small : Tendsto (fun m => 2 * τ m) atTop (𝓝 0) := by
    simpa using decay.const_mul 2
  apply (signal_eventually h.1 τ decay).and
  by_cases bad : Anomaly S H p 0
  · simp only [Side, zone, decide_eq_true bad, ↓reduceIte]
    obtain ⟨A,ha,hn,hb⟩ := bad
    have each : ∀ᶠ m in atTop, ∀ B ∈ H, ¬Compatible A B → p B + 2*τ m < p A := by
      apply (Finset.eventually_all H).mpr
      intro B bh
      by_cases hc : Compatible A B
      · simp [hc]
      filter_upwards [small.eventually_lt_const (show 0 < p A - p B by linarith [hb B bh hc])]
        with m hm
      exact fun _ => by linarith
    exact each.mono fun _ hm => ⟨A,ha,hn,hm⟩
  · simp only [Side, zone, decide_eq_false bad, Bool.false_eq_true, ↓reduceIte]
    unfold Protected
    apply (Finset.eventually_all S).mpr
    intro A ha
    by_cases hn : A ∈ H
    · simp [hn]
    obtain ⟨B,bh,hc,hb⟩ := h.2.resolve_left bad A ha hn
    filter_upwards [small.eventually_lt_const (show 0 < p B - p A by linarith)] with m hm
    exact fun _ => ⟨B,bh,hc,by linarith⟩

end SparseClades
