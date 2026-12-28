module

public import NetworkFit.Profile
public import NetworkFit.GridDefs
public import WholeGeneML.Grid

@[expose] public section
namespace NetworkFit
open WholeGeneML Finset Filter
open scoped Topology Classical

/-- The same rounding works for every row, outcome and network design. -/
theorem grid_rows {P I Q : Type} {Y : Q → Type} (T : Table P I Q Y)
    (i : I) (x : P → ℝ) (hx : cube x)
    (hv : ∀ q y, (T.candidate i q y).validAt x) (k : ℕ) :
    ∃ j : P → Fin (k+1), ∀ q y (d : ℕ), (T.candidate i q y).budget ≤ d →
      fraction k ^ d * T.mass (i, x) q y ≤ T.mass (i, point k j) q y := by
  obtain ⟨j, hj, track⟩ := Proof.rounding k x hx
  refine ⟨j, fun q y d hd => ?_⟩
  let c := T.candidate i q y
  change _ * (T.multiplier i q y * c.score x) ≤ T.multiplier i q y * c.score _
  rw [mul_left_comm, Proof.whole_value c x (hv q y),
    Proof.whole_value c _ (positive_valid c _ hj)]
  apply mul_le_mul_of_nonneg_left _ (T.positive i q y).le
  obtain ⟨r, b⟩ := rho_range k
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one r.le b ((Proof.joint_depth c).trans hd))
    (WholeGeneML.nonneg _ _ hx)).trans (Proof.retention _ x _ hx _ r.le b track)

variable {P I Q Ω : Type} {Y : Q → Type} [Fintype Q]

private lemma score_pos (F : Fit P I Q Ω Y) (t) (ht : t ∈ F.null) (d : Ω) :
    0 ≤ F.value t d :=
  evidence_nonneg Y F.observe F.weight F.predict _ F.weights F.numerators (F.positive t ht) d

private lemma grid_basic [Nonempty I] (F : Fit P I Q Ω Y) (k : ℕ) :
    LowerCertificate (Set.univ : Set (I × (P → Fin (k+1))))
      (fun s => F.value (s.1, point k s.2)) (F.grid k) :=
  profile_lower _ Set.univ_nonempty _ fun s _ => score_pos F _ (F.contains _ _ (grid_valid k s.2))

theorem grid_minimum {P I Q Ω : Type} {Y : Q → Type}
    [Fintype P] [Fintype I] [Nonempty I] [Fintype Q]
    (F : Fit P I Q Ω Y) (k : ℕ) (data : Ω) :
    ∃ (i : I) (j : P → Fin (k+1)), F.grid k data = F.value (i, point k j) data ∧
      ∀ a b, F.grid k data ≤ F.value (a, point k b) data := by
  let f (s : I × (P → Fin (k+1))) := F.value (s.1, point k s.2) data
  obtain ⟨s, _, hs⟩ := exists_min_image univ f univ_nonempty
  have h := grid_basic F k
  refine ⟨s.1, s.2, le_antisymm (h.2 s (Set.mem_univ _) _) ?_,
    fun a b => h.2 (a,b) (Set.mem_univ _) _⟩
  apply le_csInf (Set.univ_nonempty.image _)
  rintro _ ⟨u, _, rfl⟩
  exact hs u (mem_univ _)

theorem grid_certificate {P I Q Ω : Type} {Y : Q → Type}
    [Nonempty I] [Fintype Q] (F : Fit P I Q Ω Y)
    (D : Ω → ℕ) (hD : F.bounded D) (k : ℕ) :
    LowerCertificate F.null F.value (F.lower D k) := by
  have h := grid_basic F k
  refine ⟨fun d => mul_nonneg (pow_nonneg (rho_range k).1.le _) (h.1 d), ?_⟩
  rintro ⟨i, x⟩ hx d
  obtain ⟨j, hj⟩ := grid_rows F.table i x (F.physical _ hx).1 (F.physical _ hx).2 k
  have r := pow_nonneg (rho_range k).1.le (D d)
  apply (mul_le_mul_of_nonneg_left (h.2 (i, j) (Set.mem_univ _) d) r).trans
  unfold Fit.value evidence
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro q _
  have hy := F.positive _ (F.contains i _ (grid_valid k j)) q (F.observe q d)
  have hp := F.positive _ hx q (F.observe q d)
  have hb := hj q (F.observe q d) _ (hD d i q)
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (F.weights q)
  rw [← mul_div_assoc, div_le_div_iff₀ hy hp, mul_comm (_ ^ _) _, mul_assoc]
  exact mul_le_mul_of_nonneg_left hb (F.numerators _ _)

theorem grid_bracket {P I Q Ω : Type} {Y : Q → Type}
    [Fintype P] [Fintype I] [Nonempty I] [Fintype Q]
    (F : Fit P I Q Ω Y) (D : Ω → ℕ) (hD : F.bounded D) (k : ℕ) (d : Ω) :
    F.lower D k d ≤ F.target d ∧ F.target d ≤ F.grid k d := by
  obtain ⟨i,j,h,_⟩ := grid_minimum F k d
  have hm := F.contains i _ (grid_valid k j)
  have nh : F.null.Nonempty := ⟨_,hm⟩
  refine ⟨lower_le_profile _ nh F.value _ (grid_certificate F D hD k) d, ?_⟩
  rw [h]
  exact (profile_lower _ nh _ (score_pos F)).2 _ hm d

theorem grid_validity {P I Q Ω : Type} {Y : Q → Type}
    [Nonempty I] [Fintype Q] [Fintype Ω] [∀ q, Fintype (Y q)] [∀ q, DecidableEq (Y q)]
    (F : Fit P I Q Ω Y) (D : Ω → ℕ) (hD : F.bounded D) (steps : Ω → ℕ)
    (μ : Law Ω) (t : I × (P → ℝ)) (ht : t ∈ F.null)
    (hw : ∑ q, F.weight q = 1) (ha : ∀ q, ∑ y, F.predict q y = 1)
    (hp : ∀ q y, marginal μ (F.observe q) y = F.table.mass t q y)
    (α : ℝ) (hα : 0 < α) :
    eventMass μ (fun d => 1 / α ≤ F.lower D (steps d) d) ≤ α := by
  have h : LowerCertificate F.null F.value (fun d => F.lower D (steps d) d) :=
    ⟨fun d => (grid_certificate F D hD (steps d)).1 d,
      fun z hz d => (grid_certificate F D hD (steps d)).2 z hz d⟩
  exact certificate_valid Y μ F.observe F.weight F.predict F.table.mass F.null t ht _
    h hw ha (F.positive _ ht) hp α hα

theorem grid_convergence {P I Q Ω : Type} {Y : Q → Type}
    [Fintype P] [Fintype I] [Nonempty I] [Fintype Q]
    (F : Fit P I Q Ω Y) (D : Ω → ℕ) (hD : F.bounded D) (d : Ω) :
    Filter.Tendsto (fun k => F.lower D k d) Filter.atTop (nhds (F.target d)) ∧
    Filter.Tendsto (fun k => F.grid k d) Filter.atTop (nhds (F.target d)) := by
  have tr : Tendsto fraction atTop (𝓝 1) := by
    have h : Tendsto (fun k : ℕ => (1:ℝ) / ((k:ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_mono
        (fun k : ℕ => le_add_of_nonneg_right (a := (k:ℝ)) (by norm_num : (0:ℝ) ≤ 2))
        tendsto_natCast_atTop_atTop)
    have hz := (tendsto_const_nhds (x := (1:ℝ))).sub h
    rw [sub_zero] at hz
    exact hz.congr (fun k => by
      unfold fraction
      field_simp
      ring)
  have tc := tr.pow (D d)
  rw [one_pow] at tc
  have l := tc.mul (tendsto_const_nhds (x := F.target d))
  have u := (tendsto_const_nhds (x := F.target d)).div tc (by norm_num)
  rw [one_mul] at l
  rw [div_one] at u
  have h := fun k => grid_bracket F D hD k d
  constructor
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le l tendsto_const_nhds
      (fun k => mul_le_mul_of_nonneg_left (h k).2 (pow_nonneg (rho_range k).1.le _))
      (fun k => (h k).1)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds u
      (fun k => (h k).2) (fun k => by
        apply (le_div_iff₀ (pow_pos (rho_range k).1 (D d))).2
        rw [mul_comm]
        exact (h k).1)

end NetworkFit
