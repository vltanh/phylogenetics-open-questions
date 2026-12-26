module

public import RareLandscape.Mean

@[expose] public noncomputable section

open RareLandscape Finset Filter Asymptotics
open scoped Topology

namespace RareLandscapeProof

variable {S X V I : Type*} [Fintype S] [Fintype V] [DecidableEq V] [DecidableEq S]
variable {l : Filter I} {ε : I → ℝ}
variable (P : Truth S X V) (F : Fit S P.pi) (T : Tree X V)

lemma polynomial_lead (z : I → Times V) (he : Tendsto ε l (𝓝 0))
    (hb : ∀ e ∈ T.arcs, Bnd l (fun i => z i e)) (y : Pattern X S) :
    Lead l ε (MinCount T F.Q y)
      (fun i => FittedLaw P F T (fun e => ε i*z i e) y)
      (fun i => LeadingPoly T P.pi F.Q (z i) y) := by
  classical
  let k := MinCount T F.Q y
  let A (η : V → S) (i : I) := P.pi (η T.root) * ∏ e ∈ T.arcs,
    Transition F.Q (ε i * z i e) (η e.1) (η e.2)
  let R (η : V → S) (i : I) := P.pi (η T.root) * ∏ e ∈ T.arcs,
    JumpCoefficient F.Q (η e.1) (η e.2) * z i e ^ JumpDistance F.Q (η e.1) (η e.2)
  let W (η : V → S) (i : I) := if HistCount T F.Q η = k then R η i else 0
  have hη (η : V → S) (hη : LeafMatch T y η) : Lead l ε k (A η) (W η) := by
    have h₀ := (lead_const l ε (P.pi (η T.root))).mul (lead_prod T.arcs
      (fun e i => Transition F.Q (ε i*z i e) (η e.1) (η e.2))
      (fun e i => JumpCoefficient F.Q (η e.1) (η e.2) * z i e ^ JumpDistance F.Q (η e.1) (η e.2))
      (fun e => JumpDistance F.Q (η e.1) (η e.2)) he
      (fun e h => transition_lead P F _ _ he (hb e h))) he
    rw [zero_add] at h₀
    change Lead l ε (HistCount T F.Q η) (A η) (R η) at h₀
    rcases (show k ≤ HistCount T F.Q η from min_le _ _ _ _ hη).eq_or_lt with h|h
    · simpa [W,h.symm] using h₀
    · have h₁ := err_mono he h (h₀.bound he)
      simp only [W, Ne.symm h.ne, ↓reduceIte]
      exact ⟨bnd_const _ _,by simpa using h₁⟩
  let L := univ.filter (LeafMatch T y)
  have hr (i : I) : LeadingPoly T P.pi F.Q (z i) y = ∑ η ∈ L, W η i := by
    simp only [LeadingPoly,L,W,k,R,← sum_filter,filter_filter]
  simp_rw [hr]
  have hl (η) (h : η ∈ L) := hη η (mem_filter.mp h).2
  refine ⟨(IsBigO.sum (A := W) fun η h => (hl η h).bounded).congr_left
    (fun i => Finset.sum_apply _ _ _), ?_⟩
  have hh := err_sum L (fun η i => A η i - ε i ^ k * W η i) (fun η h => (hl η h).rem)
  exact hh.congr_left fun i => by rw [sum_sub_distrib,← mul_sum]; rfl

lemma poly_pos (z : Times V) (hz : ∀ e ∈ T.arcs, 0 < z e) (y : Pattern X S) :
    0 < LeadingPoly T P.pi F.Q z y := by
  classical
  obtain ⟨η,hη,hw⟩ := min_witness T F.Q y
  refine sum_pos (fun τ _ => mul_pos (P.positive _) (prod_pos fun e he =>
    mul_pos (coeff_pos P F _ _) (pow_pos (hz e he) _))) ⟨η,mem_filter.mpr ?_⟩
  exact ⟨mem_univ _,hη,hw.symm⟩

lemma poly_converges (z : I → Times V) (w : Times V)
    (hz : ∀ e ∈ T.arcs, Tendsto (fun i => z i e) l (𝓝 (w e))) (y : Pattern X S) :
    Tendsto (fun i => LeadingPoly T P.pi F.Q (z i) y) l (𝓝 (LeadingPoly T P.pi F.Q w y)) := by
  classical
  exact tendsto_finsetSum _ fun η _ => tendsto_const_nhds.mul
    (tendsto_finsetProd _ fun e he => tendsto_const_nhds.mul ((hz e he).pow _))

/-- The finite-state shortest-history polynomial, uniform on bounded boxes. -/
theorem shortest_polynomial (y : Pattern X S) (B : ℝ) (_hB : 0 ≤ B) :
    ∃ C δ : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ ε z,
      0 < ε → ε < δ → (∀ e ∈ T.arcs, 0 ≤ z e ∧ z e ≤ B) →
      |FittedLaw P F T (fun e => ε * z e) y -
        ε ^ MinCount T F.Q y * LeadingPoly T P.pi F.Q z y| ≤
        C * ε ^ (MinCount T F.Q y + 1) := by
  let W := {z : Times V | ∀ e ∈ T.arcs, 0 ≤ z e ∧ z e ≤ B}
  let L := RightZero ×ˢ 𝓟 W
  have he : Tendsto Prod.fst L (𝓝 (0 : ℝ)) := right_tends.comp tendsto_fst
  have hb (e : V × V) (h : e ∈ T.arcs) : Bnd L (fun p => p.2 e) := by
    refine IsBigO.of_bound B (eventually_prod_principal_iff.mpr
      (Eventually.of_forall fun _ z hz => ?_))
    simpa [Real.norm_eq_abs,abs_of_nonneg (hz e h).1] using (hz e h).2
  obtain ⟨C,hC,h⟩ := err_bound (ε := Prod.fst) (tendsto_fst.eventually right_pos)
    (polynomial_lead P F T Prod.snd he hb y).rem
  obtain ⟨δ,hδ,hb'⟩ := right_interval (eventually_prod_principal_iff.mp h)
  exact ⟨C,δ,hδ,hC.le,fun ε z h₁ h₂ hz => hb' ε h₁ h₂ z hz⟩

end RareLandscapeProof
