module

public import RateMoment.ProbePair

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace RateMoment

open MeasureTheory Set Filter Topology

variable {μ ν ρ η : Measure ℝ} {d : ℕ} {fin : Bool} {cap : Option ℝ} {Y : Type*}

theorem finite_lawClass (h : μ ∈ lawClass d true cap) : μ ∈ lawClass d fin cap :=
  ⟨h.1,fun _ => h.2.1 rfl,h.2.2⟩

theorem summary_iff :
    lawSummary d μ = lawSummary d ν ↔
    (∀ k ≤ d, lawMoment μ k = lawMoment ν k) ∧ lawLaplace μ 4 = lawLaplace ν 4 := by
  constructor
  · intro h
    refine ⟨fun k hk => ?_,congrArg Prod.snd h⟩
    exact congrFun (congrArg Prod.fst h) ⟨k,Nat.lt_succ_of_le hk⟩
  · intro h
    exact Prod.ext (funext fun j => h.1 j.val (Nat.le_of_lt_succ j.isLt)) h.2

theorem smoothed_pair (hμ : μ ∈ lawClass d fin cap) (hν : ν ∈ lawClass d fin cap)
    (hρ : ρ ∈ lawClass d fin cap) (hη : η ∈ lawClass d fin cap)
    (hms : lawSummary d μ = lawSummary d ν)
    (hm : ∀ k ≤ d, lawMoment ρ k = lawMoment η k)
    (hsix : ∀ j, lawLaplace ρ (nodes 6 j) = lawLaplace η (nodes 6 j))
    (hne : lawLaplace ρ 8 ≠ lawLaplace η 8)
    {e : ℝ} (he : e ∈ Ioc (0 : ℝ) 1)
    {H : Measure ℝ → Y} (hh : statisticIdentified d (lawClass d fin cap) H) :
    H (lawMix μ (lawMix ρ η (1/2)) e) = H (lawMix ν (lawMix ρ η (1/2)) e) := by
  have he' : e ∈ Icc (0 : ℝ) 1 := ⟨he.1.le,he.2⟩
  have hhalf : 1/2 ∈ Icc (0 : ℝ) 1 := by norm_num
  obtain ⟨hpow,hfour⟩ := summary_iff.mp hms
  have hfour' : lawLaplace ρ 4 = lawLaplace η 4 := hsix 0
  let P := fun s a => lawMix (lawMix μ ν s) (lawMix ρ η a) e
  have hp {s a : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ha : a ∈ Icc (0 : ℝ) 1) :
      P s a ∈ lawClass d fin cap :=
    lawMix_mem (lawMix_mem hμ hν hs) (lawMix_mem hρ hη ha) he'
  have hmoment {s a : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ha : a ∈ Icc (0 : ℝ) 1)
      (k : ℕ) (hk : k ≤ d) :
      lawMoment (P s a) k = (1-e) * lawMoment ν k + e * lawMoment η k := by
    unfold P
    rw [lawMoment_mix (lawMix_mem hμ hν hs).1
      (lawMix_mem hρ hη ha).1 he' k hk,lawMoment_mix hμ.1 hν.1 hs k hk,
      lawMoment_mix hρ.1 hη.1 ha k hk,hpow k hk,hm k hk]
    ring
  have hlap {s a : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ha : a ∈ Icc (0 : ℝ) 1)
      {u : ℝ} (hu : 0 ≤ u) :
      lawLaplace (P s a) u =
        (1-e)*((1-s)*lawLaplace μ u + s*lawLaplace ν u) +
        e*((1-a)*lawLaplace ρ u + a*lawLaplace η u) := by
    unfold P
    rw [lawLaplace_mix (lawMix_mem hμ hν hs).1 (lawMix_mem hρ hη ha).1 he' hu,
      lawLaplace_mix hμ.1 hν.1 hs hu,lawLaplace_mix hρ.1 hη.1 ha hu]
  let f := fun s => H (P s (1/2))
  suffices f 0 = f 1 by simpa only [f,P,lawMix_zero,lawMix_one] using this
  refine chain_eq f isPreconnected_Icc ?_ (by norm_num : (0:ℝ) ∈ Icc 0 1) (by norm_num)
  intro s hs
  let a := fun t => 1/2 + ((1-e)*(t-s)*(lawLaplace ν 8 - lawLaplace μ 8)) /
    (e*(lawLaplace η 8 - lawLaplace ρ 8))
  have hnear : ∀ᶠ t in 𝓝 s, a t ∈ Ioo (0 : ℝ) 1 := by
    have hc : Continuous a := by unfold a; fun_prop
    exact hc.continuousAt.eventually (isOpen_Ioo.eventually_mem (by norm_num [a]))
  filter_upwards [hnear.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ha ht
  have ha' : a t ∈ Icc (0 : ℝ) 1 := ⟨ha.1.le,ha.2.le⟩
  have hu : 2 < (6:ℝ) := by norm_num
  have hv : 2 < (4:ℝ) := by norm_num
  apply Eq.trans (b := H (P s (a t)))
  · apply hh _ (hp hs hhalf) _ (hp hs ha') 6 6 hu hu
    · exact fun k hk => (hmoment hs hhalf k hk).trans (hmoment hs ha' k hk).symm
    · apply (law_tripod_iff (hp hs hhalf).1 (hp hs ha').1 hu hu).mpr
      intro j
      have hj := (nodes_positive hu j).le
      rw [hlap hs hhalf hj,hlap hs ha' hj,hsix j]
      ring
  · apply hh _ (hp hs ha') _ (hp ht hhalf) 4 4 hv hv
    · exact fun k hk => (hmoment hs ha' k hk).trans (hmoment ht hhalf k hk).symm
    · apply (law_tripod_iff (hp hs ha').1 (hp ht hhalf).1 hv hv).mpr
      have h4 : lawLaplace (P s (a t)) 4 = lawLaplace (P t (1/2)) 4 := by
        rw [hlap hs ha' (by norm_num : (0:ℝ) ≤ 4),hlap ht hhalf (by norm_num : (0:ℝ) ≤ 4),
          hfour,hfour']
        ring
      have h8 : lawLaplace (P s (a t)) 8 = lawLaplace (P t (1/2)) 8 := by
        rw [hlap hs ha' (by norm_num : (0:ℝ) ≤ 8),hlap ht hhalf (by norm_num : (0:ℝ) ≤ 8)]
        have hd := sub_ne_zero.mpr (Ne.symm hne)
        have he0 := he.1.ne'
        unfold a
        field_simp
        ring
      intro j
      fin_cases j <;> norm_num [nodes] <;> first | exact h4 | exact h8

/-- `thm:smooth` A common finite mixture component gives exact agreement for any identified statistic. -/
theorem smoothed_identification (d : ℕ) (fin : Bool) (cap : Option ℝ)
    (hc : ∀ M : ℝ, cap = some M → 1 < M) :
    ∃ τ ∈ lawClass d true cap, ∀ μ ∈ lawClass d fin cap, ∀ ν ∈ lawClass d fin cap,
      lawSummary d μ = lawSummary d ν → ∀ e ∈ Ioc (0 : ℝ) 1, ∀ H : Measure ℝ → Y,
        statisticIdentified d (lawClass d fin cap) H →
        H (lawMix μ τ e) = H (lawMix ν τ e) := by
  obtain ⟨ρ,hρ,η,hη,hm,hsix,hne⟩ := bridge_pair d cap hc
  exact ⟨_,lawMix_mem hρ hη (by norm_num : (1/2 : ℝ) ∈ Icc 0 1),
    fun _ hμ _ hν hms _ he _ hh =>
      smoothed_pair hμ hν (finite_lawClass hρ) (finite_lawClass hη) hms hm hsix hne he hh⟩

end RateMoment
