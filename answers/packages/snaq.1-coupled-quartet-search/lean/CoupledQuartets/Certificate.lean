module

public import CoupledQuartets.Envelope
public import CoupledQuartets.Profile
public import CoupledQuartets.Polynomial
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.UniformSpace.HeineCantor

@[expose] public section

noncomputable section

namespace CoupledQuartets


variable {v : ℕ} {q : ℕ}

lemma allocation_continuous (shape : Network v) (b : Bool) (s : QuartetState v)
    (a : Label → Slot) : Continuous fun x : Point v => allocationMass (realize shape x) b s a := by
  cases b
  · simp only [independent_mass]
    apply continuous_finsetProd
    intro i _
    by_cases h : s i = latest s
    · simp only [localWeight,ite_eq_left h]
      exact continuous_apply (A := fun _ : Parameter v => ℝ) (.inr (latest s,a i))
    · simp only [localWeight,ite_eq_right h]
      exact continuous_const
  · simp only [common_alloc]
    apply continuous_finsetSum
    intro j _
    by_cases h : a = sameSlot s j
    · simp only [ite_eq_left h]
      exact continuous_apply (A := fun _ : Parameter v => ℝ) (.inr (latest s,j))
    · simp only [ite_eq_right h]
      exact continuous_const

lemma keep_continuous (shape : Network v) (s : QuartetState v) (a : Label → Slot) (j : Slot) :
    Continuous fun x : Point v => keep (realize shape x) s a j :=
  (continuous_apply (A := fun _ : Parameter v => ℝ) (.inl (latest s,j))).pow _

lemma hit_continuous (shape : Network v) (s : QuartetState v) (a : Label → Slot) (j : Slot)
    (i : Resolution) : Continuous fun y : Point v => hit (realize shape y) s a j i := by
  unfold hit
  by_cases h : pairCount s a j = 0
  · simp only [ite_eq_left h]
    exact continuous_const
  · simp only [ite_eq_right h]
    exact ((continuous_const.sub (keep_continuous shape s a j)).div_const _).mul continuous_const

lemma envelope_continuous (shape : Network v) (b : Bool) (k : ℕ)
    (s : QuartetState v) (i : Resolution) :
    Continuous fun z : Point v × Point v => envelope shape b z.1 z.2 k s i := by
  induction k generalizing s with
  | zero => exact continuous_const
  | succ k ih =>
    by_cases h : (latest s).val = 0
    · simp only [envelope,ite_eq_left h]
      exact continuous_const
    simp only [envelope,ite_eq_right h]
    apply continuous_finsetSum
    intro a _
    have h0 := (hit_continuous shape s a 0 i).comp
      (continuous_snd : Continuous (Prod.snd : Point v × Point v → _))
    have h1 := (hit_continuous shape s a 1 i).comp
      (continuous_snd : Continuous (Prod.snd : Point v × Point v → _))
    have k0 := (keep_continuous shape s a 0).comp
      (continuous_fst : Continuous (Prod.fst : Point v × Point v → _))
    have k1 := (keep_continuous shape s a 1).comp
      (continuous_fst : Continuous (Prod.fst : Point v × Point v → _))
    exact ((allocation_continuous shape b s a).comp continuous_fst).mul
      ((h0.add (k0.mul h1)).add ((k0.mul k1).mul (ih _)))

lemma bound_continuous (shape : Network v) (common : Bool)
    (rows : Fin q → QuartetState v) (c : Counts q) :
    Continuous fun z : Point v × Point v => scoreBound shape common rows c z.1 z.2 := by
  apply (score_continuous c).comp (f := fun z : Point v × Point v =>
    imageBound shape common rows z.1 z.2)
  exact continuous_pi fun k => continuous_pi fun i =>
    envelope_continuous shape common (4*v) (rows k) i

theorem convergence {v q : ℕ} (shape : Network v) (common : Bool)
    (rows : Fin q → QuartetState v) (c : Counts q) (ε : ℝ) (pos : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ l u : Point v, l ∈ unitCube v → u ∈ unitCube v →
      (∀ j, |u j - l j| < δ) →
      |scoreBound shape common rows c u l - scoreBound shape common rows c l u| < ε := by
  have compact : IsCompact (unitCube v) := isCompact_Icc
  have uniform := (compact.prod compact).uniformContinuousOn_of_continuous
    (bound_continuous shape common rows c).continuousOn
  obtain ⟨δ,hδ,H⟩ := Metric.uniformContinuousOn_iff.mp uniform ε pos
  refine ⟨δ,hδ,?_⟩
  intro l u hl hu close
  have d : dist u l < δ :=
    (dist_pi_lt_iff hδ).mpr fun j => by rw [Real.dist_eq];exact close j
  have r := H (u,l) ⟨hu,hl⟩ (l,u) ⟨hl,hu⟩ (by
    rw [Prod.dist_eq]
    exact max_lt d ((dist_comm l u).trans_lt d))
  rw [Real.dist_eq] at r
  exact r

theorem search_certificate {v q : ℕ} (shape : Network v) (common : Bool)
    (rows : Fin q → QuartetState v) (c : Counts q)
    (D : Set (Point v)) (hc : IsCompact D) (hne : D.Nonempty)
    (boxes : Set (Point v × Point v)) (cover : contains D boxes)
    (safe : ∀ m ∈ boxes, m.1 ∈ unitCube v ∧ m.2 ∈ unitCube v)
    (lower upper : ℝ)
    (witness : ∃ z ∈ D, lower ≤ score c (coupled shape common rows z))
    (bound : ∀ m ∈ boxes, scoreBound shape common rows c m.2 m.1 ≤ upper) :
    lower ≤ profile (coupled shape common rows '' D) c ∧
      profile (coupled shape common rows '' D) c ≤ upper := by
  obtain ⟨p,⟨x,hx,rfl⟩,eq,best⟩ := profile_attained _
    (hc.image (coupled_continuous shape common rows)) (hne.image _) c
  obtain ⟨z,hz,hlo⟩ := witness
  obtain ⟨m,hm,le,ge⟩ := cover x hx
  have E := score_enclosure shape common rows c m.1 x m.2 (safe m hm).1 (safe m hm).2 le ge
  rw [← eq]
  exact ⟨hlo.trans (best _ ⟨z,hz,rfl⟩),E.2.trans (bound m hm)⟩

end CoupledQuartets
