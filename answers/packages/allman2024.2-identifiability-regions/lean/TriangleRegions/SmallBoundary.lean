module

public import TriangleRegions.Identified

@[expose] public section

noncomputable section
namespace TriangleRegions
open scoped Classical

open Filter Set Topology

namespace Small

namespace Point

variable {z : Point}

theorem sNecessary (s : boundary inS identifiedS z) : z.sFront := by
  obtain ⟨v,y,n⟩ := s
  have h := mem_closure_iff_frequently.mp y
  have k := mem_closure_iff_frequently.mp n
  have f : ∃ᶠ w in 𝓝 z, 0 ≤ I w.ρ w.A ∧ 0 ≤ I w.ρ w.B :=
    h.mono fun w a => (identifiedS_iff a.1).mp a.2
  have a : ContinuousAt (fun w : Point => I w.ρ w.A) z := by unfold I ρ A; fun_prop
  have b : ContinuousAt (fun w : Point => I w.ρ w.B) z := by unfold I ρ B; fun_prop
  have l : 0 ≤ I z.ρ z.A := by
    by_contra! p
    obtain ⟨w,⟨r,_⟩,t⟩ := (f.and_eventually (a.eventually_lt continuousAt_const p)).exists
    exact t.not_ge r
  have r : 0 ≤ I z.ρ z.B := by
    by_contra! p
    obtain ⟨w,⟨_,r⟩,t⟩ := (f.and_eventually (b.eventually_lt continuousAt_const p)).exists
    exact t.not_ge r
  refine ⟨l,r,?_⟩
  by_contra! e
  obtain ⟨w,⟨u,p⟩,i,j⟩ := (k.and_eventually ((continuousAt_const.eventually_lt a (l.lt_of_ne e.1.symm)).and
    (continuousAt_const.eventually_lt b (r.lt_of_ne e.2.symm)))).exists
  exact p ((identifiedS_iff u).mpr ⟨i.le,j.le⟩)

theorem aNecessary (s : boundary inA identifiedA z) : z.aFront := by
  obtain ⟨v,y,n⟩ := s
  have h := mem_closure_iff_frequently.mp y
  have k := mem_closure_iff_frequently.mp n
  have u : ContinuousAt Point.ρ z := by unfold ρ; fun_prop
  have a : ContinuousAt Point.A z := by unfold A; fun_prop
  have b : ContinuousAt (fun w : Point => V w.ρ w.B w.A) z := by
    unfold V Small.n ρ B A
    fun_prop
  have f : ∃ᶠ w in 𝓝 z, 1 < w.ρ ∧ (1 ≤ w.A ∨ V w.ρ w.B w.A ≤ 0) :=
    h.mono fun _ a => (identifiedA_iff a.1).mp a.2
  have d : ¬ (z.A < 1 ∧ 0 < V z.ρ z.B z.A) := by
    rintro ⟨l,p⟩
    obtain ⟨w,⟨_,t⟩,i,j⟩ := (f.and_eventually ((a.eventually_lt continuousAt_const l).and
      (positive_near p b))).exists
    exact t.elim i.not_ge j.not_ge
  have g : 1 < z.ρ := by
    rcases lt_trichotomy z.ρ 1 with l|e|p
    · obtain ⟨w,⟨i,_⟩,j⟩ := (f.and_eventually (u.eventually_lt continuousAt_const l)).exists
      exact (i.not_gt j).elim
    · exact (d ⟨(v.unit e).1,(v.unit e).2.1⟩).elim
    exact p
  have e : ∃ᶠ w in 𝓝 z, w.A < 1 ∧ 0 < V w.ρ w.B w.A := by
    apply (k.and_eventually (continuousAt_const.eventually_lt u g)).mono
    rintro w ⟨⟨l,r⟩,i⟩
    by_contra! t
    apply r
    rw [identifiedA_iff l]
    exact ⟨i,or_iff_not_imp_left.mpr fun j => t (not_le.mp j)⟩
  have nonneg : 0 ≤ V z.ρ z.B z.A := by
    by_contra! i
    obtain ⟨w,⟨_,l⟩,r⟩ := (e.and_eventually (b.eventually_lt continuousAt_const i)).exists
    exact l.not_gt r
  have i : z.A < 1 := by
    rcases lt_trichotomy z.A 1 with l|m|r
    · exact l
    · exact (nonneg.not_gt (v.anomaly g m)).elim
    obtain ⟨w,⟨l,_⟩,j⟩ := (e.and_eventually (continuousAt_const.eventually_lt a r)).exists
    exact (l.not_gt j).elim
  exact ⟨g,i,le_antisymm (not_lt.mp fun p => d ⟨i,p⟩) nonneg⟩

theorem aFront.gap (s : z.aFront) : 1-z.ρ*z.A ≠ 0 := by
  intro h
  have e := s.2.2
  have u := sub_eq_zero.mp h
  unfold V Small.n at e
  rw [h,← u] at e
  linarith [sq_pos_of_pos (sub_pos.mpr s.2.1)]

end Point

theorem boundary_push {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {p : X} {domain : X → Prop} {range test : Y → Prop}
    (h : ∀ x, domain x → range (f x)) (c : ContinuousAt f p)
    (s : boundary domain (fun x => test (f x)) p) : boundary range test (f p) := by
  simp only [boundary,mem_closure_iff_frequently,mem_ofPred_eq] at s ⊢
  exact ⟨h p s.1,c.tendsto.frequently (s.2.1.mono fun x z => ⟨h x z.1,z.2⟩),
    c.tendsto.frequently (s.2.2.mono fun x z => ⟨h x z.1,z.2⟩)⟩

theorem boundary_shrink {X : Type} [TopologicalSpace X] {p : X} {domain test : X → Prop}
    (h : domain p) (v : test p) (f : ℝ → X) (e : f 1 = p) (c : Continuous f)
    (z : ∀ t, 0 < t → t < 1 → domain (f t) ∧ ¬ test (f t)) :
    boundary domain test p := by
  refine ⟨h,subset_closure ⟨h,v⟩,?_⟩
  have a : Tendsto f (𝓝[<] 1) (𝓝 p) := by rw [← e]; exact c.continuousWithinAt
  apply isClosed_closure.mem_of_tendsto a
  have b : ∀ᶠ t in 𝓝[<] (1:ℝ), 0 < t :=
    (positive_near (f:=id) (x:=(1:ℝ)) zero_lt_one continuousAt_id).filter_mono nhdsWithin_le_nhds
  exact (b.and eventually_mem_nhdsWithin).mono fun t w => subset_closure (z t w.1 w.2)

end Small

end TriangleRegions
