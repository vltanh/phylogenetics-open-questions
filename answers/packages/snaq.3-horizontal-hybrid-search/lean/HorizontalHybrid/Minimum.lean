module

public import HorizontalHybrid.Scores

set_option autoImplicit false

@[expose] public section

namespace HorizontalHybrid
noncomputable section
open Finset

variable {K m r M : ℕ} {a L b w v u s t : ℝ} {x y : Parameters m r} {i : Fin 3}
  {p p' q q' : QRow}

open Filter Topology

abbrev Coordinates (m r : ℕ) := (Fin m → ℝ) × (Fin r → ℝ)

def pack (p : Coordinates m r) : Parameters m r := ⟨p.1,p.2⟩

lemma score_continuous {c : QuartetTable K} (law : CFCertificate K m r M a L)
    (hc : IsCF K c) :
    ContinuousOn (fun p : Coordinates m r => deviance K c (law.cf (pack p)))
      {p | InBox a L (pack p)} := by
  intro p hp
  let w := 300 * (K : ℝ) * Real.exp (6 * (M : ℝ) * L)
  have u : Continuous (fun q : Coordinates m r => w * gap (pack q) (pack p)) := by
    unfold gap pack
    fun_prop
  rw [ContinuousWithinAt,tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (g := fun _ => 0) (h := fun q => w * gap (pack q) (pack p)) ?_
    (Eventually.of_forall (fun _ => dist_nonneg)) ?_
  · have v : w * gap (pack p) (pack p) = 0 := by simp [gap]
    rw [← v]
    exact (u.tendsto p).mono_left nhdsWithin_le_nhds
  exact eventually_mem_nhdsWithin.mono (fun x h => by
    rw [Real.dist_eq]
    exact score_lip law hc h hp)

def InRanges (S B : Set ℝ) (x : Parameters m r) :=
  (∀ i, x.length i ∈ S) ∧ (∀ i, x.inheritance i ∈ B)

lemma compact_min {c : QuartetTable K} (law : CFCertificate K m r M a L)
    (hc : IsCF K c) {S B : Set ℝ} (cs : IsCompact S) (cb : IsCompact B)
    (ns : S.Nonempty) (nb : B.Nonempty) (hs : S ⊆ Set.Icc a L) (hb : B ⊆ Set.Icc 0 1) :
    ∃ x : Parameters m r, InRanges S B x ∧ ∀ y : Parameters m r, InRanges S B y →
      deviance K c (law.cf x) ≤ deviance K c (law.cf y) := by
  let D := Set.prod {p : Fin m → ℝ | ∀ i, p i ∈ S} {p : Fin r → ℝ | ∀ i, p i ∈ B}
  have comp : IsCompact D :=
    IsCompact.prod (isCompact_pi_infinite (s := fun _ : Fin m => S) (fun _ => cs))
      (isCompact_pi_infinite (s := fun _ : Fin r => B) (fun _ => cb))
  obtain ⟨s,vs⟩ := ns
  obtain ⟨b,vb⟩ := nb
  have ne : D.Nonempty := ⟨(fun _ => s,fun _ => b),fun _ => vs,fun _ => vb⟩
  have sub : D ⊆ {p | InBox a L (pack p)} :=
    fun _ d => ⟨fun i => hs (d.1 i),fun j => hb (d.2 j)⟩
  obtain ⟨p,d,w⟩ := comp.exists_isMinOn ne ((score_continuous law hc).mono sub)
  refine ⟨pack p,d,?_⟩
  rintro ⟨y,f⟩ q
  exact w (a := (y,f)) q

lemma family_min {T : Type*} [Fintype T] [Nonempty T] {c : QuartetTable K}
    (model : ComponentModels T K M a L) (hc : IsCF K c) {S B : Set ℝ}
    (cs : IsCompact S) (cb : IsCompact B) (ns : S.Nonempty) (nb : B.Nonempty)
    (hs : S ⊆ Set.Icc a L) (hb : B ⊆ Set.Icc 0 1) :
    ∃ t : T, ∃ x : Parameters (model.m t) (model.r t), InRanges S B x ∧
      ∀ u : T, ∀ y : Parameters (model.m u) (model.r u), InRanges S B y →
      deviance K c ((model.law t).cf x) ≤ deviance K c ((model.law u).cf y) := by
  choose x h d using fun t => compact_min (model.law t) hc cs cb ns nb hs hb
  obtain ⟨t,_,w⟩ := exists_min_image univ
    (fun t => deviance K c ((model.law t).cf (x t))) univ_nonempty
  exact ⟨t,x t,h t,fun u y b => (w u (mem_univ _)).trans (d u y b)⟩

end
end HorizontalHybrid
