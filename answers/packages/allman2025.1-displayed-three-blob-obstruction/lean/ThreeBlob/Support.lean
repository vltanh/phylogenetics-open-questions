module

public import ThreeBlob.MetricDefs
public import ThreeBlob.Regions

@[expose] public section

noncomputable section

open Finset Relation
open scoped Classical

namespace ThreeBlob

namespace Network

variable {V E : Type*} {N : Network V E} {u v x y z : V}
  {i j k : Port} {s t : V → Bool}

/-- `lem:local` At a closed fork each arm depends on a separate set of choices. -/
theorem locality (hstar : N.Star) :
    ∃ χ : V → Port, ∀ a s t, (∀ w, χ w = a → s w = t w) →
      ∀ e, N.arm s a e ↔ N.arm t a e := by
  obtain ⟨v,i,j,h,hc⟩ := hstar
  obtain ⟨k,hki,hkj⟩ := third_port h.ne
  have hk : ¬ N.Reach v (N.tip k) := fun hx => (h.pair_only hx).elim hki hkj
  let A := fun (a : Port) (w : V) => N.Reach v w ∧ w ≠ v ∧ N.Reach w (N.tip a)
  let m := fun x => if A i x then i else if A j x then j else k
  refine ⟨m,?_⟩
  intro a s t he e
  rcases ports h.ne hki hkj a with rfl | rfl | rfl
  · exact h.inner_ext hc hk (fun x hw hn ha => he x (ite_eq_left ⟨hw,hn,ha⟩))
  · refine h.symm.inner_ext hc hk ?_
    intro w hw hn ha
    have h₁ : ¬A i w := fun hi => h.ne (h.single hw hn hi.2.2 ha)
    apply he w
    simp only [m,ite_eq_right h₁,ite_eq_left (show A a w from ⟨hw,hn,ha⟩)]
  refine h.outer_ext hc hk ?_
  intro w hw
  have hn (d : Port) : ¬A d w := by
    rintro ⟨hu,hne,_⟩
    rcases hw with hw | hw
    · exact hk (hu.trans hw)
    exact (rank_lt hu hne.symm).not_ge (rank_le hw)
  apply he w
  simp only [m,ite_eq_right (hn i),ite_eq_right (hn j)]

/-- `lem:local` Independent specification of the arm edge sets is possible. -/
theorem recombine (hstar : N.Star) (q : Port → V → Bool) :
    ∃ s, ∀ i e, N.arm s i e ↔ N.arm (q i) i e := by
  obtain ⟨χ,hχ⟩ := locality hstar
  exact ⟨fun w => q (χ w) w, fun i => hχ i _ _ fun w hw => by rw [hw]⟩

variable [Fintype E] {l : E → ℝ}

/-- `lem:support` The indexed arm is a function of the distance triple. -/
theorem observable (N : Network V E) (l : E → ℝ) (s : V → Bool) (a : Port) :
    observedArm (N.observations l s) a = N.Length l s a := by
  simp only [observedArm,observations,distance_recovery]
  fin_cases a <;> rfl

/-- `thm:detect` A trivial center gives all combinations of observed pairs. -/
theorem rectangular_of_star (hs : N.Star) (l : E → ℝ) :
    Rectangular (Set.range (N.observations l)) := by
  rintro i j hn _ ⟨s,rfl⟩ _ ⟨t,rfl⟩
  let q := fun a : Port => if a = i then s else t
  obtain ⟨u,hu⟩ := recombine hs q
  have he (a : Port) : N.ArmEdges u a = N.ArmEdges (q a) a := by
    ext e
    simp [ArmEdges,hu a]
  refine ⟨_,⟨u,rfl⟩,?_⟩
  rw [observable,observable,observable,observable]
  simp [Length,he,q,hn.symm]

/-- `thm:detect` A changing tree arc forbids a pair of arm values under separation. -/
theorem arms_relabel {e : E} (h : N.Moves e i j) (ht : N.TreeArc e)
    (hc : N.Separated l) : ¬Rectangular (Set.range (N.observations l)) := by
  obtain ⟨hn,⟨s,hs⟩,⟨t,ht'⟩⟩ := h
  intro h
  obtain ⟨_,⟨u,rfl⟩,hu,hv⟩ := h i j hn _ ⟨s,rfl⟩ _ ⟨t,rfl⟩
  rw [observable,observable] at hu hv
  exact arm_disjoint hn (hc e ht i s u hu.symm hs) (hc e ht j t u hv.symm ht')

variable [Fintype V] {w : (V → Bool) → ℝ}

/-- `lem:support` Positive switching weights give the full observation range. -/
theorem support_range (N : Network V E) (hp : ∀ s, 0 < w s) (l : E → ℝ) :
    N.support l w = Set.range (N.observations l) := by
  ext d
  constructor
  · intro h
    change 0 < N.law l w d at h
    by_contra hn
    have he : ∀ s, N.observations l s ≠ d := fun s hs => hn ⟨s,hs⟩
    exact h.ne (by simp [law,he])
  rintro ⟨s,rfl⟩
  change 0 < ∑ t, if N.observations l t = N.observations l s then w t else 0
  refine sum_pos' (fun i _ => ?_) ⟨s, mem_univ _,?_⟩
  · split
    · exact (hp _).le
    exact le_rfl
  simp [hp s]

/-- `thm:detect` The support criterion characterizes a trivial center under separation. -/
theorem detects (N : Network V E) (hp : ∀ s, 0 < w s) (hc : N.Separated l) :
    Rectangular (N.support l w) ↔ N.Star := by
  rw [support_range N hp]
  refine ⟨fun h => ?_,fun hs => rectangular_of_star hs l⟩
  by_contra hn
  obtain ⟨e,i,j,he,hm⟩ := move_of_not_star hn
  exact arms_relabel hm he hc h

end Network

end ThreeBlob
