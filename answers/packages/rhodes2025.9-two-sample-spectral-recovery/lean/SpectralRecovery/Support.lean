module

public import SpectralRecovery.Clock

set_option autoImplicit false

@[expose] public section

namespace SpectralRecovery
noncomputable section
open scoped Classical

open Kernel

variable {E F : Type*} [Fintype E] [Fintype F]

theorem rate_occurs (P : E → ExpEdge) (Q : F → ExpEdge)
    (hP : ∀ i, (P i).Valid) (hQ : ∀ j, (Q j).Valid) (he : spectrum P = spectrum Q)
    (i : E) : (P i).rate ∈ profileRates Q := by
  let r := (P i).rate
  obtain ⟨x,hx,_,hn⟩ := active_point_before (P i) (hP i)
    (profileEndpoints P ∪ profileEndpoints Q) ((P i).birth + 1) (by linarith)
  have hr : r ∈ profileRates P ∪ profileRates Q := Finset.mem_union_left _ (rate_mem_profileRates P i)
  have hc := equal_density_rate_coefficients P Q (spectrum_density P Q hP hQ he) hn r hr
  have hp : 0 < rateCoefficient P r x := by
    apply Finset.sum_pos'
    · intro j _
      unfold ExpEdge.coeff
      split_ifs <;> first | exact (hP j).2.1.le | exact le_rfl
    exact ⟨i,Finset.mem_univ _,by simpa [r,ExpEdge.coeff,hx] using (hP i).2.1⟩
  by_contra h
  have hm (j : F) : (Q j).rate ≠ r := fun eq =>
    h (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,eq⟩)
  rw [hc] at hp
  simp [rateCoefficient,hm] at hp

/-- `thm:invariant` The pair law identifies the set of positive population rates with no requirement that populations have different rates. -/
theorem same_rates (P : E → ExpEdge) (Q : F → ExpEdge)
    (hP : ∀ i, (P i).Valid) (hQ : ∀ j, (Q j).Valid) (he : spectrum P = spectrum Q) :
    profileRates P = profileRates Q := by
  ext r
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact rate_occurs P Q hP hQ he i
  intro h
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
  exact rate_occurs Q P hQ hP he.symm j

namespace Dated

variable (G : Dated E)

theorem fixed_mixing {q : ℝ} (hq : q < 1) (hG : G.Fixed q) : G.Mixing := by
  intro t ha ht
  cases he : G.event t with
  | split c l r γ ρ =>
      change ρ < 1
      rw [hG t ha ht c l r γ ρ he]
      exact hq
  | join => trivial

theorem unary_visible (hr : G.Reduced) (t : ℝ) (ht : 0 < t) (ha : t ∈ ages G.birth)
    (c p : E) (he : G.event t = Event.join {c} p) :
    spectrum G.records (G.rate c) t ≠ 0 := by
  have hi := G.inputs t ha ht
  have ho := G.outputs t ha ht
  rw [he] at hi ho
  have hd (i : E) : G.death i = some t ↔ i = c := by
    change ({c} : Finset E) = _ at hi
    rw [← (show i ∈ ({c} : Finset E) ↔ i = c from Finset.mem_singleton), hi]
    simp [oldEdges]
  have hb (i : E) : G.birth i = t ↔ i = p := by
    change ({p} : Finset E) = _ at ho
    rw [← (show i ∈ ({p} : Finset E) ↔ i = p from Finset.mem_singleton), ho]
    simp [newEdges]
  have hn := hr t ha ht c p he
  unfold spectrum
  rw [Finset.sum_eq_single_of_mem c (Finset.mem_univ _)]
  · have hc : (G.records c).death = some t := (hd c).mpr rfl
    rw [death_jump _ (G.record_valid c) hc, ite_eq_left (show (G.records c).rate = G.rate c from rfl)]
    exact neg_ne_zero.mpr (G.record_valid c).2.1.ne'
  intro i _ hne
  by_cases h : i = p
  · subst i
    exact ite_eq_right (Ne.symm hn)
  have h₁ : (G.records i).birth ≠ t := fun eq => h ((hb i).mp eq)
  have h₂ : (G.records i).death ≠ some t := fun eq => hne ((hd i).mp eq)
  simp [ExpEdge.jump,h₁,h₂]

theorem visible_age (hm : G.Mixing) (hr : G.Reduced) (t : ℝ) :
    t ∈ ages G.birth ↔ t = 0 ∨ ∃ r, spectrum G.records r t ≠ 0 := by
  constructor
  · intro ha
    by_cases h : t = 0
    · exact Or.inl h
    have ht : 0 < t := by
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
      exact lt_of_le_of_ne (G.start i) (Ne.symm h)
    right
    by_contra! hz
    have hzero : jumpMass G.records t = 0 := by
      rw [jump_mass_formula _ _ _ (Finset.Subset.refl _)]
      simp [hz]
    cases he : G.event t with
    | split c l r γ ρ =>
        exact ((G.hybrid_detection t ht).mpr
          ⟨⟨ha,ht,c,l,r,γ,ρ,he⟩,hm t ha ht⟩).ne hzero
    | join C p =>
        have hv := G.valid t ha ht
        rw [he] at hv
        obtain ⟨c,hc⟩ := hv
        have hc' : C = {c} := by
          ext i
          rw [Finset.mem_singleton]
          constructor
          · intro hi
            by_contra hn
            exact ((G.join_positive hm t ht ha C p he).mpr ⟨i,hi,c,hc,hn⟩).ne' hzero
          intro h'
          exact h'.symm ▸ hc
        subst C
        exact G.unary_visible hr t ht ha c p he (hz _)
  rintro (rfl | ⟨r,h⟩)
  · exact G.zero_age
  by_contra hn
  exact h (spectrum_outside _ _ _ (by rwa [G.endpoints]))

theorem equal_ages (H : Dated F) (hm : G.Mixing) (hn : H.Mixing)
    (hr : G.Reduced) (hs : H.Reduced) (he : spectrum G.records = spectrum H.records) :
    ages G.birth = ages H.birth := by
  ext t
  rw [G.visible_age hm hr,H.visible_age hn hs,he]

theorem output_count (t : ℝ) (ha : t ∈ ages G.birth) :
    (newEdges G.birth t).card = if G.HybridAge t then 2 else 1 := by
  by_cases h : t = 0
  · subst t
    have he : newEdges G.birth 0 = {G.leaf} := by ext i; simp [newEdges,G.source]
    simp [he,HybridAge]
  have ht : 0 < t := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    exact lt_of_le_of_ne (G.start i) (Ne.symm h)
  rw [← G.outputs t ha ht]
  have hv := G.valid t ha ht
  cases he : G.event t with
  | join C p => simp [Event.outputs,HybridAge,he]
  | split c l r γ ρ =>
      rw [he] at hv
      simp [Event.outputs,HybridAge,he,ha,ht,Finset.card_pair hv.1]

theorem count_formula : Fintype.card E =
    ∑ t ∈ ages G.birth, if G.HybridAge t then 2 else 1 := by
  have h := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := ages G.birth)
    (g := G.birth) (fun i _ => G.birth_age i) (fun _ => 1 : E → ℕ)
  simp only [Finset.sum_const,smul_eq_mul,mul_one,Finset.card_univ] at h
  rw [←h]
  exact Finset.sum_congr rfl (fun t ht => G.output_count t ht)

/-- `thm:detection` All ages and the exact number of edges are identifiable in every reduced mixing history, with no supplied size bound. -/
theorem same_size (H : Dated F) (hm : G.Mixing) (hn : H.Mixing)
    (hr : G.Reduced) (hs : H.Reduced) (he : spectrum G.records = spectrum H.records) :
    ages G.birth = ages H.birth ∧ Fintype.card E = Fintype.card F := by
  have ha := G.equal_ages H hm hn hr hs he
  refine ⟨ha,?_⟩
  rw [G.count_formula,H.count_formula,ha]
  simp only [(G.same_event_ages H hm hn he).1]

end Dated

end
end SpectralRecovery
