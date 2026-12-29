module

public import RareLandscape.KernelProbability

@[expose] public noncomputable section

open RareLandscape Finset Filter
open scoped Topology

namespace RareLandscapeProof

def mixStates {S V : Type*} (C : V → Bool) (η ξ : V → S) (v : V) : S :=
  if C v then ξ v else η v

def colorSwap {S V : Type*} (C : V → Bool) :
    ((V → S) × (V → S)) ≃ ((V → S) × (V → S)) :=
  let f := fun p : (V → S) × (V → S) => (mixStates C p.1 p.2, mixStates C p.2 p.1)
  have h : Function.Involutive f := by
    intro p
    apply Prod.ext <;> funext v <;> cases he : C v <;> simp [f,mixStates,he]
  ⟨f,f,h,h⟩

lemma exchange_mass {S X V : Type*} [Fintype S] [Fintype V] [DecidableEq V]
    (P : Truth S X V) (T : Tree X V) (M : V × V → Matrix S S ℝ)
    (e : V × V) (hreset : ∀ g h, M e g h = P.pi h)
    (C : V → Bool) (hroot : C T.root = false)
    (hC : ∀ f ∈ T.arcs.erase e, C f.1 = C f.2)
    (η ξ : V → S) :
    stateMass P T M T.arcs η * stateMass P T M T.arcs ξ =
      stateMass P T M T.arcs (mixStates C η ξ) *
      stateMass P T M T.arcs (mixStates C ξ η) := by
  simp only [full_mass]
  rw [mul_mul_mul_comm,mul_mul_mul_comm (P.pi (mixStates C η ξ T.root)),
    ← prod_mul_distrib,← prod_mul_distrib]
  congr 1
  · simp [mixStates,hroot]
  refine prod_congr rfl fun f hf => ?_
  by_cases he : f = e
  · subst f
    cases h : C e.2 <;> simp [mixStates,hreset,h,mul_comm]
  have hu := hC f (mem_erase.mpr ⟨he,hf⟩)
  cases h : C f.2 <;> simp [mixStates,hu,h,mul_comm]

lemma reset_independence {S X V : Type*} [Fintype S] [Fintype V] [DecidableEq V]
    (P : Truth S X V) (T : Tree X V) (M : V × V → Matrix S S ℝ)
    (hM : ∀ e ∈ T.arcs, ∀ g, (∑ h, M e g h) = 1)
    (e : V × V) (hreset : ∀ g h, M e g h = P.pi h)
    (C : V → Bool) (hroot : C T.root = false)
    (hC : ∀ f ∈ T.arcs.erase e, C f.1 = C f.2)
    (a b : V) (ha : C a = false) (hb : C b = true) (F G : S → ℝ) :
    stateAverage P T M T.arcs (fun η => F (η a) * G (η b)) =
      stateAverage P T M T.arcs (fun η => F (η a)) *
      stateAverage P T M T.arcs (fun η => G (η b)) := by
  let w := stateMass P T M T.arcs
  have hu : (∑ ξ, w ξ) = 1 := state_total P T M hM
  change (∑ η, w η * (F (η a) * G (η b))) =
    (∑ η, w η * F (η a)) * ∑ ξ, w ξ * G (ξ b)
  conv_lhs => rw [← mul_one (∑ η, _),← hu]
  rw [sum_mul_sum,sum_mul_sum,← Fintype.sum_prod_type',← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (colorSwap C) _ _ ?_
  rintro ⟨η,ξ⟩
  change w η * (F (η a) * G (η b)) * w ξ =
    w (mixStates C η ξ) * F (mixStates C η ξ a) * (w (mixStates C ξ η) * G (mixStates C ξ η b))
  rw [show mixStates C η ξ a = η a by simp [mixStates,ha],
    show mixStates C ξ η b = η b by simp [mixStates,hb],mul_mul_mul_comm (w (mixStates C η ξ))]
  unfold w
  rw [← exchange_mass P T M e hreset C hroot hC]
  ring

lemma single_probability {S X V : Type*} [Fintype S] [Fintype V] [DecidableEq V] [DecidableEq S]
    (P : Truth S X V) (T : Tree X V) (M : V × V → Matrix S S ℝ)
    (hM : ∀ e ∈ T.arcs, ∀ g, (∑ h, M e g h) = 1)
    (hs : ∀ e ∈ T.arcs, ∀ h, (∑ g, P.pi g * M e g h) = P.pi h)
    (v : V) (g : S) :
    stateAverage P T M T.arcs (fun η => if η v = g then 1 else 0) = P.pi g := by
  rw [vertex_kernel P T M hM hs v (fun h => if h = g then 1 else 0) T.arcs
    Subset.rfl (fun _ he _ => he)]
  simp

/-- `lem:reset` A stationary reset bounds the probability that all leaves agree. -/
theorem tree_reset {S X V : Type*} [Fintype S] [Fintype V] [DecidableEq V] [DecidableEq S]
    (P : Truth S X V) (T : Tree X V) (M : V × V → Matrix S S ℝ)
    (hM : ∀ e ∈ T.arcs, ∀ g, (∑ h, M e g h) = 1)
    (hn : ∀ e ∈ T.arcs, ∀ g h, 0 ≤ M e g h)
    (hs : ∀ e ∈ T.arcs, ∀ h, (∑ g, P.pi g * M e g h) = P.pi h)
    (e : V × V) (he : e ∈ T.arcs) (hreset : ∀ g h, M e g h = P.pi h) :
    (∑ g, TreeLaw T P.pi M (fun _ => g)) ≤ ∑ g, P.pi g ^ 2 := by
  obtain ⟨C,hr,_,_,hC,hx⟩ := edge_coloring T e he
  obtain ⟨⟨b,hb⟩,⟨a,ha⟩⟩ := edge_leaves T e he
  have ha' : C (T.leaf a) = false := Bool.eq_false_iff.mpr (mt (hx a).mp ha)
  refine sum_le_sum fun g _ => (probability_constant_le_two P T M hn a b g).trans_eq ?_
  let I := fun h => if h = g then (1:ℝ) else 0
  refine (reset_independence P T M hM e hreset C hr hC _ _ ha' ((hx b).mpr hb) I I).trans ?_
  unfold I
  rw [single_probability P T M hM hs,single_probability P T M hM hs,sq]

end RareLandscapeProof
