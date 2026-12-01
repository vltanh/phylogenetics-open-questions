module

public import MuFingerprint.Defs

@[expose] public section

namespace MuFingerprint

variable {β γ η : Type*} [DecidableEq β] [DecidableEq γ] [DecidableEq η]

/-- Lemma 4.1: the chosen formula is exactly multiset symmetric difference. -/
theorem distance_eq_symmetric_difference (s t : Multiset β) :
    distance s t = (s - t).card + (t - s).card := by
  have hs := congrArg Multiset.card (Multiset.sub_add_inter s t)
  have ht := congrArg Multiset.card (Multiset.sub_add_inter t s)
  simp only [Multiset.card_add] at hs ht
  rw [Multiset.inter_comm t s] at ht
  dsimp [distance]
  omega

/-- Lemma 4.1: deterministic contraction under every map, whether or not it
has collisions. It is the reason that the algorithm can only underestimate. -/
theorem distance_map_le (s t : Multiset β) (f : β → γ) :
    distance (s.map f) (t.map f) ≤ distance s t := by
  have h : (s ∩ t).map f ≤ s.map f ∩ t.map f :=
    Multiset.le_inter (Multiset.map_le_map Multiset.inter_le_left)
      (Multiset.map_le_map Multiset.inter_le_right)
  have hc : (s ∩ t).card ≤ (s.map f ∩ t.map f).card := by
    simpa using Multiset.card_le_card h
  simp only [distance, Multiset.card_map]
  omega

/-- Lemma 4.2: injectivity is needed only on the observed support. -/
theorem distance_map_eq_of_injOn (s t : Multiset β) (f : β → γ)
    (hf : Set.InjOn f {x | x ∈ s ∨ x ∈ t}) :
    distance (s.map f) (t.map f) = distance s t := by
  classical
  rcases isEmpty_or_nonempty β with hβ | hβ
  · letI := hβ
    have hs : s = 0 := Subsingleton.elim _ _
    have ht : t = 0 := Subsingleton.elim _ _
    simp [hs, ht, distance]
  · letI := hβ
    let g := Function.invFunOn f {x | x ∈ s ∨ x ∈ t}
    have hg : ∀ x, x ∈ s ∨ x ∈ t → g (f x) = x := hf.leftInvOn_invFunOn
    have hs : (s.map f).map g = s := by
      rw [Multiset.map_map]
      calc
        s.map (g ∘ f) = s.map id :=
          Multiset.map_congr rfl (fun x hx => hg x (Or.inl hx))
        _ = s := Multiset.map_id s
    have ht : (t.map f).map g = t := by
      rw [Multiset.map_map]
      calc
        t.map (g ∘ f) = t.map id :=
          Multiset.map_congr rfl (fun x hx => hg x (Or.inr hx))
        _ = t := Multiset.map_id t
    apply Nat.le_antisymm (distance_map_le s t f)
    simpa [hs, ht] using distance_map_le (s.map f) (t.map f) g

/-- Lemma 4.3: retaining extra fingerprint coordinates can only improve the
lower bound; this is valid for every deterministic choice of weights. -/
theorem distance_refinement (s t : Multiset β) (h : β → γ) (p : γ → η) :
    distance (s.map (p ∘ h)) (t.map (p ∘ h)) ≤ distance (s.map h) (t.map h) := by
  simpa only [Multiset.map_map] using distance_map_le (s.map h) (t.map h) p

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- Corollary 4.4: the network-distance output is always a lower bound. -/
theorem estimate_le_true {m n Q t : ℕ} (N : Network α m) (N' : Network α n)
    (W : Fin t → Sample α Q) : estimatedDistance N N' W ≤ muDistance N N' := by
  exact distance_map_le (vectors N) (vectors N') (fun v => fingerprint v W)

/-- Corollary 4.4, refinement for any subset or ordered selection of coordinates. -/
theorem estimate_refines {m n Q s t : ℕ} (N : Network α m) (N' : Network α n)
    (W : Fin t → Sample α Q) (ρ : Fin s → Fin t) :
    estimatedDistance N N' (fun j => W (ρ j)) ≤ estimatedDistance N N' W := by
  exact distance_refinement (vectors N) (vectors N')
    (fun v => fingerprint v W) (fun z j => z (ρ j))

end MuFingerprint
