module

public import ThresholdCutoff.Inference

@[expose] public section

open ThresholdCutoff Finset

namespace ThresholdCutoffProof


variable {X : Type} {D d : Distance X} {Q R : ThresholdCutoff.Rel X} {a b c e : X}


variable [DecidableEq X] {S : Finset X} {x y : X}

def Full (Q : ThresholdCutoff.Rel X) (S : Finset X) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ e ∈ S, Distinct a b c e → Resolves (Deduce Q) a b c e

theorem cherry_pair (hs : SymmDist D) (h : Sound D (Deduce Q))
    (hx : x ∉ S) (hy : y ∈ S) (ha : a ∈ S) (hb : b ∈ S)
    (hr : Q x y a b) (hc : Full Q S)
    (hgate : ∀ z ∈ S, z ≠ y → z ≠ a → z ≠ b → Display D y a b z ∨ Display D y b a z) :
    ∀ u ∈ S, ∀ v ∈ S, u ≠ y → v ≠ y → u ≠ v → Deduce Q x y u v := by
  have hp : Deduce Q x y a b := .input hr
  have fixed (u) (hu : u ∈ S) (huy : u ≠ y) (hua : u ≠ a) : Deduce Q x y a u := by
    by_cases hub : u = b
    · rwa [hub]
    have hxu : x ≠ u := by rintro rfl; contradiction
    rcases hgate _ hu huy hua hub with hz|hz
    · have hz' := display_derived hs h hz (hc y hy a ha b hb u hu hz.1)
      exact (hp.swap.first hz' hxu).swap
    · have hz' := display_derived hs h hz (hc y hy b hb a ha u hu hz.1)
      exact (hp.flip.swap.flip.swap.second hz' hxu).swap
  intro u hu v hv huy hvy huv
  by_cases hua : u = a
  · subst u; exact fixed _ hv hvy huv.symm
  by_cases hva : v = a
  · subst v; exact (fixed _ hu huy hua).flip.swap.flip
  exact (fixed _ hu huy hua).fan (fixed _ hv hvy hva) huv

omit [DecidableEq X] in
theorem resolve_swap (h : Resolves (Deduce Q) a b c e) : Resolves (Deduce Q) b a c e := by
  rcases h with h|h|h
  · exact .inl h.swap
  · exact .inr (.inr h.flip)
  exact .inr (.inl h.flip)

omit [DecidableEq X] in
theorem resolve_flip (h : Resolves (Deduce Q) a b c e) : Resolves (Deduce Q) c e a b := by
  rcases h with h|h|h
  · exact .inl h.flip
  · exact .inr (.inl h.swap.flip.swap.flip)
  exact .inr (.inr h.flip.swap.flip.swap.flip)

theorem cherry_extend (hy : y ∈ S) (hc : Full Q S)
    (hp : ∀ u ∈ S, ∀ v ∈ S, u ≠ y → v ≠ y → u ≠ v → Deduce Q x y u v) :
    Full Q (insert x S) := by
  have front (u v w : X) (hu : u ∈ S) (hv : v ∈ S) (hw : w ∈ S)
      (he : Distinct x u v w) : Resolves (Deduce Q) x u v w := by
    unfold Distinct at he
    by_cases huy : u = y
    · subst u; exact .inl (hp _ hv _ hw (by grind) (by grind) (by grind))
    by_cases hvy : v = y
    · subst v; exact .inr (.inl (hp _ hu _ hw (by grind) (by grind) (by grind)))
    by_cases hwy : w = y
    · subst w; exact .inr (.inr (hp _ hu _ hv (by grind) (by grind) (by grind)))
    rcases hc _ hy _ hu _ hv _ hw (by unfold Distinct; grind) with hz|hz|hz
    · exact .inl ((hp _ hu _ hv huy hvy (by grind)).swap.third hz (by grind))
    · exact .inr (.inl ((hp _ hv _ hu hvy huy (by grind)).swap.third hz (by grind)))
    exact .inr (.inr ((hp _ hw _ hu hwy huy (by grind)).swap.third hz (by grind)))
  intro a ha b hb c hc' e he hd
  simp only [mem_insert] at ha hb hc' he
  by_cases h₁ : a = x
  · subst a; exact front _ _ _ (by unfold Distinct at hd; grind)
      (by unfold Distinct at hd; grind) (by unfold Distinct at hd; grind) hd
  by_cases h₂ : b = x
  · subst b; exact resolve_swap (front _ _ _ (by grind) (by unfold Distinct at hd; grind)
      (by unfold Distinct at hd; grind) (by unfold Distinct at *; grind))
  by_cases h₃ : c = x
  · subst c; exact resolve_flip (front _ _ _ (by unfold Distinct at hd; grind) (by grind)
      (by grind) (by unfold Distinct at *; grind))
  by_cases h₄ : e = x
  · subst e; exact resolve_flip (resolve_swap (front _ _ _ (by grind) (by grind) (by grind)
      (by unfold Distinct at *; grind)))
  exact hc _ (ha.resolve_left h₁) _ (hb.resolve_left h₂) _ (hc'.resolve_left h₃)
    _ (he.resolve_left h₄) hd

theorem cherry_full (hs : SymmDist D) (h : Sound D (Deduce Q))
    (hc : Cherry D Q S) : Full Q S := by
  induction hc with
  | @base S hn =>
    intro a ha b hb c hc e he hd
    have hs : ({a,b,c,e} : Finset X) ⊆ S := by
      exact insert_subset ha (insert_subset hb (insert_subset hc (singleton_subset_iff.mpr he)))
    have hm := card_le_card hs
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hd
    simp [h₁,h₂,h₃,h₄,h₅,h₆] at hm
    omega
  | step _ hx hy ha hb hr hg ih =>
    exact cherry_extend hy ih (cherry_pair hs h hx hy ha hb hr ih hg)

theorem cherry_mono (h : ∀ a b c e, Q a b c e → R a b c e)
    (hc : Cherry D Q S) : Cherry D R S := by
  induction hc with
  | base hn => exact .base hn
  | step _ hx hy ha hb hr hg ih => exact .step ih hx hy ha hb (h _ _ _ _ hr) hg

/-- A cherry certificate suffices for complete dyadic recovery. -/
theorem cherry_recovery {X : Type} [Fintype X] [DecidableEq X] (D : Distance X)
    (Q : ThresholdCutoff.Rel X) (hs : SymmDist D) (ht : TreeIneq D)
    (h : Sound D Q) (hc : Cherry D Q Finset.univ) :
    Complete Q ∧ ¬ Conflict Q ∧ Deduce Q = Display D := by
  have hd := closure_sound D Q hs ht h
  have ha : Complete Q := fun a b c e he =>
    cherry_full hs hd hc _ (mem_univ _) _ (mem_univ _) _ (mem_univ _) _ (mem_univ _) he
  exact ⟨ha,no_conflict hd,closure_exact hs hd ha⟩

end ThresholdCutoffProof
