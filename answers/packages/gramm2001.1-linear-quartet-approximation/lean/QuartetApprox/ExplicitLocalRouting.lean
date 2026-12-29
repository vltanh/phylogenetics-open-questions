module
public import QuartetApprox.ComputableContext
@[expose] public section
namespace QuartetApprox

/-- The executable local projection, with the actual lower subtree deciding
whether the third requested label is represented by the marker. -/
def localRoute (G : Finset Nat) (below : Tree Nat) (r : Request Nat) : Option (Request (Option Nat)) :=
  if r.close₁∈G then
    if r.close₂∈G then
      if r.far∈G then some (mapRequest some r)
      else if r.far∈labels below then some (mapRequest (missingMap r.far) r) else none
    else if r.far∈G then
      if r.close₂∈labels below then some (mapRequest (missingMap r.close₂) r) else none
    else none
  else if r.close₂∈G then
    if r.far∈G then
      if r.close₁∈labels below then some (mapRequest (missingMap r.close₁) r) else none
    else none
  else none

theorem explicit_missing_route (C Wref : Tree (Option Nat)) (G : Finset Nat) (below : Tree Nat)
    (hole : (labels C).count none=1)
    (same : (labels Wref).Perm (none::G.toList.map some))
    (unique : (labels (plug C (plug Wref below))).Nodup) (r : Request Nat) (z : Nat)
    (hz : z=r.close₁ ∨ z=r.close₂ ∨ z=r.far) (missing : z∉G)
    (others : ∀ a, a=r.close₁ ∨ a=r.close₂ ∨ a=r.far → a≠z → a∈G)
    (W : Tree (Option Nat)) (hW : (labels W).Perm (none::G.toList.map some)) :
    tripleLoss (plug C (plug W below)) [r]=
      if z∈labels below then tripleLoss W [mapRequest (missingMap z) r]
      else tripleLoss (plug C (plug Wref below)) [r] := by
  by_cases hbelow : z∈labels below
  · simpa only [ite_eq_left hbelow] using
      missing_below_request C Wref G below hole same unique r z missing hbelow others W hW
  · simpa only [ite_eq_right hbelow] using
      missing_outside_request C Wref G below hole same unique r z hz missing hbelow others W hW

/-- The actual local constructor has exactly the same loss as its surrounding
marked context, including every fixed and lower-marker case. -/
theorem localRoute_correct (C Wref : Tree (Option Nat)) (G : Finset Nat) (below : Tree Nat)
    (hole : (labels C).count none=1)
    (same : (labels Wref).Perm (none::G.toList.map some))
    (unique : (labels (plug C (plug Wref below))).Nodup) (r : Request Nat)
    (W : Tree (Option Nat)) (hW : (labels W).Perm (none::G.toList.map some)) :
    tripleLoss (plug C (plug W below)) [r]=
      match localRoute G below r with
      | none => tripleLoss (plug C (plug Wref below)) [r]
      | some q => tripleLoss W [q] := by
  have hfilter : G.filter (fun x => queryColor r x≠.empty)=
      ({r.close₁,r.close₂,r.far} : Finset Nat).filter (fun x => x∈G) := by
    ext x
    simp [queryColor_nonempty_iff,and_comm]
  have fixed : (G.filter (fun x => queryColor r x≠.empty)).card≤1 →
      tripleLoss (plug C (plug W below)) [r]=tripleLoss (plug C (plug Wref below)) [r] :=
    small_group_fixed C W Wref G below r hW same
  by_cases h1 : r.close₁∈G
  · by_cases h2 : r.close₂∈G
    · by_cases h3 : r.far∈G
      · simpa only [localRoute,ite_eq_left h1,ite_eq_left h2,ite_eq_left h3] using
          all_group_request C Wref G below hole same unique r h1 h2 h3 W
      · have h := explicit_missing_route C Wref G below hole same unique r r.far (Or.inr (Or.inr rfl)) h3
          (by intro a ha hne; rcases ha with rfl | rfl | rfl <;> simp_all) W hW
        by_cases hbelow : r.far∈labels below <;> simpa [localRoute,h1,h2,h3,hbelow] using h
    · by_cases h3 : r.far∈G
      · have h := explicit_missing_route C Wref G below hole same unique r r.close₂ (Or.inr (Or.inl rfl)) h2
          (by intro a ha hne; rcases ha with rfl | rfl | rfl <;> simp_all) W hW
        by_cases hbelow : r.close₂∈labels below <;> simpa [localRoute,h1,h2,h3,hbelow] using h
      · simp only [localRoute,ite_eq_left h1,ite_eq_right h2,ite_eq_right h3]
        apply fixed
        rw [hfilter]
        simp [Finset.filter_insert,Finset.filter_singleton,h1,h2,h3]
  · by_cases h2 : r.close₂∈G
    · by_cases h3 : r.far∈G
      · have h := explicit_missing_route C Wref G below hole same unique r r.close₁ (Or.inl rfl) h1
          (by intro a ha hne; rcases ha with rfl | rfl | rfl <;> simp_all) W hW
        by_cases hbelow : r.close₁∈labels below <;> simpa [localRoute,h1,h2,h3,hbelow] using h
      · simp only [localRoute,ite_eq_right h1,ite_eq_left h2,ite_eq_right h3]
        apply fixed
        rw [hfilter]
        simp [Finset.filter_insert,Finset.filter_singleton,h1,h2,h3]
    · simp only [localRoute,ite_eq_right h1,ite_eq_right h2]
      apply fixed
      rw [hfilter]
      by_cases h3 : r.far∈G <;> simp [Finset.filter_insert,Finset.filter_singleton,h1,h2,h3]

end QuartetApprox
