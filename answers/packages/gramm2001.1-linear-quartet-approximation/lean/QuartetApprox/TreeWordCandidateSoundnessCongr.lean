module
public import QuartetApprox.TreeWordCandidateSoundnessValid
@[expose] public section
namespace QuartetApprox.TreeWordCandidateSoundness

theorem placementGroup_congr (extra : Finset Nat) (first second : Nat → Finset Nat)
    (agrees : ∀ x∈extra,first x=second x) : placementGroup extra first=placementGroup extra second := by
  funext e
  apply Finset.filter_congr
  intro x hx
  rw [agrees x hx]

theorem localDomain_congr (extra : Finset Nat) (first second : Nat → Finset Nat)
    (agrees : ∀ x∈extra,first x=second x) (e : Finset Nat) :
    localDomain extra first e=localDomain extra second e := by
  change insert none ((placementGroup extra first e).image some)=insert none ((placementGroup extra second e).image some)
  rw [placementGroup_congr extra first second agrees]

theorem projectedRequests_congr (B : Tree Nat) (extra : Finset Nat) (first second : Nat → Finset Nat)
    (source : List (Request Nat)) (agrees : ∀ x∈extra,first x=second x) (e : Finset Nat) :
    projectedRequests B extra first source e=projectedRequests B extra second source e := by
  have groups := placementGroup_congr extra first second agrees
  unfold projectedRequests
  congr 1
  funext r
  simp only [projectedOneRequests,projectedRoute,requestOwner,groups]

theorem localRequests_congr (B : Tree Nat) (extra : Finset Nat) (first second : Nat → Finset Nat)
    (source : List (Request Nat)) (agrees : ∀ x∈extra,first x=second x) (e : Finset Nat) :
    TreeWordLocalInput.requests B extra first source e=TreeWordLocalInput.requests B extra second source e := by
  unfold TreeWordLocalInput.requests
  rw [localDomain_congr extra first second agrees e,projectedRequests_congr B extra first second source agrees e]

end QuartetApprox.TreeWordCandidateSoundness
