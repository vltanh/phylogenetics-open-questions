module
public import QuartetApprox.RequestRelabeling
public import QuartetApprox.MinCutTree
@[expose] public section
namespace QuartetApprox

def actualLocalTree (S : Finset (Option Nat)) (requests : List (Request (Option Nat))) : Tree Nat :=
  MinCut.minCutTree (S.image optionCode) ((sanitizedRequests S requests).map (mapRequest optionCode))

/-- The concrete integral min-cut algorithm supplies the exact encoded label
set and recursive specification required by the original local marker solver. -/
theorem actualLocalTree_spec (S : Finset (Option Nat)) (nonempty : S.Nonempty)
    (xs : List (Option Nat)) (unique : xs.Nodup) (domain : xs.toFinset=S)
    (requests : List (Request (Option Nat))) :
    (labels (actualLocalTree S requests)).Perm (xs.map optionCode) ∧
      MinCut.RecursiveMinCut ((sanitizedRequests S requests).map (mapRequest optionCode)) (actualLocalTree S requests) := by
  have hproper := sanitizedRequests_proper S requests
  have hcover : ∀ r∈(sanitizedRequests S requests).map (mapRequest optionCode),
      ∀ x∈[r.close₁,r.close₂,r.far], x∈S.image optionCode := by
    intro r hr x hx
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
    have hm : x∈[q.close₁,q.close₂,q.far].map optionCode := hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hm
    exact Finset.mem_image.mpr ⟨y,(hproper q hq).2 y hy,rfl⟩
  have hnonempty : (S.image optionCode).Nonempty := nonempty.image optionCode
  obtain ⟨hnd,hlabels,hrecursive⟩ := MinCut.buildTree_spec (S.image optionCode).card (S.image optionCode)
    ((sanitizedRequests S requests).map (mapRequest optionCode)) hnonempty le_rfl hcover
  change (labels (actualLocalTree S requests)).Nodup at hnd
  change (labels (actualLocalTree S requests)).toFinset=S.image optionCode at hlabels
  change MinCut.RecursiveMinCut _ (actualLocalTree S requests) at hrecursive
  refine ⟨(List.perm_ext_iff_of_nodup hnd (unique.map optionCode_injective)).mpr ?_,hrecursive⟩
  intro x
  rw [← List.mem_toFinset,hlabels]
  simp [← domain]

theorem option_minCut_bound (xs : List (Option Nat)) (unique : xs.Nodup)
    (requests : List (Request (Option Nat)))
    (proper : ∀ r∈requests, [r.close₁,r.close₂,r.far].Nodup)
    (cover : ∀ r∈requests, ∀ x∈[r.close₁,r.close₂,r.far], x∈xs)
    (output : Tree Nat) (valid : (labels output).Perm (xs.map optionCode))
    (recursive : MinCut.RecursiveMinCut (requests.map (mapRequest optionCode)) output)
    (comparator : Tree (Option Nat)) (same : (labels comparator).Perm xs) :
    (labels (substitute (fun x => .tip (optionDecode x)) output)).Perm xs ∧
      tripleLoss (substitute (fun x => .tip (optionDecode x)) output) requests≤
        (xs.length-2)*tripleLoss comparator requests := by
  have hproper : ∀ r∈requests.map (mapRequest optionCode), [r.close₁,r.close₂,r.far].Nodup := by
    intro r hr
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
    exact request_proper_relabel optionCode optionCode_injective q (proper q hq)
  have hcover : ∀ r∈requests.map (mapRequest optionCode),
      ∀ x∈[r.close₁,r.close₂,r.far], x∈labels output := by
    intro r hr x hx
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
    have hxmap : x∈[q.close₁,q.close₂,q.far].map optionCode := hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hxmap
    exact valid.mem_iff.mpr (List.mem_map.mpr ⟨y,cover q hq y hy,rfl⟩)
  have hcomp : (labels (substitute (fun x => .tip (optionCode x)) comparator)).Perm (labels output) := by
    have hp := same.map optionCode
    have hm : (labels (substitute (fun x => .tip (optionCode x)) comparator)).Perm (xs.map optionCode) := by
      simpa only [labels_substitute,labels,← List.map_eq_flatMap] using hp
    exact hm.trans valid.symm
  have h := MinCut.recursive_approximation output (requests.map (mapRequest optionCode)) recursive
    (valid.nodup_iff.mpr (unique.map optionCode_injective)) hproper hcover
    (substitute (fun x => .tip (optionCode x)) comparator) hcomp
  rw [← tripleLoss_option_decode,tripleLoss_relabel optionCode optionCode_injective] at h
  have hlen : (labels output).length=xs.length := by simpa using valid.length_eq
  exact ⟨decoded_tree_labels output xs valid,by simpa only [hlen] using h⟩

/-- Nat min-cut output serves the original marker-tree objective after exact
encoding/decoding and the proved invalid-request constant extraction. -/
theorem local_solver_bound (S : Finset (Option Nat)) (xs : List (Option Nat))
    (unique : xs.Nodup) (domain : xs.toFinset=S) (requests : List (Request (Option Nat)))
    (output : Tree Nat) (valid : (labels output).Perm (xs.map optionCode))
    (recursive : MinCut.RecursiveMinCut
      ((sanitizedRequests S requests).map (mapRequest optionCode)) output)
    (comparator : Tree (Option Nat)) (same : (labels comparator).Perm xs)
    (f : ℚ) (hf : 1≤ f) (coefficient : ((xs.length-2:Nat):ℚ)≤ f) :
    (tripleLoss (substitute (fun x => .tip (optionDecode x)) output) requests : ℚ)≤
      f*tripleLoss comparator requests := by
  have hproper := sanitizedRequests_proper S requests
  have hbound := option_minCut_bound xs unique (sanitizedRequests S requests)
    (fun r hr => (hproper r hr).1)
    (fun r hr x hx => List.mem_toFinset.mp (domain.symm ▸ (hproper r hr).2 x hx)) output valid recursive comparator same
  have outScope : (labels (substitute (fun x => .tip (optionDecode x)) output)).toFinset=S := by
    ext x
    simpa only [← domain, List.mem_toFinset] using hbound.1.mem_iff (a := x)
  have compScope : (labels comparator).toFinset=S := by
    ext x
    simpa only [← domain,List.mem_toFinset] using same.mem_iff (a := x)
  apply sanitized_approximation S _ comparator (hbound.1.nodup_iff.mpr unique)
    (same.nodup_iff.mpr unique) outScope compScope requests f hf
  have hcast : (tripleLoss (substitute (fun x => .tip (optionDecode x)) output) (sanitizedRequests S requests) : ℚ)≤
      (xs.length-2:Nat)*tripleLoss comparator (sanitizedRequests S requests) := by exact_mod_cast hbound.2
  have hscale := mul_le_mul_of_nonneg_right coefficient
    (show (0:ℚ)≤ tripleLoss comparator (sanitizedRequests S requests) by positivity)
  exact hcast.trans hscale

end QuartetApprox
