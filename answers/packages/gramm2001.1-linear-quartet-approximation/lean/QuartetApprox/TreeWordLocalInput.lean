module
public import QuartetApprox.RootedCandidate
public import QuartetApprox.MachineWordLists
public import QuartetApprox.TreeWordRelabel
public import QuartetApprox.MachineInput
@[expose] public section
namespace QuartetApprox.TreeWordLocalInput
open TreeWordRelabel (unary)

/-- Actual source labels: the lower-subtree marker is0, and every extra
leaf x retains its injective label x+1. No compact-index model is assumed. -/
def vertices (extra : Finset Nat) (loc : Nat → Finset Nat) (e : Finset Nat) : List Nat :=
  ((localDomain extra loc e).image optionCode).sort (·≤·)

def requests (B : Tree Nat) (extra : Finset Nat) (loc : Nat → Finset Nat)
    (source : List (Request Nat)) (e : Finset Nat) : List (Request Nat) :=
  (sanitizedRequests (localDomain extra loc e) (projectedRequests B extra loc source e)).map (mapRequest optionCode)

def requestWord (r : Request Nat) : List Bool := encodeWords
  [unary r.close₁,unary r.close₂,unary r.far,unary r.weight]

def inputWord (B : Tree Nat) (extra : Finset Nat) (loc : Nat → Finset Nat)
    (source : List (Request Nat)) (e : Finset Nat) : List Bool := encodeWords
  [encodeWords ((vertices extra loc e).map unary),encodeWords ((requests B extra loc source e).map requestWord)]

theorem vertices_nodup (extra : Finset Nat) (loc : Nat → Finset Nat) (e : Finset Nat) :
    (vertices extra loc e).Nodup := Finset.sort_nodup _ _

theorem vertices_sorted (extra : Finset Nat) (loc : Nat → Finset Nat) (e : Finset Nat) :
    (vertices extra loc e).Pairwise (·≤·) := Finset.pairwise_sort _ _

theorem marker_mem_vertices (extra : Finset Nat) (loc : Nat → Finset Nat) (e : Finset Nat) :
    0∈vertices extra loc e := by
  simp only [vertices,Finset.mem_sort,Finset.mem_image]
  exact ⟨none,by simp [localDomain],rfl⟩

theorem vertices_nonempty (extra : Finset Nat) (loc : Nat → Finset Nat) (e : Finset Nat) :
    vertices extra loc e≠[] := by
  intro he
  have h := marker_mem_vertices extra loc e
  simp [he] at h

theorem vertices_perm (extra : Finset Nat) (loc : Nat → Finset Nat) (e : Finset Nat) :
    (vertices extra loc e).Perm ((none::(placementGroup extra loc e).toList.map some).map optionCode) := by
  have hnd : (none::(placementGroup extra loc e).toList.map some).Nodup := List.nodup_cons.mpr
    ⟨by simp,(placementGroup extra loc e).nodup_toList.map (Option.some_injective Nat)⟩
  apply (List.perm_ext_iff_of_nodup (vertices_nodup extra loc e) (hnd.map optionCode_injective)).mpr
  intro x
  simp [vertices,localDomain,placementGroup]

theorem requests_proper (B : Tree Nat) (extra : Finset Nat) (loc : Nat → Finset Nat)
    (source : List (Request Nat)) (e : Finset Nat) :
    ∀ r∈requests B extra loc source e,[r.close₁,r.close₂,r.far].Nodup ∧
      ∀ x∈[r.close₁,r.close₂,r.far],x∈vertices extra loc e := by
  intro r hr
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
  obtain ⟨proper,cover⟩ := sanitizedRequests_proper (localDomain extra loc e)
    (projectedRequests B extra loc source e) q hq
  refine ⟨request_proper_relabel optionCode optionCode_injective q proper,?_⟩
  intro x hx
  have hm : x∈[q.close₁,q.close₂,q.far].map optionCode := hx
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
  simp only [vertices,Finset.mem_sort,Finset.mem_image]
  exact ⟨a,cover a ha,rfl⟩

theorem localRoute_weight (G : Finset Nat) (below : Tree Nat) (r : Request Nat)
    (q : Request (Option Nat)) (h : localRoute G below r=some q) : q.weight=r.weight := by
  unfold localRoute at h
  split_ifs at h <;> simp_all [mapRequest]
  all_goals cases h; rfl

theorem projectedRoute_weight (B : Tree Nat) (extra : Finset Nat) (loc : Nat → Finset Nat)
    (r : Request Nat) (e : Finset Nat) (q : Request (Option Nat))
    (h : projectedRoute B extra loc r=some (e,q)) : q.weight=r.weight := by
  cases ho : requestOwner B extra loc r with
  | none => simp [projectedRoute,ho] at h
  | some owner =>
    cases hl : localRoute (placementGroup extra loc owner)
        (edgeBelow (sortedReference (placementGroup extra loc)) B owner) r with
    | none => simp [projectedRoute,ho,hl] at h
    | some query =>
      have hp : owner=e ∧ query=q := by simpa only [projectedRoute,ho,hl,Option.some.injEq,Prod.mk.injEq] using h
      rw [← hp.2]
      exact localRoute_weight _ _ r query hl

theorem oneRequest_weight (B : Tree Nat) (extra : Finset Nat) (loc : Nat → Finset Nat)
    (r : Request Nat) (e : Finset Nat) (q : Request (Option Nat))
    (h : q∈projectedOneRequests B extra loc e r) : q.weight=r.weight := by
  cases hr : projectedRoute B extra loc r with
  | none => simp [projectedOneRequests,hr] at h
  | some result =>
    rcases result with ⟨owner,query⟩
    by_cases he : e=owner
    · have hq : q=query := by simpa [projectedOneRequests,hr,he] using h
      subst q
      exact projectedRoute_weight B extra loc r owner query hr
    · simp [projectedOneRequests,hr,he] at h

theorem projectedRequests_weight (B : Tree Nat) (extra : Finset Nat) (loc : Nat → Finset Nat)
    (source : List (Request Nat)) (e : Finset Nat) (weight : ∀ r∈source,r.weight=1) :
    ∀ q∈projectedRequests B extra loc source e,q.weight=1 := by
  intro q hq
  obtain ⟨r,hr,hqr⟩ := List.mem_flatMap.mp hq
  exact (oneRequest_weight B extra loc r e q hqr).trans (weight r hr)

theorem requests_weight (B : Tree Nat) (extra : Finset Nat) (loc : Nat → Finset Nat)
    (source : List (Request Nat)) (e : Finset Nat) (weight : ∀ r∈source,r.weight=1) :
    ∀ q∈requests B extra loc source e,q.weight=1 := by
  intro q hq
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
  exact projectedRequests_weight B extra loc source e weight r (List.mem_filter.mp hr).1

theorem projectedRequests_length (B : Tree Nat) (extra : Finset Nat) (loc : Nat → Finset Nat)
    (source : List (Request Nat)) (e : Finset Nat) :
    (projectedRequests B extra loc source e).length≤ source.length := by
  induction source with
  | nil => simp [projectedRequests]
  | cons r rs ih =>
    have hone : (projectedOneRequests B extra loc e r).length≤1 := by
      cases hr : projectedRoute B extra loc r with
      | none => simp [projectedOneRequests,hr]
      | some result => rcases result with ⟨owner,query⟩; by_cases he : e=owner <;> simp [projectedOneRequests,hr,he]
    simp only [projectedRequests,List.flatMap_cons,List.length_append,List.length_cons] at *
    omega

theorem requests_length (B : Tree Nat) (extra : Finset Nat) (loc : Nat → Finset Nat)
    (source : List (Request Nat)) (e : Finset Nat) :
    (requests B extra loc source e).length≤ source.length := by
  have hf := List.length_filter_le (goodRequest (localDomain extra loc e)) (projectedRequests B extra loc source e)
  simpa only [requests,List.length_map,sanitizedRequests] using
    hf.trans (projectedRequests_length B extra loc source e)

theorem profileRequest_weight (tri : List Nat) (length : tri.length=3) (value : Fin 3) :
    (profileRequest tri value).weight=1 := by
  obtain ⟨x,y,z,rfl⟩ := List.length_eq_three.mp length
  fin_cases value <;> rfl

theorem completeRequests_weight (n : Nat) (data : Profile) :
    ∀ r∈completeRequests n data,r.weight=1 := by
  intro r hr
  obtain ⟨tri,htri,rfl⟩ := List.mem_map.mp hr
  exact profileRequest_weight tri ((mem_choose 3 (List.range n) tri).mp htri).2 (data tri)

theorem vertices_length (extra : Finset Nat) (loc : Nat → Finset Nat) (e : Finset Nat) :
    (vertices extra loc e).length≤ extra.card+1 := by
  have hlen := (vertices_perm extra loc e).length_eq
  have hcard : (placementGroup extra loc e).card≤ extra.card := Finset.card_le_card (Finset.filter_subset _ _)
  simp only [List.length_map,List.length_cons,Finset.length_toList] at hlen
  omega

theorem vertices_label_bound (m : Nat) (extra : Finset Nat) (sub : extra⊆Finset.range m)
    (loc : Nat → Finset Nat) (e : Finset Nat) : ∀ x∈vertices extra loc e,x≤ m := by
  intro x hx
  have hx' : x∈(localDomain extra loc e).image optionCode := by simpa only [vertices,Finset.mem_sort] using hx
  obtain ⟨o,ho,rfl⟩ := Finset.mem_image.mp hx'
  cases o with
  | none => exact Nat.zero_le m
  | some y =>
    have hy : y∈extra.filter (fun z => loc z=e) := by simpa [localDomain] using ho
    have hm : y< m := Finset.mem_range.mp (sub (Finset.mem_filter.mp hy).1)
    change y+1≤ m
    omega

theorem requestWord_length (r : Request Nat) :
    (requestWord r).length=2*(r.close₁+r.close₂+r.far+r.weight)+4 := by
  simp only [requestWord,encodeWords_cons,encodeWords_nil,List.length_append,encodeWord_length,
    TreeWordRelabel.unary_length,List.length_nil]
  ring

theorem encodeWords_length_bound (words : List (List Bool)) (K : Nat)
    (bound : ∀ word∈words,word.length≤ K) : (encodeWords words).length≤ words.length*(2*K+1) := by
  induction words with
  | nil => simp
  | cons word words ih =>
    have hhead := bound word (by simp)
    have htail := ih (fun w hw => bound w (List.mem_cons_of_mem word hw))
    simp only [encodeWords_cons,List.length_append,encodeWord_length,List.length_cons]
    nlinarith

theorem complete_input_length (m : Nat) (data : Profile) (B : Tree Nat) (extra : Finset Nat)
    (sub : extra⊆Finset.range m) (loc : Nat → Finset Nat) (e : Finset Nat) :
    (inputWord B extra loc (completeRequests m data) e).length≤100*((inputCode 3 m data).length+1)^2 := by
  let L := (inputCode 3 m data).length
  let vs := vertices extra loc e
  let qs := requests B extra loc (completeRequests m data) e
  have hm : m≤ L := by have h := inputCode_length_tagStream 3 m data; dsimp only [L]; omega
  have hraw : (completeRequests m data).length≤ L := by
    have h := inputCode_length_tagStream 3 m data
    simp only [completeRequests,List.length_map] at *
    dsimp only [L]
    omega
  have hreq : qs.length≤ L := (requests_length B extra loc (completeRequests m data) e).trans hraw
  have hvs : vs.length≤ m+1 := by
    have hcard : extra.card≤ m := by simpa only [Finset.card_range] using Finset.card_le_card sub
    exact (vertices_length extra loc e).trans (by omega)
  have hlabels := vertices_label_bound m extra sub loc e
  have hvertices : (encodeWords (vs.map unary)).length≤(m+1)*(2*m+1) := by
    have hv := encodeWords_length_bound (vs.map unary) m (by
      intro word hw
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw
      simpa only [TreeWordRelabel.unary_length] using hlabels x hx)
    exact hv.trans (by simpa only [List.length_map] using Nat.mul_le_mul_right (2*m+1) hvs)
  have hqsWeight := requests_weight B extra loc (completeRequests m data) e (completeRequests_weight m data)
  have hqsScope := requests_proper B extra loc (completeRequests m data) e
  have hrequests : (encodeWords (qs.map requestWord)).length≤ L*(12*m+13) := by
    have hq := encodeWords_length_bound (qs.map requestWord) (6*m+6) (by
      intro word hw
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hw
      have hc1 := hlabels r.close₁ ((hqsScope r hr).2 _ (by simp))
      have hc2 := hlabels r.close₂ ((hqsScope r hr).2 _ (by simp))
      have hfar := hlabels r.far ((hqsScope r hr).2 _ (by simp))
      rw [requestWord_length,hqsWeight r hr]
      omega)
    have hprod := Nat.mul_le_mul_right (12*m+13) hreq
    have hq' : (encodeWords (qs.map requestWord)).length≤ qs.length*(12*m+13) := by
      simpa only [List.length_map,show 2*(6*m+6)+1=12*m+13 by omega] using hq
    exact hq'.trans hprod
  simp only [inputWord,encodeWords_cons,encodeWords_nil,List.length_append,encodeWord_length,List.length_nil]
  change _≤100*(L+1)^2
  dsimp only [vs,qs] at hvertices hrequests
  nlinarith [Nat.zero_le (L*L)]

end QuartetApprox.TreeWordLocalInput
