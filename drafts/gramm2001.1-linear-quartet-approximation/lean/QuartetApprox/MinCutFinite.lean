module
public import QuartetApprox.MinCutGlobal
public import QuartetApprox.MinCutApprox
@[expose] public section
namespace QuartetApprox.MinCut

abbrev Vertex (V : Finset Nat) := {x : Nat // x∈V}

def pushCut {V : Finset Nat} (A : Finset (Vertex V)) : Finset Nat := A.image Subtype.val

def pullCut (V B : Finset Nat) : Finset (Vertex V) := Finset.univ.filter (fun x => x.val∈B)

def requestVertex (V : Finset Nat) (fallback : Vertex V) (q : Request Nat) : Request (Vertex V) :=
  mapRequest (fun x => if h : x∈V then ⟨x,h⟩ else fallback) q

theorem separates_push {V : Finset Nat} (A : Finset (Vertex V)) (x y : Vertex V) :
    separates (pushCut A) x.val y.val ↔ separates A x y := by
  simp [separates,pushCut,Subtype.val_injective.eq_iff]

theorem push_pull (V B : Finset Nat) (sub : B⊆V) : pushCut (pullCut V B)=B := by
  ext x
  constructor
  · intro hx
    obtain ⟨y,hy,hxy⟩ := Finset.mem_image.mp hx
    have hyB : y.val∈B := (Finset.mem_filter.mp hy).2
    exact hxy ▸ hyB
  · intro hx
    exact Finset.mem_image.mpr ⟨⟨x,sub hx⟩,by simp [pullCut,hx],rfl⟩

theorem push_subset {V : Finset Nat} (A : Finset (Vertex V)) : pushCut A⊆V := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
  exact y.property

theorem vertex_requests_back (V : Finset Nat) (fallback : Vertex V) (requests : List (Request Nat))
    (cover : ∀ q∈requests, ∀ x∈[q.close₁,q.close₂,q.far], x∈V) :
    ((requests.map (requestVertex V fallback)).map (mapRequest Subtype.val))=requests := by
  rw [List.map_map]
  calc
    _ = requests.map (fun q => q) := by
      apply List.map_congr_left
      intro q hq
      have h1 := cover q hq q.close₁ (by simp)
      have h2 := cover q hq q.close₂ (by simp)
      have h3 := cover q hq q.far (by simp)
      simp [Function.comp_def,requestVertex,mapRequest,h1,h2,h3]
    _ = requests := List.map_id' requests

theorem cutCost_push (V : Finset Nat) (requests : List (Request (Vertex V))) (A : Finset (Vertex V)) :
    cutCost (requests.map (mapRequest Subtype.val)) (pushCut A)=cutCost requests A := by
  induction requests with
  | nil => simp [cutCost]
  | cons q rs ih =>
    simpa [cutCost,mapRequest,separates_push] using ih

/-- A concrete minimum-cut computation on precisely the supplied natural labels.
Both requests and the resulting cut are transported through an explicit finite
vertex encoding, rather than adding unused vertices to the graph. -/
def finiteCut (V : Finset Nat) (requests : List (Request Nat)) : Option (Finset Nat) :=
  if h : V.Nonempty then
    let s : Vertex V := ⟨V.min' h,V.min'_mem h⟩
    let vertices := (Finset.univ : Finset (Vertex V)).sort (·≤·)
    let qs := requests.map (requestVertex V s)
    (Flow.globalCut vertices (Flow.requestCapacity qs) s).map pushCut
  else none

/-- The concrete finite-label cut is nontrivial and minimizes the original
weighted request objective over every nontrivial partition of these labels. -/
theorem finiteCut_spec (V : Finset Nat) (requests : List (Request Nat))
    (large : 2≤V.card)
    (cover : ∀ q∈requests, ∀ x∈[q.close₁,q.close₂,q.far], x∈V) :
    ∃ A, finiteCut V requests=some A ∧ A⊆V ∧ A.Nonempty ∧ (V\A).Nonempty ∧
      ∀ B⊆V, B.Nonempty → (V\B).Nonempty → cutCost requests A≤cutCost requests B := by
  have nonempty : V.Nonempty := Finset.card_pos.mp (by omega)
  let s : Vertex V := ⟨V.min' nonempty,V.min'_mem nonempty⟩
  let vertices := (Finset.univ : Finset (Vertex V)).sort (·≤·)
  let qs := requests.map (requestVertex V s)
  have all : ∀ x : Vertex V, x∈vertices := by intro x; simp [vertices]
  have other : ∃ t : Vertex V, t≠s := by
    by_contra hn
    have sub : V⊆{s.val} := by
      intro x hx
      have he : (⟨x,hx⟩ : Vertex V)=s := by
        by_contra h
        exact hn ⟨⟨x,hx⟩,h⟩
      simpa using congrArg Subtype.val he
    have hc := Finset.card_le_card sub
    simp only [Finset.card_singleton] at hc
    omega
  obtain ⟨A,hA,hne,hne',hmin⟩ := Flow.globalCut_spec vertices all (Flow.requestCapacity qs)
    (Flow.capacity_symmetric qs) s other
  refine ⟨pushCut A,?_,push_subset A,?_,?_,?_⟩
  · unfold finiteCut
    rw [dif_pos nonempty]
    change (Flow.globalCut vertices (Flow.requestCapacity qs) s).map pushCut=some (pushCut A)
    rw [hA]
    rfl
  · obtain ⟨x,hx⟩ := hne
    exact ⟨x.val,Finset.mem_image.mpr ⟨x,hx,rfl⟩⟩
  · obtain ⟨x,hx⟩ := hne'
    refine ⟨x.val,Finset.mem_sdiff.mpr ⟨x.property,?_⟩⟩
    intro hin
    have hxA : x∈A := by simpa [pushCut,Subtype.val_injective.eq_iff] using hin
    exact (Finset.mem_compl.mp hx) hxA
  · intro B hsub hB hVB
    have hp : (pullCut V B).Nonempty := by
      obtain ⟨x,hx⟩ := hB
      exact ⟨⟨x,hsub hx⟩,by simp [pullCut,hx]⟩
    have hpc : (pullCut V B)ᶜ.Nonempty := by
      obtain ⟨x,hx⟩ := hVB
      exact ⟨⟨x,(Finset.mem_sdiff.mp hx).1⟩,by simp [pullCut,(Finset.mem_sdiff.mp hx).2]⟩
    have hh := hmin (pullCut V B) hp hpc
    rw [Flow.request_cut_capacity,Flow.request_cut_capacity] at hh
    have hb := vertex_requests_back V s requests cover
    have hleft := cutCost_push V qs A
    have hright := cutCost_push V qs (pullCut V B)
    rw [show qs.map (mapRequest Subtype.val)=requests from hb] at hleft hright
    rw [push_pull V B hsub] at hright
    rw [← hleft,← hright] at hh
    exact hh

/-- Nontriviality of the computed cut holds even for malformed requests; this
separates total recursive execution from the objective's coverage assumptions. -/
theorem finiteCut_shape (V : Finset Nat) (requests : List (Request Nat)) (large : 2≤V.card) :
    ∃ A, finiteCut V requests=some A ∧ A⊆V ∧ A.Nonempty ∧ (V\A).Nonempty := by
  have nonempty : V.Nonempty := Finset.card_pos.mp (by omega)
  let s : Vertex V := ⟨V.min' nonempty,V.min'_mem nonempty⟩
  let vertices := (Finset.univ : Finset (Vertex V)).sort (·≤·)
  let qs := requests.map (requestVertex V s)
  have all : ∀ x : Vertex V, x∈vertices := by intro x; simp [vertices]
  have other : ∃ t : Vertex V, t≠s := by
    by_contra hn
    have sub : V⊆{s.val} := by
      intro x hx
      have he : (⟨x,hx⟩ : Vertex V)=s := by
        by_contra h
        exact hn ⟨⟨x,hx⟩,h⟩
      simpa using congrArg Subtype.val he
    have hc := Finset.card_le_card sub
    simp only [Finset.card_singleton] at hc
    omega
  obtain ⟨A,hA,hne,hne',hmin⟩ := Flow.globalCut_spec vertices all (Flow.requestCapacity qs)
    (Flow.capacity_symmetric qs) s other
  refine ⟨pushCut A,?_,push_subset A,?_,?_⟩
  · unfold finiteCut
    rw [dif_pos nonempty]
    change (Flow.globalCut vertices (Flow.requestCapacity qs) s).map pushCut=some (pushCut A)
    rw [hA]
    rfl
  · obtain ⟨x,hx⟩ := hne
    exact ⟨x.val,Finset.mem_image.mpr ⟨x,hx,rfl⟩⟩
  · obtain ⟨x,hx⟩ := hne'
    refine ⟨x.val,Finset.mem_sdiff.mpr ⟨x.property,?_⟩⟩
    intro hin
    have hxA : x∈A := by simpa [pushCut,Subtype.val_injective.eq_iff] using hin
    exact (Finset.mem_compl.mp hx) hxA

end QuartetApprox.MinCut
