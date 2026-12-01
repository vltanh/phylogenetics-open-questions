module
public import QuartetApprox.MinCutFlow
@[expose] public section
namespace QuartetApprox.MinCut.Flow
variable {α : Type*} [Fintype α] [DecidableEq α]

def singleCapacity (q : Request α) (x y : α) : Nat :=
  (if x=q.close₁ then if y=q.close₂ then q.weight else 0 else 0) +
  (if x=q.close₂ then if y=q.close₁ then q.weight else 0 else 0)

def requestCapacity (requests : List (Request α)) (x y : α) : Nat :=
  (requests.map (fun q => singleCapacity q x y)).sum

theorem single_symmetric (q : Request α) (x y : α) : singleCapacity q x y=singleCapacity q y x := by
  by_cases h1 : x=q.close₁ <;> by_cases h2 : x=q.close₂ <;>
    by_cases h3 : y=q.close₁ <;> by_cases h4 : y=q.close₂ <;>
      simp_all [singleCapacity,Nat.add_comm]

theorem capacity_symmetric (requests : List (Request α)) (x y : α) :
    requestCapacity requests x y=requestCapacity requests y x := by
  unfold requestCapacity
  apply congrArg List.sum
  apply List.map_congr_left
  intro q _
  exact single_symmetric q x y

/-- The actual undirected request graph has exactly the cut objective used in
Min-Cut-Split, with no directed-edge factor of two. -/
theorem single_cut_capacity (q : Request α) (A : Finset α) :
    cutCapacity (singleCapacity q) A=if separates A q.close₁ q.close₂ then q.weight else 0 := by
  unfold cutCapacity singleCapacity
  simp only [Finset.sum_add_distrib,Finset.sum_ite_irrel]
  by_cases h1 : q.close₁∈A <;> by_cases h2 : q.close₂∈A <;>
    simp [h1,h2,separates]

theorem request_cut_capacity (requests : List (Request α)) (A : Finset α) :
    cutCapacity (requestCapacity requests) A=cutCost requests A := by
  induction requests with
  | nil => simp [requestCapacity,cutCapacity,cutCost]
  | cons q rs ih =>
    have heq (x y : α) : requestCapacity (q::rs) x y=
        singleCapacity q x y+requestCapacity rs x y := by simp [requestCapacity]
    calc
      _ = cutCapacity (singleCapacity q) A+cutCapacity (requestCapacity rs) A := by
        simp only [cutCapacity,heq,Finset.sum_add_distrib]
      _ = _ := by rw [single_cut_capacity,ih]; simp [cutCost]

theorem complement_capacity (c : Capacity α) (symmetric : ∀ x y, c x y=c y x) (A : Finset α) :
    cutCapacity c Aᶜ=cutCapacity c A := by
  unfold cutCapacity
  rw [compl_compl,Finset.sum_comm]
  exact Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => symmetric y x))

/-- Trying one fixed source against every other terminal suffices for a global
undirected cut. The candidate cuts must be actual minimum separating cuts. -/
theorem fixed_source_global (c : Capacity α) (symmetric : ∀ x y, c x y=c y x)
    (s : α) (cuts : α → Finset α) (best : Finset α)
    (minimal : ∀ t, t≠s → ∀ A : Finset α, s∈A → t∉A →
      cutCapacity c (cuts t)≤cutCapacity c A)
    (best_le : ∀ t, t≠s → cutCapacity c best≤cutCapacity c (cuts t)) :
    ∀ A : Finset α, A.Nonempty → Aᶜ.Nonempty → cutCapacity c best≤cutCapacity c A := by
  intro A hA hAc
  by_cases hs : s∈A
  · obtain ⟨t,ht⟩ := hAc
    have htA : t∉A := by simpa using ht
    have hts : t≠s := by intro h; subst t; exact htA hs
    exact (best_le t hts).trans (minimal t hts A hs htA)
  · obtain ⟨t,ht⟩ := hA
    have hts : t≠s := by intro h; subst t; exact hs ht
    have hc := (best_le t hts).trans (minimal t hts Aᶜ (by simpa using hs) (by simpa using ht))
    simpa only [complement_capacity c symmetric A] using hc

/-- The entire integral graph has only twice the original request weight, so
unit Ford–Fulkerson is polynomial on unary source weights. -/
theorem total_request_capacity (requests : List (Request α)) :
    (∑ x, ∑ y, requestCapacity requests x y)=2*(requests.map Request.weight).sum := by
  induction requests with
  | nil => simp [requestCapacity]
  | cons q rs ih =>
    have hsingle : (∑ x, ∑ y, singleCapacity q x y)=2*q.weight := by
      simp [singleCapacity,Finset.sum_add_distrib,Finset.sum_ite_irrel,two_mul]
    have heq (x y : α) : requestCapacity (q::rs) x y=
        singleCapacity q x y+requestCapacity rs x y := by simp [requestCapacity]
    simp only [heq,Finset.sum_add_distrib,hsingle,ih,List.map_cons,List.sum_cons]
    omega

theorem source_request_capacity_le (requests : List (Request α)) (s : α) :
    (∑ y, requestCapacity requests s y)≤2*(requests.map Request.weight).sum := by
  rw [← total_request_capacity]
  exact Finset.single_le_sum (fun x _ => Nat.zero_le (∑ y,requestCapacity requests x y)) (Finset.mem_univ s)

end QuartetApprox.MinCut.Flow
