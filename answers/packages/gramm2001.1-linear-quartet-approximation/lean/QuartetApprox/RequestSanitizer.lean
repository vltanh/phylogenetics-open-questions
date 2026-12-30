module
public import QuartetApprox.AnchoredDistance
@[expose] public section
namespace QuartetApprox
variable {α : Type*} [DecidableEq α]

theorem queryColor_nonempty_generic (r : Request α) (x : α) :
    queryColor r x≠.empty ↔ x∈({r.close₁,r.close₂,r.far} : Finset α) := by
  by_cases h1 : x=r.close₁ <;> by_cases h2 : x=r.close₂ <;> by_cases h3 : x=r.far <;>
    simp_all [queryColor]

theorem queryColor_singleton (r : Request α) (x : α) (hne : queryColor r x≠.empty) :
    ∃ i : Fin 3, queryColor r x=.one i := by
  unfold queryColor at *
  split_ifs at * <;> simp_all

theorem query_pieces_singletons (t : Tree α) (r : Request α) :
    ∀ u∈pieces (queryColor r) t, ∃ i : Fin 3, u=.one i := by
  intro u hu
  rw [pieces_labels] at hu
  obtain ⟨x,hx,heq⟩ := List.mem_filterMap.mp hu
  by_cases he : queryColor r x=.empty
  · simp [he] at heq
  · simp only [he,ite_false,Option.some.injEq] at heq
    exact heq ▸ queryColor_singleton r x he

theorem query_summary_few (t : Tree α) (r : Request α)
    (few : (pieces (queryColor r) t).length≤2) : summarize (queryColor r) t≠.resolved 2 := by
  rw [summarize_short t _ few]
  have hones := query_pieces_singletons t r
  cases hp : pieces (queryColor r) t with
  | nil => simp [reduce]
  | cons u us =>
    obtain ⟨i,hi⟩ := hones u (by rw [hp]; simp)
    cases us with
    | nil => simp [reduce,hi,combine]
    | cons v vs =>
      have hvlen : vs.length=0 := by simp only [hp,List.length_cons] at few; omega
      have hvs : vs=[] := List.eq_nil_of_length_eq_zero hvlen
      subst vs
      obtain ⟨j,hj⟩ := hones v (by rw [hp]; simp)
      simp [reduce,hi,hj,combine]

theorem pieces_length_bound_generic (t : Tree α) (unique : (labels t).Nodup)
    (f : α → Fragment) (S : Finset α)
    (supported : ∀ x∈labels t, f x≠.empty → x∈S) : (pieces f t).length≤ S.card := by
  let select := fun x : α => decide (f x≠.empty)
  have hisSome : ∀ x : α, (if f x=.empty then (none : Option Fragment) else some (f x)).isSome=select x := by
    intro x
    by_cases hx : f x=.empty <;> simp [hx,select]
  have hlen : (pieces f t).length=((labels t).filter select).length := by
    simp only [pieces_labels,List.length_filterMap_eq_countP,hisSome,List.countP_eq_length_filter]
  rw [hlen,← List.toFinset_card_of_nodup (unique.filter select)]
  apply Finset.card_le_card
  intro x hx
  have hm := List.mem_filter.mp (List.mem_toFinset.mp hx)
  exact supported x hm.1 (by simpa [select] using hm.2)

/-- A satisfied request in a distinctly labeled tree must be proper and covered. -/
theorem satisfied_request_scope (t : Tree α) (unique : (labels t).Nodup) (r : Request α)
    (satisfied : summarize (queryColor r) t=.resolved 2) :
    [r.close₁,r.close₂,r.far].Nodup ∧ ∀ x∈[r.close₁,r.close₂,r.far], x∈labels t := by
  let Q := [r.close₁,r.close₂,r.far].toFinset
  let S := (labels t).toFinset∩Q
  have hQ : Q.card≤3 := List.toFinset_card_le [r.close₁,r.close₂,r.far]
  have hpieces : 3≤(pieces (queryColor r) t).length := by
    by_contra h
    exact query_summary_few t r (by omega) satisfied
  have hbound : (pieces (queryColor r) t).length≤ S.card := by
    apply pieces_length_bound_generic t unique _ S
    intro x hx hne
    exact Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hx,
      by simpa [Q] using (queryColor_nonempty_generic r x).mp hne⟩
  have hsub : S⊆Q := Finset.inter_subset_right
  have heq : S=Q := Finset.eq_of_subset_of_card_le hsub (hQ.trans (hpieces.trans hbound))
  have hcard : Q.card=3 := by rw [heq] at hbound; omega
  constructor
  · apply List.dedup_eq_self.mp
    apply (List.Sublist.length_eq (List.dedup_sublist [r.close₁,r.close₂,r.far])).mp
    change [r.close₁,r.close₂,r.far].dedup.length=3
    simpa only [Q,List.card_toFinset] using hcard
  · intro x hx
    have hxS : x∈S := by rw [heq]; exact List.mem_toFinset.mpr hx
    exact List.mem_toFinset.mp (Finset.mem_inter.mp hxS).1

def goodRequest (S : Finset α) (r : Request α) : Bool :=
  decide ([r.close₁,r.close₂,r.far].Nodup) &&
    [r.close₁,r.close₂,r.far].all (fun x => decide (x∈S))

@[simp] theorem goodRequest_iff (S : Finset α) (r : Request α) :
    goodRequest S r=true ↔ [r.close₁,r.close₂,r.far].Nodup ∧
      ∀ x∈[r.close₁,r.close₂,r.far], x∈S := by
  simp [goodRequest]

def sanitizedRequests (S : Finset α) (requests : List (Request α)) : List (Request α) :=
  requests.filter (goodRequest S)

def invalidRequestCost (S : Finset α) (requests : List (Request α)) : Nat :=
  ((requests.filter (fun r => !goodRequest S r)).map Request.weight).sum

theorem invalid_request_fixed (S : Finset α) (t : Tree α)
    (unique : (labels t).Nodup) (cover : (labels t).toFinset=S) (r : Request α)
    (invalid : goodRequest S r≠true) : tripleLoss t [r]=r.weight := by
  rw [tripleLoss_one]
  have hne : summarize (queryColor r) t≠.resolved 2 := by
    intro h
    have hscope := satisfied_request_scope t unique r h
    apply invalid
    apply (goodRequest_iff S r).mpr
    exact ⟨hscope.1,fun x hx => cover ▸ List.mem_toFinset.mpr (hscope.2 x hx)⟩
  simp [hne]

/-- Invalid local queries are exactly a fixed nonnegative objective term. -/
theorem sanitize_tripleLoss (S : Finset α) (t : Tree α)
    (unique : (labels t).Nodup) (cover : (labels t).toFinset=S) (requests : List (Request α)) :
    tripleLoss t requests=invalidRequestCost S requests+tripleLoss t (sanitizedRequests S requests) := by
  induction requests with
  | nil => simp [invalidRequestCost,sanitizedRequests,tripleLoss]
  | cons r rs ih =>
    by_cases hr : goodRequest S r=true
    · simpa [invalidRequestCost,sanitizedRequests,hr,tripleLoss,List.sum_map_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih
    · have hfixed := invalid_request_fixed S t unique cover r hr
      have hsplit : tripleLoss t (r::rs)=tripleLoss t [r]+tripleLoss t rs := by simp [tripleLoss]
      rw [hsplit,hfixed,ih]
      simp [invalidRequestCost,sanitizedRequests,hr,Nat.add_assoc]

theorem sanitizedRequests_proper (S : Finset α) (requests : List (Request α)) :
    ∀ r∈sanitizedRequests S requests, [r.close₁,r.close₂,r.far].Nodup ∧
      ∀ x∈[r.close₁,r.close₂,r.far], x∈S := by
  intro r hr
  exact (goodRequest_iff S r).mp (List.mem_filter.mp hr).2

theorem sanitized_approximation (S : Finset α) (T U : Tree α)
    (uniqueT : (labels T).Nodup) (uniqueU : (labels U).Nodup)
    (coverT : (labels T).toFinset=S) (coverU : (labels U).toFinset=S)
    (requests : List (Request α)) (f : ℚ) (hf : 1≤ f)
    (approx : (tripleLoss T (sanitizedRequests S requests) : ℚ)≤
      f*tripleLoss U (sanitizedRequests S requests)) :
    (tripleLoss T requests : ℚ)≤ f*tripleLoss U requests := by
  rw [sanitize_tripleLoss S T uniqueT coverT requests,sanitize_tripleLoss S U uniqueU coverU requests]
  push_cast
  have hconst : (invalidRequestCost S requests : ℚ)≤ f*invalidRequestCost S requests := by
    nlinarith [show (0:ℚ)≤ invalidRequestCost S requests by positivity]
  nlinarith

end QuartetApprox
