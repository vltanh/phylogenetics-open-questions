module
public import QuartetApprox.MinCutTree
@[expose] public section
namespace QuartetApprox.MinCut

namespace Flow
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Stored residual paths use at most n vertices. -/
theorem residualPath_length (c : Capacity α) (f : Assignment α) (s t : α) (p : List α)
    (path : ResidualPath c f s t p) : p.length≤Fintype.card α := by
  have hn := (residualPath_endpoint c f s t p path).2.2
  rw [← List.toFinset_card_of_nodup hn]
  exact Finset.card_le_univ _

/-- Skew symmetry bounds reverse flow as well as forward flow. -/
theorem residual_range (c : Capacity α) (f : Assignment α)
    (skew : ∀ x y, f x y= -f y x) (bound : ∀ x y, f x y≤(c x y : Int)) (x y : α) :
    0≤residual c f x y ∧ residual c f x y≤(c x y : Int)+(c y x : Int) := by
  have h1 := bound x y
  have h2 := bound y x
  have h3 := skew x y
  unfold residual
  omega

theorem request_capacity_entry_le (requests : List (Request α)) (x y : α) :
    requestCapacity requests x y≤2*(requests.map Request.weight).sum := by
  apply le_trans _ (source_request_capacity_le requests x)
  exact Finset.single_le_sum (fun z _ => Nat.zero_le (requestCapacity requests x z)) (Finset.mem_univ y)

/-- Every residual capacity in a valid run is bounded by four times the original
request weight. This controls unary matrix storage independently of the flow. -/
theorem request_residual_bound (requests : List (Request α)) (f : Assignment α)
    (skew : ∀ x y, f x y= -f y x)
    (bound : ∀ x y, f x y≤(requestCapacity requests x y : Int)) (x y : α) :
    0≤residual (requestCapacity requests) f x y ∧
      residual (requestCapacity requests) f x y≤4*((requests.map Request.weight).sum : Int) := by
  obtain ⟨hn,hb⟩ := residual_range (requestCapacity requests) f skew bound x y
  have hxy := request_capacity_entry_le requests x y
  have hyx := request_capacity_entry_le requests y x
  have hxy' : (requestCapacity requests x y : Int)≤2*((requests.map Request.weight).sum : Int) := by exact_mod_cast hxy
  have hyx' : (requestCapacity requests y x : Int)≤2*((requests.map Request.weight).sum : Int) := by exact_mod_cast hyx
  exact ⟨hn,by omega⟩

/-- A signed feasible flow fits a unary offset representation of length at most
2W, with W any upper bound on the individual capacities. -/
theorem flow_range (c : Capacity α) (f : Assignment α) (W : Nat)
    (capacityBound : ∀ x y, c x y≤W) (skew : ∀ x y, f x y= -f y x)
    (bound : ∀ x y, f x y≤(c x y : Int)) (x y : α) :
    -(W : Int)≤f x y ∧ f x y≤(W : Int) := by
  have h1 := bound x y
  have h2 := bound y x
  have h3 := skew x y
  have h4 : (c x y : Int)≤W := by exact_mod_cast capacityBound x y
  have h5 : (c y x : Int)≤W := by exact_mod_cast capacityBound y x
  omega

def encodedFlow (W : Nat) (f : Assignment α) (x y : α) : Nat := ((W : Int)+f x y).toNat

theorem flow_encoding (c : Capacity α) (f : Assignment α) (W : Nat)
    (capacityBound : ∀ x y, c x y≤W) (skew : ∀ x y, f x y= -f y x)
    (bound : ∀ x y, f x y≤(c x y : Int)) (x y : α) :
    ((encodedFlow W f x y : Nat) : Int)=(W : Int)+f x y ∧ encodedFlow W f x y≤2*W ∧
      (encodedFlow W f x y<W+c x y ↔ 0<residual c f x y) := by
  obtain ⟨hl,hu⟩ := flow_range c f W capacityBound skew bound x y
  have hn : 0≤(W : Int)+f x y := by omega
  have he : (encodedFlow W f x y : Int)=(W : Int)+f x y := Int.toNat_of_nonneg hn
  refine ⟨he,?_,?_⟩
  · have hh : (encodedFlow W f x y : Int)≤2*(W : Int) := by rw [he]; omega
    exact_mod_cast hh
  · have hcast : encodedFlow W f x y<W+c x y ↔
        (encodedFlow W f x y : Int)<(W : Int)+(c x y : Int) := by norm_cast
    rw [hcast,he]
    unfold residual
    omega

/-- Canonical array positions enumerate precisely the finite network vertices. -/
theorem sorted_vertices_properties [LinearOrder α] :
    ((Finset.univ : Finset α).sort (·≤·)).length=Fintype.card α ∧
      ((Finset.univ : Finset α).sort (·≤·)).Nodup ∧
      ∀ x : α, x∈((Finset.univ : Finset α).sort (·≤·)) := by
  simp


end Flow

def internalNodes : Tree Nat → Nat
  | .tip _ => 0
  | .fork l r => internalNodes l+internalNodes r+1

/-- Actual calls of the recursive program to the global-cut subroutine. -/
def cutCalls : Nat → Finset Nat → List (Request Nat) → Nat
  | 0,_,_ => 0
  | fuel+1,V,requests =>
    if V.card≤1 then 0 else
      let A := cutSide V requests
      cutCalls fuel A (restrictRequests A requests)+
        cutCalls fuel (V\A) (restrictRequests (V\A) requests)+1

theorem internalNodes_leaves (t : Tree Nat) : internalNodes t+1=(labels t).length := by
  induction t with
  | tip x => simp [internalNodes,labels]
  | fork l r ihl ihr => simp [internalNodes,labels]; omega

theorem cutCalls_internal (fuel : Nat) (V : Finset Nat) (requests : List (Request Nat)) :
    cutCalls fuel V requests=internalNodes (buildTree fuel V requests) := by
  induction fuel generalizing V requests with
  | zero => simp [cutCalls,buildTree,internalNodes]
  | succ fuel ih =>
    by_cases hs : V.card≤1
    · simp [cutCalls,buildTree,hs,internalNodes]
    · simp [cutCalls,buildTree,hs,internalNodes,ih]

/-- A complete run makes exactly n−1 global-cut calls, rather than branching
through exponentially many recursive subproblems. -/
theorem cutCalls_count (fuel : Nat) (V : Finset Nat) (requests : List (Request Nat))
    (nonempty : V.Nonempty) (enough : V.card≤fuel)
    (cover : ∀ q∈requests, ∀ x∈[q.close₁,q.close₂,q.far], x∈V) :
    cutCalls fuel V requests=V.card-1 := by
  obtain ⟨hn,hs,hr⟩ := buildTree_spec fuel V requests nonempty enough cover
  have hc : (labels (buildTree fuel V requests)).length=V.card := by
    calc
      _ = ((labels (buildTree fuel V requests)).toFinset).card := (List.toFinset_card_of_nodup hn).symm
      _ = V.card := congrArg Finset.card hs
  have hh := internalNodes_leaves (buildTree fuel V requests)
  rw [← cutCalls_internal,hc] at hh
  omega

theorem restrict_weight_le (A : Finset Nat) (requests : List (Request Nat)) :
    ((restrictRequests A requests).map Request.weight).sum≤(requests.map Request.weight).sum := by
  induction requests with
  | nil => simp [restrictRequests]
  | cons q rs ih =>
    by_cases hq : within A q <;> simp [restrictRequests,hq] at ih ⊢ <;> omega

end QuartetApprox.MinCut
