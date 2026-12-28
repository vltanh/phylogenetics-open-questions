module
public import QuartetApprox.MinCutWordEncoding
@[expose] public section
namespace QuartetApprox.MinCut.Flow
variable {α : Type*} [Fintype α] [DecidableEq α]

def edgeUpdate (f : Assignment α) (x y : α) : Assignment α := fun u v => f u v+arc x y u v

theorem edgeUpdate_eq_augment (f : Assignment α) (x y : α) :
    edgeUpdate f x y=augment f [y,x] := by
  funext u v
  simp [edgeUpdate,augment,pathFlow]

theorem edgeUpdate_forward (f : Assignment α) (x y : α) (hne : x≠y) :
    edgeUpdate f x y x y=f x y+1 := by simp [edgeUpdate,arc,hne,Ne.symm hne]

theorem edgeUpdate_reverse (f : Assignment α) (x y : α) (hne : x≠y) :
    edgeUpdate f x y y x=f y x-1 := by simp [edgeUpdate,arc,hne,Ne.symm hne]; ring

theorem edgeUpdate_away (f : Assignment α) (x y u v : α)
    (forward : ¬(u=x ∧ v=y)) (reverse : ¬(u=y ∧ v=x)) : edgeUpdate f x y u v=f u v := by
  have h1 : (if u=x then if v=y then (1 : Int) else 0 else 0)=0 := by
    by_cases hu : u=x
    · have hv : v≠y := fun h => forward ⟨hu,h⟩
      simp [hu,hv]
    · simp [hu]
  have h2 : (if u=y then if v=x then (1 : Int) else 0 else 0)=0 := by
    by_cases hu : u=y
    · have hv : v≠x := fun h => reverse ⟨hu,h⟩
      simp [hu,hv]
    · simp [hu]
  simp only [edgeUpdate,arc,h1,h2,sub_self,add_zero]

theorem edgeUpdate_bound (c : Capacity α) (f : Assignment α) (x y : α) (hne : x≠y)
    (bound : ∀ u v,f u v≤(c u v : Int)) (positive : 0<residual c f x y) :
    ∀ u v,edgeUpdate f x y u v≤(c u v : Int) := by
  rw [edgeUpdate_eq_augment]
  exact augment_bound c f x y [y,x] bound (.extend .source (by simp [hne,Ne.symm hne]) positive)

theorem edgeUpdate_skew (f : Assignment α) (x y : α) (skew : ∀ u v,f u v= -f v u) :
    ∀ u v,edgeUpdate f x y u v= -edgeUpdate f x y v u := by
  rw [edgeUpdate_eq_augment]
  exact augment_skew f [y,x] skew

theorem encoded_edge_forward (c : Capacity α) (f : Assignment α) (W : Nat)
    (capBound : ∀ u v,c u v≤W) (skew : ∀ u v,f u v= -f v u)
    (bound : ∀ u v,f u v≤(c u v : Int)) (x y : α) (hne : x≠y) (positive : 0<residual c f x y) :
    encodedFlow W (edgeUpdate f x y) x y=encodedFlow W f x y+1 := by
  have old := (flow_encoding c f W capBound skew bound x y).1
  have next := (flow_encoding c (edgeUpdate f x y) W capBound (edgeUpdate_skew f x y skew)
    (edgeUpdate_bound c f x y hne bound positive) x y).1
  rw [edgeUpdate_forward f x y hne] at next
  omega

theorem encoded_edge_reverse (c : Capacity α) (f : Assignment α) (W : Nat)
    (capBound : ∀ u v,c u v≤W) (skew : ∀ u v,f u v= -f v u)
    (bound : ∀ u v,f u v≤(c u v : Int)) (x y : α) (hne : x≠y) (positive : 0<residual c f x y) :
    0<encodedFlow W f y x ∧
      encodedFlow W (edgeUpdate f x y) y x=encodedFlow W f y x-1 := by
  have old := (flow_encoding c f W capBound skew bound y x).1
  have next := (flow_encoding c (edgeUpdate f x y) W capBound (edgeUpdate_skew f x y skew)
    (edgeUpdate_bound c f x y hne bound positive) y x).1
  rw [edgeUpdate_reverse f x y hne] at next
  omega

theorem residualPath_congr (c : Capacity α) (f g : Assignment α) (s t : α) (p : List α)
    (path : ResidualPath c f s t p) (same : ∀ u∈p,∀ v∈p,g u v=f u v) : ResidualPath c g s t p := by
  induction path with
  | source => exact .source
  | @extend x y p path fresh positive ih =>
    have tail : ∀ u∈p,∀ v∈p,g u v=f u v := by
      intro u hu v hv
      exact same u (List.mem_cons_of_mem y hu) v (List.mem_cons_of_mem y hv)
    apply ResidualPath.extend (ih tail) fresh
    unfold residual at positive ⊢
    rw [same x (List.mem_cons_of_mem y (residualPath_endpoint c f s x p path).2.1) y (by simp)]
    exact positive

/-- After updating the first edge of a reverse simple residual path, the
remaining path is still residual: its vertices exclude the removed head. -/
theorem residualPath_tail_update (c : Capacity α) (f : Assignment α) (s x y : α) (p : List α)
    (path : ResidualPath c f s x p) (fresh : y∉p) : ResidualPath c (edgeUpdate f x y) s x p := by
  apply residualPath_congr c f _ s x p path
  intro u hu v hv
  exact edgeUpdate_away f x y u v (fun h => fresh (h.2 ▸ hv)) (fun h => fresh (h.1 ▸ hu))

theorem augment_tail_first (f : Assignment α) (x y : α) (p : List α) :
    augment (edgeUpdate f x y) (x::p)=augment f (y::x::p) := by
  funext u v
  simp only [augment,edgeUpdate,pathFlow]
  ring

end QuartetApprox.MinCut.Flow
