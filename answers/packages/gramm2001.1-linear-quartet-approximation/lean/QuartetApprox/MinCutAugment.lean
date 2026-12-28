module
public import QuartetApprox.MinCutReach
@[expose] public section
namespace QuartetApprox.MinCut.Flow
variable {α : Type*} [Fintype α] [DecidableEq α]

def arc (x y : α) : Assignment α := fun u v =>
  (if u=x then if v=y then 1 else 0 else 0)-(if u=y then if v=x then 1 else 0 else 0)

/-- One unit is sent along every edge of the saved reverse residual path. -/
def pathFlow : List α → Assignment α
  | x::y::p => fun u v => pathFlow (y::p) u v+arc y x u v
  | _ => fun _ _ => 0

def augment (f : Assignment α) (p : List α) : Assignment α := fun u v => f u v+pathFlow p u v

theorem arc_skew (x y u v : α) : arc x y u v = -arc x y v u := by
  by_cases h1 : u=x <;> by_cases h2 : u=y <;> by_cases h3 : v=x <;> by_cases h4 : v=y <;>
    simp_all [arc] <;> omega

theorem arc_balance (x y u : α) : balance (arc x y) u=
    (if u=x then 1 else 0)-(if u=y then 1 else 0) := by
  unfold balance arc
  simp only [Finset.sum_sub_distrib,Finset.sum_ite_irrel]
  simp

theorem pathFlow_skew (p : List α) (u v : α) : pathFlow p u v= -pathFlow p v u := by
  induction p using List.twoStepInduction with
  | nil => simp [pathFlow]
  | singleton x => simp [pathFlow]
  | cons_cons x y p _ ih =>
    simp only [pathFlow]
    rw [ih y,arc_skew y x]
    ring

theorem pathFlow_away (p : List α) (z : α) (hz : z∉p) :
    (∀ u, pathFlow p z u=0) ∧ (∀ u, pathFlow p u z=0) := by
  induction p using List.twoStepInduction with
  | nil => simp [pathFlow]
  | singleton x => simp [pathFlow]
  | cons_cons x y p _ ih =>
    have hx : z≠x := by intro h; subst z; exact hz (by simp)
    have hy : z≠y := by intro h; subst z; exact hz (by simp)
    have ht : z∉y::p := by intro h; exact hz (List.mem_cons_of_mem x h)
    obtain ⟨hl,hr⟩ := ih y ht
    constructor <;> intro u <;> simp [pathFlow,hl,hr,arc,hx,hy]

theorem residualPath_endpoint (c : Capacity α) (f : Assignment α) (s x : α) (p : List α)
    (path : ResidualPath c f s x p) : p.head?=some x ∧ x∈p ∧ p.Nodup := by
  induction path with
  | source => simp
  | extend hp fresh positive ih =>
    exact ⟨rfl,by simp,List.nodup_cons.mpr ⟨fresh,ih.2.2⟩⟩

theorem residualPath_balance (c : Capacity α) (f : Assignment α) (s x : α) (p : List α)
    (path : ResidualPath c f s x p) (u : α) :
    balance (pathFlow p) u=(if u=s then 1 else 0)-(if u=x then 1 else 0) := by
  induction path with
  | source => simp [pathFlow,balance]
  | @extend x y p hp fresh positive ih =>
    have hhead := (residualPath_endpoint c f s x p hp).1
    cases p with
    | nil => simp at hhead
    | cons z p =>
      have hz : z=x := by simpa using hhead
      subst z
      change (∑ v, (pathFlow (x::p) u v+arc x y u v))=_
      rw [Finset.sum_add_distrib]
      change balance (pathFlow (x::p)) u+balance (arc x y) u=_
      rw [ih,arc_balance]
      omega

/-- Unit augmentation preserves every actual directed capacity bound. -/
theorem augment_bound (c : Capacity α) (f : Assignment α) (s x : α) (p : List α)
    (bound : ∀ u v, f u v≤(c u v : Int)) (path : ResidualPath c f s x p) :
    ∀ u v, augment f p u v≤(c u v : Int) := by
  induction path with
  | source => simpa [augment,pathFlow] using bound
  | @extend x y p hp fresh positive ih =>
    have endpoints := residualPath_endpoint c f s x p hp
    have hxy : x≠y := by intro h; subst x; exact fresh endpoints.2.1
    obtain ⟨fromY,toY⟩ := pathFlow_away p y fresh
    have hhead := endpoints.1
    cases p with
    | nil => simp at hhead
    | cons z p =>
      have hz : z=x := by simpa using hhead
      subst z
      intro u v
      change f u v+(pathFlow (x::p) u v+arc x y u v)≤_
      by_cases hpos : u=x ∧ v=y
      · obtain ⟨rfl,rfl⟩ := hpos
        rw [toY]
        simp only [arc,ite_true,ite_false,hxy,Ne.symm hxy,zero_add,add_zero,sub_zero]
        unfold residual at positive
        omega
      by_cases hneg : u=y ∧ v=x
      · obtain ⟨rfl,rfl⟩ := hneg
        rw [fromY]
        simp only [arc,ite_true,ite_false,hxy,Ne.symm hxy,zero_add,add_zero,zero_sub]
        have hb := bound u v
        omega
      have hzarc : arc x y u v=0 := by
        have ha : (if u=x then if v=y then (1 : Int) else 0 else 0)=0 := by
          by_cases hux : u=x
          · have hny : v≠y := fun h => hpos ⟨hux,h⟩
            simp [hux,hny]
          · simp [hux]
        have hb : (if u=y then if v=x then (1 : Int) else 0 else 0)=0 := by
          by_cases huy : u=y
          · have hnx : v≠x := fun h => hneg ⟨huy,h⟩
            simp [huy,hnx]
          · simp [huy]
        exact show _ from (by unfold arc; rw [ha,hb]; simp)
      rw [hzarc,add_zero]
      exact ih u v

theorem augment_skew (f : Assignment α) (p : List α) (skew : ∀ u v, f u v= -f v u) :
    ∀ u v, augment f p u v= -augment f p v u := by
  intro u v
  unfold augment
  rw [skew u v,pathFlow_skew p u v]
  ring

theorem augment_balance (c : Capacity α) (f : Assignment α) (s t : α) (p : List α)
    (path : ResidualPath c f s t p) (u : α) :
    balance (augment f p) u=balance f u+(if u=s then 1 else 0)-(if u=t then 1 else 0) := by
  unfold balance augment
  rw [Finset.sum_add_distrib]
  change balance f u+balance (pathFlow p) u=balance f u+(if u=s then 1 else 0)-(if u=t then 1 else 0)
  rw [residualPath_balance c f s t p path u]
  ring

theorem augment_conservation (c : Capacity α) (f : Assignment α) (s t : α) (p : List α)
    (path : ResidualPath c f s t p)
    (conservation : ∀ u, u≠s → u≠t → balance f u=0) :
    ∀ u, u≠s → u≠t → balance (augment f p) u=0 := by
  intro u hus hut
  rw [augment_balance c f s t p path u]
  simp [hus,hut,conservation u hus hut]

theorem augment_value (c : Capacity α) (f : Assignment α) (s t : α) (p : List α)
    (path : ResidualPath c f s t p) (different : s≠t) :
    balance (augment f p) s=balance f s+1 := by
  rw [augment_balance c f s t p path s]
  simp [different]

end QuartetApprox.MinCut.Flow
