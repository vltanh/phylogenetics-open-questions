module
public import QuartetApprox.MinCutBasics
@[expose] public section
namespace QuartetApprox.MinCut.Flow

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Directed capacities represent both directions of an undirected edge. -/
abbrev Capacity (α : Type*) := α → α → Nat
abbrev Assignment (α : Type*) := α → α → Int

def balance (f : Assignment α) (x : α) : Int := ∑ y, f x y

def cutCapacity (c : Capacity α) (A : Finset α) : Nat :=
  ∑ x ∈ A, ∑ y ∈ Aᶜ, c x y

def cutFlux (f : Assignment α) (A : Finset α) : Int :=
  ∑ x ∈ A, ∑ y ∈ Aᶜ, f x y

/-- Residual capacities are integers; the capacity bound makes them nonnegative. -/
def residual (c : Capacity α) (f : Assignment α) (x y : α) : Int := (c x y : Int)-f x y

theorem internal_flux_zero (f : Assignment α) (A : Finset α)
    (skew : ∀ x y, f x y = -f y x) : (∑ x ∈ A, ∑ y ∈ A, f x y)=0 := by
  have hs : (∑ x ∈ A, ∑ y ∈ A, f x y)=-(∑ x ∈ A, ∑ y ∈ A, f x y) := by
    calc
      _ = ∑ y ∈ A, ∑ x ∈ A, f x y := Finset.sum_comm
      _ = ∑ y ∈ A, ∑ x ∈ A, -f y x := by
        exact Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun x _ => skew x y))
      _ = _ := by simp
  omega

/-- Internal flow cancels in an actual cut, leaving its outward flux. -/
theorem sum_balance (f : Assignment α) (A : Finset α)
    (skew : ∀ x y, f x y = -f y x) :
    (∑ x ∈ A, balance f x)=cutFlux f A := by
  have split (x : α) : balance f x=(∑ y∈A,f x y)+(∑ y∈Aᶜ,f x y) := by
    exact (Finset.sum_add_sum_compl A (f x)).symm
  simp_rw [split]
  rw [Finset.sum_add_distrib,internal_flux_zero f A skew,zero_add]
  rfl

theorem source_cut_flux (f : Assignment α) (s t : α) (A : Finset α)
    (skew : ∀ x y, f x y = -f y x)
    (conservation : ∀ x, x≠s → x≠t → balance f x=0)
    (hs : s∈A) (ht : t∉A) : cutFlux f A=balance f s := by
  rw [← sum_balance f A skew]
  apply Finset.sum_eq_single s
  · intro x hx hxs
    apply conservation x hxs
    intro hxt
    subst x
    exact ht hx
  · intro hn
    exact False.elim (hn hs)

/-- Every feasible flow is bounded above by every separating cut. -/
theorem value_le_cut (c : Capacity α) (f : Assignment α) (s t : α) (A : Finset α)
    (skew : ∀ x y, f x y = -f y x)
    (bound : ∀ x y, f x y≤(c x y : Int))
    (conservation : ∀ x, x≠s → x≠t → balance f x=0)
    (hs : s∈A) (ht : t∉A) : balance f s≤(cutCapacity c A : Int) := by
  rw [← source_cut_flux f s t A skew conservation hs ht]
  unfold cutFlux cutCapacity
  push_cast
  exact Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun y _ => bound x y))

/-- A residual search with no outgoing residual edge supplies an exact min-cut
certificate, by flow conservation and saturation alone. -/
theorem residual_closed_minimum (c : Capacity α) (f : Assignment α) (s t : α)
    (A : Finset α) (skew : ∀ x y, f x y = -f y x)
    (bound : ∀ x y, f x y≤(c x y : Int))
    (conservation : ∀ x, x≠s → x≠t → balance f x=0)
    (hs : s∈A) (ht : t∉A)
    (closed : ∀ x∈A, ∀ y∉A, residual c f x y≤0) :
    balance f s=(cutCapacity c A : Int) ∧
      ∀ B : Finset α, s∈B → t∉B → cutCapacity c A≤cutCapacity c B := by
  have saturated : ∀ x∈A, ∀ y∈Aᶜ, f x y=(c x y : Int) := by
    intro x hx y hy
    have hh := closed x hx y (by simpa using hy)
    unfold residual at hh
    exact le_antisymm (bound x y) (by omega)
  have exactValue : balance f s=(cutCapacity c A : Int) := by
    rw [← source_cut_flux f s t A skew conservation hs ht]
    unfold cutFlux cutCapacity
    push_cast
    exact Finset.sum_congr rfl (fun x hx => Finset.sum_congr rfl (fun y hy => saturated x hx y hy))
  refine ⟨exactValue,?_⟩
  intro B hsB htB
  have hv := value_le_cut c f s t B skew bound conservation hsB htB
  rw [exactValue] at hv
  exact_mod_cast hv

/-- The integral augmentation count is bounded by the source's total capacity. -/
theorem value_le_source_capacity (c : Capacity α) (f : Assignment α) (s : α)
    (bound : ∀ x y, f x y≤(c x y : Int)) :
    balance f s≤((∑ y, c s y : Nat) : Int) := by
  unfold balance
  push_cast
  exact Finset.sum_le_sum (fun y _ => bound s y)

end QuartetApprox.MinCut.Flow
