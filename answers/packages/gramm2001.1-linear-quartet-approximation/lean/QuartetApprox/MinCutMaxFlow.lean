module
public import QuartetApprox.MinCutAugment
@[expose] public section
namespace QuartetApprox.MinCut.Flow
variable {α : Type*} [Fintype α] [DecidableEq α]

def reached (vertices : List α) (c : Capacity α) (f : Assignment α) (s : α) : SearchState α :=
  residualSearch vertices c f (Fintype.card α) (initial s)

theorem initial_seen (s : α) : seen (initial s)={s} := by
  ext x
  by_cases hx : x=s <;> simp [seen,initial,hx]

theorem reached_good (vertices : List α) (c : Capacity α) (f : Assignment α) (s : α) :
    GoodSearch c f s (reached vertices c f s) :=
  search_good vertices c f s _ _ (initial_good c f s)

theorem reached_closed (vertices : List α) (all : ∀ x, x∈vertices)
    (c : Capacity α) (f : Assignment α) (s : α) :
    ∀ x∈seen (reached vertices c f s), ∀ y∉seen (reached vertices c f s), residual c f x y≤0 := by
  apply next_none_closed vertices all c f
  apply search_closed
  rw [initial_seen,Finset.card_singleton]
  omega

/-- Unit Ford–Fulkerson with an explicit augmentation budget. The residual search
scans vertex pairs, stores simple witness paths and uses at most n growth scans. -/
def unitMaxFlow (vertices : List α) (c : Capacity α) (s t : α) :
    Nat → Assignment α → Option (Assignment α × Finset α)
  | 0,_ => none
  | fuel+1,f =>
    let state := reached vertices c f s
    match state t with
    | none => some (f,seen state)
    | some p => unitMaxFlow vertices c s t fuel (augment f p)

/-- No decision oracle or unbounded path enumeration occurs in this algorithm.
Its only augmentation-loop bound is the total integral source capacity. -/
theorem unitMaxFlow_spec (vertices : List α) (all : ∀ x, x∈vertices)
    (c : Capacity α) (s t : α) (different : s≠t) (fuel : Nat) (f : Assignment α)
    (skew : ∀ x y, f x y= -f y x) (bound : ∀ x y, f x y≤(c x y : Int))
    (conservation : ∀ x, x≠s → x≠t → balance f x=0)
    (enough : ((∑ y,c s y : Nat) : Int)<balance f s+(fuel : Int)) :
    ∃ g A, unitMaxFlow vertices c s t fuel f=some (g,A) ∧
      (∀ x y, g x y= -g y x) ∧ (∀ x y, g x y≤(c x y : Int)) ∧
      (∀ x, x≠s → x≠t → balance g x=0) ∧ s∈A ∧ t∉A ∧
      (∀ x∈A, ∀ y∉A, residual c g x y≤0) := by
  induction fuel generalizing f with
  | zero =>
    have hb := value_le_source_capacity c f s bound
    omega
  | succ fuel ih =>
    have good := reached_good vertices c f s
    cases ht : reached vertices c f s t with
    | none =>
      refine ⟨f,seen (reached vertices c f s),?_,skew,bound,conservation,?_,?_,?_⟩
      · simp [unitMaxFlow,ht]
      · have hs := good.2.2
        simp only [seen,Finset.mem_filter,Finset.mem_univ,true_and]
        cases hsrc : reached vertices c f s s with
        | none => exact False.elim (hs hsrc)
        | some p => rfl
      · simp [seen,ht]
      · exact reached_closed vertices all c f s
    | some p =>
      have path := good.1 t p ht
      have hskew := augment_skew f p skew
      have hbound := augment_bound c f s t p bound path
      have hcons := augment_conservation c f s t p path conservation
      have hvalue := augment_value c f s t p path different
      have enough' : ((∑ y,c s y : Nat) : Int)<balance (augment f p) s+(fuel : Int) := by
        rw [hvalue]
        simp only [Nat.cast_add,Nat.cast_one] at enough
        omega
      obtain ⟨g,A,hr,hg,hb,hc,hs,htA,hclosed⟩ := ih (augment f p) hskew hbound hcons enough'
      refine ⟨g,A,?_,hg,hb,hc,hs,htA,hclosed⟩
      simpa [unitMaxFlow,ht] using hr

/-- Starting with zero flow and W+1 attempts always returns a genuine minimum
s-t cut, where W is the source's total integral capacity. -/
theorem zero_flow_minimum (vertices : List α) (all : ∀ x, x∈vertices)
    (c : Capacity α) (s t : α) (different : s≠t) :
    ∃ g A, unitMaxFlow vertices c s t ((∑ y,c s y)+1) (fun _ _ => 0)=some (g,A) ∧
      s∈A ∧ t∉A ∧ ∀ B : Finset α, s∈B → t∉B → cutCapacity c A≤cutCapacity c B := by
  have skew : ∀ x y : α, (0 : Int)= -0 := by intros; omega
  have bound : ∀ x y : α, (0 : Int)≤(c x y : Int) := by intros; omega
  have conservation : ∀ x : α, x≠s → x≠t → balance (fun _ _ : α => 0) x=0 := by
    intros
    simp [balance]
  have enough : ((∑ y,c s y : Nat) : Int)<balance (fun _ _ : α => 0) s+(((∑ y,c s y)+1 : Nat) : Int) := by
    simp [balance]
  obtain ⟨g,A,hr,hg,hb,hc,hs,ht,hclosed⟩ :=
    unitMaxFlow_spec vertices all c s t different _ (fun _ _ => 0) skew bound conservation enough
  refine ⟨g,A,hr,hs,ht,?_⟩
  exact (residual_closed_minimum c g s t A hg hb hc hs ht hclosed).2

end QuartetApprox.MinCut.Flow
