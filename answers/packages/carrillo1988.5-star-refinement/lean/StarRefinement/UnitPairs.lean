module
public import StarRefinement.PairGlue
@[expose] public noncomputable section
namespace StarRefinement

theorem unit_metric [DecidableEq α] : metric (unitPrice (α := α)) := by
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · intro x y; unfold unitPrice; split <;> norm_num
  · intro x y; simp [unitPrice,eq_comm]
  · intro x; simp [unitPrice]
  · intro x y z
    by_cases xy : x = y <;> by_cases yz : y = z <;> by_cases xz : x = z <;>
      simp_all [unitPrice]
  · intro x y zero
    by_contra ne
    simp [unitPrice,ne] at zero

def symbolMass (x : Option α) : ℝ := if x.isSome then 1 else 0

def unitDefect [DecidableEq α] (x y : Option α) : ℝ := unitPrice x y-symbolMass y+symbolMass x

theorem unitDefect_nonneg [DecidableEq α] (x y : Option α) : 0 ≤ unitDefect x y := by
  cases x <;> cases y <;> simp [unitDefect,unitPrice,symbolMass] <;> split <;> norm_num

theorem unitDefect_zero [DecidableEq α] (x y : Option α) :
    unitDefect x y = 0 ↔ x = none ∨ y = x := by
  cases x <;> cases y <;> simp [unitDefect,unitPrice,symbolMass,eq_comm] <;> norm_num

theorem defect_sum [DecidableEq α] (P : List (PairCol α)) :
    (P.map (fun q => unitDefect q.1 q.2)).sum =
      pairCost unitPrice P-((P.filterMap Prod.snd).length:ℝ)+(P.filterMap Prod.fst).length := by
  induction P with
  | nil => simp [pairCost]
  | cons q P ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [ih]
    rcases q with ⟨x,y⟩
    cases x <;> cases y <;>
      simp [unitDefect,symbolMass,pairCost,Nat.cast_add] <;> ring

theorem pair_length_lower [DecidableEq α] (P : List (PairCol α)) :
    ((P.filterMap Prod.snd).length:ℝ)-(P.filterMap Prod.fst).length ≤ pairCost unitPrice P := by
  have nonneg : 0 ≤ (P.map (fun q => unitDefect q.1 q.2)).sum := by
    apply List.sum_nonneg
    intro z hz
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hz
    exact unitDefect_nonneg q.1 q.2
  rw [defect_sum] at nonneg
  linarith

theorem distance_length_lower [DecidableEq α] (u v : List α) :
    (v.length:ℝ)-u.length ≤ distance unitPrice u v := by
  obtain ⟨P,hp,score,best⟩ := pair_attained unitPrice u v
  have bound := pair_length_lower P
  rwa [hp.2.1,hp.2.2,score] at bound

theorem tight_pair_matches [DecidableEq α] (P : List (PairCol α))
    (tight : pairCost unitPrice P = ((P.filterMap Prod.snd).length:ℝ)-(P.filterMap Prod.fst).length) :
    ∀ q ∈ P, q.1 = none ∨ q.2 = q.1 := by
  have total : (P.map (fun q => unitDefect q.1 q.2)).sum = 0 := by rw [defect_sum,tight];ring
  intro q hq
  have bound : unitDefect q.1 q.2 ≤ (P.map (fun q => unitDefect q.1 q.2)).sum := by
    apply List.single_le_sum
    · intro z hz
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hz
      exact unitDefect_nonneg r.1 r.2
    · exact List.mem_map.mpr ⟨q,hq,rfl⟩
  rw [total] at bound
  exact (unitDefect_zero q.1 q.2).mp (le_antisymm bound (unitDefect_nonneg q.1 q.2))

theorem matching_pair_sublist (P : List (PairCol α)) (matching : ∀ q ∈ P, q.1 = none ∨ q.2 = q.1) :
    (P.filterMap Prod.fst).Sublist (P.filterMap Prod.snd) := by
  induction P with
  | nil => exact List.Sublist.refl _
  | cons q P ih =>
    have head  := matching q (by simp)
    have tail := ih (fun q hq => matching q (by simp [hq]))
    rcases q with ⟨x,y⟩
    rcases head with eq|eq
    · cases eq
      cases y with
      | none => simpa using tail
      | some a => simpa using (List.Sublist.cons a tail)
    · cases eq
      cases x with
      | none => simpa using tail
      | some a => simpa using List.Sublist.cons₂ a tail

theorem empty_pair_unique (P : List (PairCol α)) (legal : ∀ q ∈ P, q.1.isSome || q.2.isSome)
    (empty : P.filterMap Prod.fst = []) :
    P = (P.filterMap Prod.snd).map (fun x => (none,some x)) := by
  induction P with
  | nil => rfl
  | cons q P ih =>
    have head := legal q (by simp)
    have cleanTail : ∀ q ∈ P, q.1.isSome || q.2.isSome := fun q hq => legal q (by simp [hq])
    rcases q with ⟨x,y⟩
    cases x with
    | some a => simp at empty
    | none =>
      cases y with
      | none => simp at head
      | some a =>
        have tailEmpty : P.filterMap Prod.fst = [] := by simpa using empty
        have tail := ih cleanTail tailEmpty
        simpa only [List.filterMap_cons,List.map_cons] using congrArg (List.cons (none,some a)) tail

end StarRefinement
