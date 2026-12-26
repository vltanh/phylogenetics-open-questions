module
public import StarRefinement.GroupedValue
@[expose] public noncomputable section
namespace StarRefinement

def liftWords (A : Aln α k) : Aln (Option α) k := A.map (fun q i => (q i).map some)
def lowerWords (A : Aln (Option α) k) : Aln α k := A.map (fun q i => (q i).join)

theorem word_lift (A : Aln α k) (i : Fin k) : word (liftWords A) i = (word A i).map some := by
  simp [word,liftWords,List.filterMap_map,List.map_filterMap,Function.comp_def]

theorem lift_legal (A : Aln α k) (w : Fin k → List α) (legal : aligns A w) :
    aligns (liftWords A) (fun i => (w i).map some) := by
  constructor
  · intro q hq
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
    obtain ⟨i,hi⟩ := legal.1 r hr
    exact ⟨i,by simpa using hi⟩
  · intro i
    rw [word_lift,legal.2 i]

theorem unit_lift_price [DecidableEq α] (x y : Option α) :
    unitPrice (x.map some) (y.map some) = unitPrice x y := by
  cases x <;> cases y <;> simp [unitPrice]

theorem unit_lift_column [DecidableEq α] (b : Fin k → Nat) (q : Col α k) :
    priceColumn unitPrice b (fun i => (q i).map some) = priceColumn unitPrice b q := by
  simp only [priceColumn,unit_lift_price]

theorem lift_cost [DecidableEq α] (b : Fin k → Nat) (A : Aln α k) : cost unitPrice b (liftWords A) = cost unitPrice b A := by
  induction A with
  | nil => rfl
  | cons q A ih =>
    simpa only [liftWords,cost,List.map_cons,List.sum_cons,unit_lift_column] using
      congrArg (fun z => priceColumn unitPrice b q+z) ih

theorem mapped_column_valid (A : Aln (Option α) k) (w : Fin k → List α)
    (legal : aligns A (fun i => (w i).map some)) (q : Col (Option α) k) (hq : q ∈ A) (i : Fin k) :
    q i ≠ some none := by
  intro eq
  have mem : none ∈ word A i := List.mem_filterMap.mpr ⟨q,hq,eq⟩
  rw [legal.2 i] at mem
  simpa using mem

theorem lift_join (x : Option (Option α)) (valid : x ≠ some none) : x.join.map some = x := by
  cases x with
  | none => rfl
  | some a => cases a <;> simp_all

theorem lift_lower (A : Aln (Option α) k) (valid : ∀ q ∈ A,∀ i,q i ≠ some none) :
    liftWords (lowerWords A) = A := by
  simp only [liftWords,lowerWords,List.map_map]
  conv_rhs => rw [← List.map_id' A]
  apply List.map_congr_left
  intro q hq
  funext i
  exact lift_join (q i) (valid q hq i)

theorem word_lower (A : Aln (Option α) k) (i : Fin k) :
    word (lowerWords A) i = (word A i).filterMap id := by
  induction A with
  | nil => rfl
  | cons q A ih =>
    cases eq : q i with
    | none => simpa [word,lowerWords,eq] using ih
    | some a => cases a <;> simp_all [word,lowerWords]

theorem lower_legal (A : Aln (Option α) k) (w : Fin k → List α)
    (legal : aligns A (fun i => (w i).map some)) : aligns (lowerWords A) w := by
  constructor
  · intro q hq
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
    obtain ⟨i,hi⟩ := legal.1 r hr
    have valid := mapped_column_valid A w legal r hr i
    refine ⟨i,?_⟩
    cases eq : r i with
    | none => simp [eq] at hi
    | some a => cases a <;> simp_all
  · intro i
    rw [word_lower,legal.2 i]
    simp [List.filterMap_map,Function.comp_def]

theorem option_optimum [DecidableEq α] (b : Fin k → Nat) (w : Fin k → List α) :
    optimum unitPrice b (fun i => (w i).map some) = optimum unitPrice b w := by
  apply le_antisymm
  · obtain ⟨A,legal,value,best⟩ := optimum_attained unitPrice b w
    have bound := optimum_le_cost unitPrice b (fun i => (w i).map some) (liftWords A) (lift_legal A w legal)
    rwa [lift_cost,value] at bound
  · obtain ⟨A,legal,value,best⟩ := optimum_attained unitPrice b (fun i => (w i).map some)
    have valid := mapped_column_valid A w legal
    have roundtrip := lift_lower A valid
    have costEq : cost unitPrice b (lowerWords A) = cost unitPrice b A := by
      rw [← lift_cost b (lowerWords A),roundtrip]
    have bound := optimum_le_cost unitPrice b w (lowerWords A) (lower_legal A w legal)
    rwa [costEq,value] at bound

theorem optimum_empty (d : Price α) (b : Fin k → Nat) : optimum d b (fun _ => []) = 0 := by
  obtain ⟨A,legal,value,best⟩ := optimum_attained d b (fun _ => [])
  have bound := alignment_length A legal.1
  simp only [legal.2,List.length_nil,Finset.sum_const_zero,Nat.le_zero] at bound
  have empty : A = [] := List.length_eq_zero_iff.mp bound
  rw [← value,empty]
  rfl

end StarRefinement
