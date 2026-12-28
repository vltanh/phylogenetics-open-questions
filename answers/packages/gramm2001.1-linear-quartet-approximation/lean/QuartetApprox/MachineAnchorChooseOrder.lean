module
public import QuartetApprox.MachineAnchorQuadLoops
@[expose] public section
namespace QuartetApprox.AnchorInputMachine

theorem choose_filter (k : Nat) (p : Nat → Bool) (xs : List Nat) :
    choose k (xs.filter p)=(choose k xs).filter (fun q => q.all p) := by
  induction xs generalizing k with
  | nil => cases k <;> simp [choose,List.filter_cons]
  | cons x xs ih =>
    cases k with
    | zero => simp [choose,List.filter_cons]
    | succ k =>
      cases hp : p x <;> simp [choose,hp,ih,List.filter_append,List.filter_map,List.all_cons,Function.comp_def]

/-- Lexicographic first-coordinate grouping of the exact original choose
list, including its order. -/
theorem choose_range_first (k n : Nat) :
    choose (k+1) (List.range n)=(List.range n).flatMap
      (fun x => (choose k ((List.range n).filter (fun y => decide (x<y)))).map (x::·)) := by
  induction n generalizing k with
  | zero => simp [choose,List.filter_cons]
  | succ n ih =>
    calc
      choose (k+1) (List.range (n+1))=
          (choose k (List.range n)).map (fun q => 0::q.map Nat.succ)++
          ((List.range n).flatMap
            (fun x => (choose k ((List.range n).filter (fun y => decide (x<y)))).map (x::·))).map (List.map Nat.succ) := by
        rw [List.range_succ_eq_map,choose,choose_map,choose_map,ih k]
        simp only [List.map_map,Function.comp_def]
      _ = _ := by
        simp [List.range_succ_eq_map,choose_map,List.flatMap_map,List.map_flatMap,List.map_map,
          List.filter_map,Function.comp_def]

theorem choose_range_above (k n lower : Nat) :
    choose (k+1) ((List.range n).filter (fun y => decide (lower<y)))=
      (List.range n).flatMap (fun x => if lower<x then
        (choose k ((List.range n).filter (fun y => decide (x<y)))).map (x::·) else []) := by
  rw [choose_filter,choose_range_first,List.filter_flatMap]
  apply List.flatMap_congr
  intro x hx
  by_cases hl : lower<x
  · have hkeep : (choose k ((List.range n).filter (fun y => decide (x<y)))).filter
        (fun q => (x::q).all (fun y => decide (lower<y)))=
        choose k ((List.range n).filter (fun y => decide (x<y))) := by
      apply List.filter_eq_self.mpr
      intro q hq
      have htail : q.all (fun y => decide (lower<y))=true := by
        apply List.all_eq_true.mpr
        intro y hy
        have hf := ((mem_choose k _ q).mp hq).1.subset hy
        have hxy : x<y := by simpa using (List.mem_filter.mp hf).2
        simpa using Nat.lt_trans hl hxy
      simp only [List.all_cons,decide_eq_true hl,htail,Bool.and_self]
    simpa only [List.filter_map,Function.comp_def,hkeep,hl,ite_true]
  · simp [List.filter_map,List.all_cons,hl]

def quadQueries (n : Nat) : List (List Nat) :=
  (List.range n).flatMap (fun x => (List.range n).flatMap (fun y =>
    (List.range n).flatMap (fun z => (List.range n).flatMap
      (fun w => if StrictQuad x y z w then [[x,y,z,w]] else []))))

theorem choose_range_quad (n : Nat) : choose 4 (List.range n)=quadQueries n := by
  rw [show (4 : Nat)=3+1 by omega,choose_range_first]
  simp_rw [choose_range_above]
  simp only [choose,List.map_flatMap,List.map_map,Function.comp_def,apply_ite,List.map_cons,List.map_nil]
  unfold quadQueries
  apply List.flatMap_congr
  intro x hx
  apply List.flatMap_congr
  intro y hy
  by_cases hxy : x<y
  · simp only [hxy,ite_true]
    apply List.flatMap_congr
    intro z hz
    by_cases hyz : y<z <;> simp [StrictQuad,hxy,hyz]
  · simp [StrictQuad,hxy]

end QuartetApprox.AnchorInputMachine
