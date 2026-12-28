module

public import AllLevelsAPX.Certificate

@[expose] public section

noncomputable section
namespace AllLevelsAPX
open Finset
open scoped Classical BigOperators

namespace Ladder

variable {k i j a b t : ℕ}

def P (k i : ℕ) := 6*k+10+2*i
def Y (k i : ℕ) := P k i+1
def lanes (k j : ℕ) :=
  [(leftNode j,sinkNode j),(leftNode j,if j+2 < k then leftNode (j+1) else sinkNode (k-1)),
   (rightNode j,sinkNode j),(rightNode j,if j+2 < k then rightNode (j+1) else sinkNode (k-1))]

theorem rail_row (hk : 2 ≤ k) (hj : j+1 < k) (ht : t < 4) :
    (generator k).arcs[2+4*j+t]? = (lanes k j)[t]? := by
  have len (n : ℕ) : ((List.range n).flatMap (lanes k)).length = 4*n := by
    simp [List.length_flatMap,lanes,Nat.mul_comm]
  have row (n : ℕ) (h : j < n) :
      ((List.range n).flatMap (lanes k))[4*j+t]? = (lanes k j)[t]? := by
    induction n with
    | zero => omega
    | succ n ih =>
      rw [List.range_succ,List.flatMap_append,List.flatMap_singleton]
      by_cases eq : n = j
      · subst n
        rw [List.getElem?_append_right (by rw [len]; omega),len,
          show 4*j+t-4*j=t by omega]
      · rw [List.getElem?_append_left (by rw [len]; omega)]
        exact ih (by omega)
  unfold generator
  rw [ite_eq_right (by omega : ¬ k ≤ 1)]
  change ([(0,leftNode 0),(0,rightNode 0)] ++
    (List.range (k-1)).flatMap (lanes k))[2+4*j+t]? = _
  rw [List.getElem?_append_right (by simp;omega)]
  simpa [Nat.add_assoc] using row (k-1) (by omega)

theorem side (hk : 2 ≤ k) (hi : i < 5*k-2) : markers k i = [i] := by
  have shape : markerSides k = List.range (5*k-2) := by
    simp [markerSides,generator,show k ≠ 1 by omega,show ¬k ≤ 1 by omega,List.length_flatMap]
    congr 1; omega
  have h (j : ℕ) : j ∈ markers k i ↔ j = i := by
    simp only [markers,List.mem_filter,List.mem_range,shape,List.length_range]
    constructor
    · rintro ⟨hj,p⟩
      simpa [List.getElem?_range hj] using p
    · rintro rfl
      exact ⟨hi,beq_iff_eq.mpr (List.getElem?_range hi)⟩
  have nd : (markers k i).Nodup := List.nodup_range.filter _
  have live := (h i).mpr rfl
  cases eq : markers k i with
  | nil => rw [eq] at live; contradiction
  | cons a l =>
    have ai := (h a).mp (by simp [eq])
    rw [eq] at nd
    cases l with
    | nil => rw [ai]
    | cons b l =>
      have bi := (h b).mp (by simp [eq])
      simp [ai,bi] at nd

def pathEdges (k i : ℕ) :=
  let e := (generator k).arcs[i]?.getD (0,0)
  [(e.1,P k i),(P k i,e.2),(P k i,Y k i)]

def sinkEdges (k j : ℕ) := [(sinkNode j,Y k (4*k-2+j))]

theorem arcs (hk : 2 ≤ k) :
    (frame k).arcs = (List.range (4*k-2)).flatMap (pathEdges k) ++
      (List.range k).flatMap (sinkEdges k) := by
  have edges := generator_edges k (by omega)
  have sinks : (generator k).sinks = (List.range k).map sinkNode := by
    simp [generator,show ¬k ≤ 1 by omega]
  simp only [frame,edges,sinks,List.length_map,List.length_range]
  congr 1
  · apply List.flatMap_congr
    intro i hi
    have := List.mem_range.mp hi
    rw [side hk (by omega)]
    rfl
  · apply List.flatMap_congr
    intro j hj
    have := List.mem_range.mp hj
    rw [side hk (by omega)]
    simp [List.getElem?_range this,sinkEdges,Y,P]

theorem arc_count (hk : 2 ≤ k) : (frame k).arcs.length = 13*k-6 := by
  rw [arcs hk]
  simp [List.length_flatMap, pathEdges, sinkEdges]
  omega

theorem via (hk : 2 ≤ k) (edge : (generator k).arcs[i]? = some (a,b)) :
    (frame k).toGraph.rel a (P k i) ∧ (frame k).toGraph.rel (P k i) b ∧
      (frame k).toGraph.rel (P k i) (Y k i) := by
  have hi : i < 4*k-2 := by
    rw [← generator_edges k (by omega)]
    exact List.getElem?_eq_some_iff.mp edge |>.choose
  have includes (e : ℕ × ℕ) (he : e ∈ [(a,P k i),(P k i,b),(P k i,Y k i)]) :
      e ∈ (frame k).arcs := by
    rw [arcs hk]
    exact List.mem_append_left _ (List.mem_flatMap.mpr
      ⟨i,List.mem_range.mpr hi,by simpa [pathEdges,edge] using he⟩)
  exact ⟨includes _ (by simp),includes _ (by simp),includes _ (by simp)⟩

theorem tip (hk : 2 ≤ k) (hj : j < k) :
    (frame k).toGraph.rel (sinkNode j) (Y k (4*k-2+j)) := by
  unfold Graph.rel
  rw [arcs hk]
  exact List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨j,List.mem_range.mpr hj,List.mem_singleton.mpr rfl⟩)

def segment (k i a b : ℕ) :=
  (frame k).toGraph.rel a (P k i) ∧ (frame k).toGraph.rel (P k i) b ∧
    (frame k).toGraph.rel (P k i) (Y k i)

theorem first (hk : 2 ≤ k) :
    segment k 0 0 (leftNode 0) ∧ segment k 1 0 (rightNode 0) := by
  have e : ¬ k ≤ 1 := by omega
  exact ⟨via hk (by simp [generator,e]),via hk (by simp [generator,e])⟩

theorem row (hk : 2 ≤ k) (hj : j+1 < k) :
    segment k (4*j+2) (leftNode j) (sinkNode j) ∧
    segment k (4*j+3) (leftNode j) (if j+2 < k then leftNode (j+1) else sinkNode (k-1)) ∧
    segment k (4*j+4) (rightNode j) (sinkNode j) ∧
    segment k (4*j+5) (rightNode j) (if j+2 < k then rightNode (j+1) else sinkNode (k-1)) := by
  have r (t : ℕ) (ht : t < 4) := rail_row hk hj ht
  refine ⟨via hk ?_,via hk ?_,via hk ?_,via hk ?_⟩
  · rw [show 4*j+2=2+4*j+0 by omega,r 0 (by decide)]; rfl
  · rw [show 4*j+3=2+4*j+1 by omega,r 1 (by decide)]; rfl
  · rw [show 4*j+4=2+4*j+2 by omega,r 2 (by decide)]; rfl
  · rw [show 4*j+5=2+4*j+3 by omega,r 3 (by decide)]; rfl

theorem last (hk : 2 ≤ k) :
    segment k (4*k-5) (leftNode (k-2)) (sinkNode (k-1)) ∧
    segment k (4*k-3) (rightNode (k-2)) (sinkNode (k-1)) := by
  obtain ⟨_,l,_,r⟩ := row hk (show k-2+1<k by omega)
  rw [show 4*k-5=4*(k-2)+3 by omega,show 4*k-3=4*(k-2)+5 by omega]
  simpa only [ite_eq_right (by omega : ¬ k-2+2 < k)] using And.intro l r

end Ladder

end AllLevelsAPX
