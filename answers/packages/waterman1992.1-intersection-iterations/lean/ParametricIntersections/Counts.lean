module
public import ParametricIntersections.Newton
import Mathlib.Tactic
@[expose] public noncomputable section
namespace ParametricIntersections
open Finset
open scoped Classical

lemma path_size {α : Type*} {a b : List α} {c : Counts} (h : TraceCounts a b c) :
    2*c.«matches» + 2*c.mismatches + c.indels = a.length + b.length := by
  induction h <;> simp only [List.length_nil,List.length_cons] <;> omega

theorem local_size {α : Type*} {a b : List α} {f : Counts} (h : f ∈ localCounts a b) :
    sizeBound (1+a.length+b.length) f := by
  obtain ⟨ap,am,at',bp,bm,bt,rfl,rfl,t⟩ := h
  have he := path_size t
  simp only [sizeBound,List.length_append]
  omega

lemma local_finite {α : Type*} (a b : List α) : (localCounts a b).Finite := by
  let l := Set.finite_Iic (1+a.length+b.length)
  apply ((l.prod (l.prod l)).image (fun q => Counts.mk q.1 q.2.1 q.2.2)).subset
  intro c hc
  exact ⟨(c.«matches»,c.mismatches,c.indels),local_size hc,rfl⟩

lemma grad {f r : Counts} {d : Direction} {N D : ℕ}
    (hf : sizeBound N f) (hr : sizeBound N r) (hd : d.bounded D) :
    (f.gradientDiff r d).natAbs ≤ 2*N*D := by
  unfold Counts.gradientDiff
  have h1 : ((r.mismatches : ℤ) - (f.mismatches : ℤ)).natAbs ≤ N := by
    unfold sizeBound at *
    omega
  have h2 : ((r.indels : ℤ) - (f.indels : ℤ)).natAbs ≤ N := by
    unfold sizeBound at *
    omega
  apply (Int.natAbs_add_le _ _).trans
  rw [Int.natAbs_mul,Int.natAbs_mul]
  exact (Nat.add_le_add (Nat.mul_le_mul h1 hd.1) (Nat.mul_le_mul h2 hd.2)).trans (by ring_nf; omega)

lemma spun {d w : Direction} {N : ℕ} (h : signedRightAngle d w) (hd : d.bounded N) :
    w.bounded N := by
  unfold signedRightAngle at h
  unfold Direction.bounded at *
  omega

end ParametricIntersections
