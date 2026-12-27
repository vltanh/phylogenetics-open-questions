module
public import ParametricIntersections.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace ParametricIntersections
open Finset
open scoped Classical

open Symbol

lemma equalTrace (W : Word) : TraceCounts W W ⟨W.length,0,0⟩ := by
  induction W with
  | nil => exact .empty
  | cons a W ih => exact .matchStep a ih

lemma pad (a b : Word) (c : Counts) (h : TraceCounts a b c) (L : ℕ) :
    TraceCounts (List.replicate L A ++ a) (List.replicate L A ++ b)
      ⟨c.«matches»+L,c.mismatches,c.indels⟩ := by
  induction L with
  | zero => cases c; exact h
  | succ j ih =>
    rw [List.replicate_succ,List.cons_append,List.cons_append]
    exact .matchStep A ih

lemma skipX {a b : Word} {c : Counts} (h : TraceCounts a b c) (t : ℕ) :
    TraceCounts (List.replicate t X ++ a) b ⟨c.«matches»,c.mismatches,c.indels+t⟩ := by
  induction t with
  | zero => cases c; exact h
  | succ j ih =>
    rw [List.replicate_succ,List.cons_append]
    exact .deleteStep X ih

lemma skipY {a b : Word} {c : Counts} (h : TraceCounts a b c) (t : ℕ) :
    TraceCounts a (List.replicate t Y ++ b) ⟨c.«matches»,c.mismatches,c.indels+t⟩ := by
  induction t with
  | zero => cases c; exact h
  | succ j ih =>
    rw [List.replicate_succ,List.cons_append]
    exact .insertStep Y ih

lemma clash (W : Word) (s t : ℕ) :
    TraceCounts (List.replicate (s+t) X ++ W) (List.replicate s Y ++ W)
      ⟨W.length,s,t⟩ := by
  induction s with
  | zero => simpa using skipX (equalTrace W) t
  | succ j ih =>
    rw [Nat.succ_add,List.replicate_succ,List.replicate_succ,List.cons_append,List.cons_append]
    exact .mismatchStep (by decide) ih

lemma liftLocal (a b x y : Word) {u v : Word} {c : Counts} (h : TraceCounts u v c) :
    c ∈ localCounts (a ++ u ++ b) (x ++ v ++ y) :=
  ⟨a,u,b,x,v,y,rfl,rfl,h⟩

lemma fullBlock (L s t : ℕ) (W : Word) (p : Point) :
    ∃ c, TraceCounts (blockX L s t W) (blockY L s W) c ∧
      c.score p = (L:ℚ) + W.length - s*price p - t*p.y := by
  unfold blockX blockY
  rw [List.append_assoc,List.append_assoc]
  rcases le_total p.x (2*p.y) with h|h
  · refine ⟨_,pad _ _ _ (clash W s t) L,?_⟩
    simp [Counts.score,price,min_eq_left h]
    ring
  · refine ⟨_,pad _ _ _ (skipX (skipY (equalTrace W) s) (s+t)) L,?_⟩
    simp [Counts.score,price,min_eq_right h]
    ring

lemma padClash {a b : Word} {c : Counts} (h : TraceCounts a b c) (t : ℕ) :
    TraceCounts (List.replicate t X ++ a) (List.replicate t A ++ b)
      ⟨c.«matches»,c.mismatches+t,c.indels⟩ := by
  induction t with
  | zero => cases c; exact h
  | succ j ih =>
    rw [List.replicate_succ,List.replicate_succ,List.cons_append,List.cons_append]
    exact .mismatchStep (by decide) ih

theorem attained (a b x y : Word) (L s t : ℕ) (W : Word) (p : Point) (ht : t ≤ L) (hy : 0 ≤ p.y) :
    ∃ c ∈ localCounts (a ++ blockX L s t W ++ b) (x ++ blockY L s W ++ y),
      c.score p = blockValue p (L+W.length) s t := by
  rcases le_total p.y (1+price p) with h|h
  · obtain ⟨c,hc,he⟩ := fullBlock L s t W p
    exact ⟨c,liftLocal a b x y hc,by simp [blockValue,he,min_eq_left h]⟩
  · have px : price p = p.x := min_eq_left (by
      have e : 1+min p.x (2*p.y) ≤ p.y := h
      rcases le_total p.x (2*p.y) with l|l
      · exact l
      rw [min_eq_right l] at e
      linarith)
    have hshift := pad _ _ _ (padClash (clash W s 0) t) (L-t)
    let f : Counts := ⟨W.length+(L-t),s+t,0⟩
    have hc : f ∈ localCounts (a ++ blockX L s t W ++ b) (x ++ blockY L s W ++ y) := by
      have eq : List.replicate L A =
          List.replicate t A ++ List.replicate (L-t) A := by
        rw [← List.replicate_add,Nat.add_sub_of_le ht]
      have eq' : List.replicate L A =
          List.replicate (L-t) A ++ List.replicate t A := by
        rw [← List.replicate_add,Nat.sub_add_cancel ht]
      unfold blockX blockY
      rw [show a ++ (List.replicate L A ++ List.replicate (s+t) X ++ W) ++ b =
            (a ++ List.replicate t A) ++ (List.replicate (L-t) A ++
              (List.replicate t X ++ (List.replicate (s+0) X ++ W))) ++ b by
            rw [eq,Nat.add_comm s t,List.replicate_add]
            simp only [List.append_assoc,Nat.add_zero]]
      rw [eq']
      simp only [List.append_assoc]
      exact ⟨a ++ List.replicate t A,_,b,x,_,y,by simp [List.append_assoc],
        by simp [List.append_assoc],hshift⟩
    refine ⟨f,hc,?_⟩
    rw [px] at h
    simp only [Counts.score,f,blockValue,min_eq_right h,px,Nat.cast_add,Nat.cast_sub ht]
    ring

end ParametricIntersections
