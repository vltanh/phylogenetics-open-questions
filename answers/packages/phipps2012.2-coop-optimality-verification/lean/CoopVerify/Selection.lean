module

public import CoopVerify.Witness

set_option autoImplicit false

@[expose] public section

namespace CoopVerify

open Finset
open scoped NNReal BigOperators

noncomputable section

open scoped Classical

lemma gap.repels {s t u v : Fin 9} (h : gap s t u v) : Repels metric s t u v := by
  unfold Repels metric
  unfold gap at h
  exact_mod_cast h

lemma connectorPairs (i j : Fin 4) (ne : i ≠ j) :
    Repels metric (sources i) (sinks i) (sources j) (sinks j) := by
  apply gap.repels
  exact (by decide +kernel :
    ∀ a b, a ≠ b → gap (sources a) (sinks a) (sources b) (sinks b)) i j ne

lemma spokePairs (i j : Fin 4) :
    Repels metric 0 (sources i) 6 (sinks j) := by
  apply gap.repels
  exact (by decide +kernel : ∀ a b, gap 0 (sources a) 6 (sinks b)) i j

def color (i j v : Vertex) : Bool :=
  decide (v ≤ 3 ∨ v = 9 ∧ i ≤ 5 ∨ v = 10 ∧ j ≤ 5)

def marked (c v : Vertex) : Bool := decide (v = 0 ∨ v = 3 ∨ v = c)

def separates (E : Unweighted) (i j c : Vertex) : Bool :=
  E.all fun (x,y) => marked c x || marked c y || color i j x == color i j y

lemma hit {E : Unweighted} {i j c s t : Vertex} {path : List Vertex}
    (b : separates E i j c) (p : ValidPath E path s t)
    (h : color i j s) (k : color i j t = false) :
    ∃ x ∈ path, marked c x := by
  induction path generalizing s with
  | nil => simp [ValidPath] at p
  | cons x xs ih =>
    obtain ⟨nd,head,last,onE⟩ := p
    simp only [List.head?_cons,Option.some.injEq] at head
    subst s
    cases xs with
    | nil =>
      simp only [List.getLast?_singleton,Option.some.injEq] at last
      subst t
      simp [h] at k
    | cons y ys =>
      have adj : (x,y) ∈ E ∨ (y,x) ∈ E := onE _ (by simp)
      by_cases a : marked c x
      · exact ⟨_,by simp,a⟩
      by_cases d : marked c y
      · exact ⟨_,by simp,d⟩
      have z : color i j y := by
        unfold separates at b
        rw [List.all_eq_true] at b
        rcases adj with m|m
        · simpa [a,d,h] using b _ m
        simpa [a,d,h] using b _ m
      have p : ValidPath E (y :: ys) y t := by
        refine ⟨(List.nodup_cons.mp nd).2,rfl,last,?_⟩
        exact fun e l => onE e (List.mem_cons_of_mem _ l)
      obtain ⟨w,g,u⟩ := ih p z
      exact ⟨_,List.mem_cons_of_mem _ g,u⟩

lemma obstruction {E : Unweighted} {i j c : Vertex}
    (b : separates E i j c) : ¬ HasRepellingSelection E := by
  rintro ⟨p,h,k⟩
  have sel (a : Fin 4) : ∃ t : Fin 3, (![0,3,c] t) ∈ p (sources a) (sinks a) := by
    obtain ⟨x,g,w⟩ := hit b (h (sources a) (sinks a))
      (by fin_cases a <;> simp [sources,color])
      (by fin_cases a <;> simp [sinks,color])
    simp only [marked,decide_eq_true_eq] at w
    rcases w with rfl|rfl|rfl
    · exact ⟨0,g⟩
    · exact ⟨1,g⟩
    exact ⟨2,g⟩
  choose t v using sel
  have inj : Function.Injective t := by
    intro a d eq
    by_contra ne
    have z := v a
    rw [eq] at z
    exact disjoint_left.mp (k _ _ _ _ (connectorPairs _ _ ne)) (List.mem_toFinset.mpr z)
      (List.mem_toFinset.mpr (v d))
  simpa using Fintype.card_le_of_injective t inj

set_option maxHeartbeats 4000000 in
lemma checkTheta : ∀ i j : Fin 18, separates (thetaCore i j) i j (endpoint i 9) := by
  decide +kernel

set_option maxHeartbeats 4000000 in
lemma checkEight : ∀ r k : Fin 9,
    separates (figureEight r k false) 9 9 9 ∧
    separates (figureEight r k true) 9 9 r := by
  decide +kernel

lemma cycleCut : separates (cyclePairs (List.range 9)) 9 9 9 := by decide +kernel

end
end CoopVerify
