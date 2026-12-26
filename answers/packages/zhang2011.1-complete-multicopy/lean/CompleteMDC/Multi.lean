module
public import CompleteMDC.Attach
@[expose] public noncomputable section
namespace CompleteMDC
open Finset Real Filter Topology
open scoped Classical

variable {A : Type} [DecidableEq A]

theorem balance (C : Finset A) (xs : List A) (es : List (A × A)) :
    load (bouquet es ++ singles xs) C +
        (es.map fun e => contains {e.1,e.2} C).sum =
      ((bouquet es ++ singles xs).map (copies C)).sum := by
  induction es with
  | nil =>
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [load,bouquet,singles,List.map_nil,List.nil_append,List.map_cons,List.sum_cons,
        List.sum_nil,add_zero,copies,lineages] at *
      rw [ih]
  | cons e es ih =>
    have h : lineages C (.fork (.leaf e.1) (.leaf e.2)) + contains {e.1,e.2} C =
        copies C (.fork (.leaf e.1) (.leaf e.2)) := by
      rw [count]
      simp [joins,support,contains]
      split <;> simp_all only [ite_true,ite_false]
    simp only [load,bouquet,List.map_cons,List.cons_append,List.sum_cons] at ih ⊢
    omega

theorem sumDepth (s : Tree A) (es : List (A × A)) :
    edgeSum (fun C => (es.map fun e => contains {e.1,e.2} C).sum) s =
      (es.map fun e => depth s {e.1,e.2}).sum := by
  induction s with
  | leaf => simp [edgeSum,depth]
  | fork l r il ir =>
    rw [edgeSum,il,ir]
    clear il ir
    induction es with
    | nil => simp
    | cons e es ih =>
      simp only [List.map_cons,List.sum_cons,depth,edgeSum] at ih ⊢
      omega

theorem combine (s g : Tree A) (f e : Finset A → ℕ) (M : ℕ)
    (h : complete g s) (full : ∀ C ∈ allEdges s, f C + e C = M*copies C g) :
    edgeSum f s + edgeSum e s = M * levels s := by
  induction s with
  | leaf => simp [edgeSum,levels]
  | fork l r il ir =>
    obtain ⟨x,y,a,b⟩ := h
    have t := il a (fun C h => full C (by simp [allEdges,h]))
    have u := ir b (fun C h => full C (by simp [allEdges,h]))
    have w := full (support l) (by simp [allEdges])
    have z := full (support r) (by simp [allEdges])
    rw [x] at w
    rw [y] at z
    simp only [edgeSum,levels,mul_add]
    omega

theorem multiCopy (s g : Tree A) (xs : List A) (es : List (A × A)) (M : ℕ)
    (hit : covers g s) (miss : ∀ C ∈ allEdges s, ¬support g ⊆ C)
    (h : complete g s)
    (full : ∀ C ∈ allEdges s, ((bouquet es ++ singles xs).map (copies C)).sum = M*copies C g) :
    score (graft g (bouquet es ++ singles xs)) s + (es.map fun e => depth s {e.1,e.2}).sum =
      score g s + M*levels s := by
  rw [graftScore _ _ _ hit miss,← sumDepth,add_assoc]
  congr 1
  exact combine s g _ _ M h fun C u => (balance C xs es).trans (full C u)

end CompleteMDC
