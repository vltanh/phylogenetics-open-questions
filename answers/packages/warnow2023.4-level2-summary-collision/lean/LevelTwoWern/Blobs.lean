module
public import LevelTwoWern.Theta
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LevelTwoWern.Theta
open Finset Relation
open scoped Classical

private lemma step {N : Network} (h : Fixed N) {a b : ℕ} (t : List ℕ)
    (ok : 3 ≤ (a :: b :: t).length ∧ (a :: b :: t).Nodup ∧
      ((a :: b :: t) ++ [a]).IsChain (fun x y => x ∈ nodes ∧ y ∈ nodes ∧ y ∈ links x)) :
    InCycle N a b := by
  refine ⟨t,a,b :: t,rfl,ok.1,ok.2.1,?_⟩
  exact ok.2.2.imp fun {x y} k => (h.edge x k.1 y k.2.1).mpr k.2.2

private lemma reach {N : Network} (h : Fixed N) {a b : ℕ} (ha : a ∈ nodes) (hb : b ∈ nodes) :
    ReflTransGen (InCycle N) a b := by
  have path :
      ([7,9,8,12,11,10,7,13,14,15,8,9,7] : List ℕ).IsChain (InCycle N) := by
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨step h [8,12,11,10] (by decide), step h [12,11,10,7] (by decide),
      step h [11,10,7,9] (by decide), step h [10,7,9,8] (by decide),
      step h [7,9,8,12] (by decide), step h [9,8,12,11] (by decide),
      step h [14,15,8,9] (by decide), step h [15,8,9,7] (by decide),
      step h [8,9,7,13] (by decide), step h [9,7,13,14] (by decide),
      step h [7,13,14,15] (by decide), step h [13,14,15,8] (by decide)⟩
  have sub : ∀ x ∈ nodes, x ∈ ([9,8,12,11,10,7,13,14,15,8,9,7] : List ℕ) := by decide
  have left : ReflTransGen (InCycle N) a 7 :=
    path.backwards_cons_induction (fun x => ReflTransGen (InCycle N) x 7) _ (b := 7)
      rfl (fun _ _ e p => p.head e) .refl a (List.mem_cons_of_mem _ (sub a ha))
  have right : ReflTransGen (InCycle N) 7 b :=
    path.cons_induction (fun x => ReflTransGen (InCycle N) 7 x) _
      (fun _ _ e p => p.tail e) .refl b (sub b hb)
  exact left.trans right

private lemma bound {N : Network} (h : Fixed N) {a b : ℕ} (e : InCycle N a b) :
    a ∈ nodes ∧ b ∈ nodes := by
  obtain ⟨t,cycle⟩ := e
  have sub := h.core _ (thick_cycle cycle)
  exact ⟨sub (by simp),sub (by simp)⟩

private lemma blob_eq {N : Network} (h : Fixed N) {a : ℕ} (ha : a ∈ nodes) :
    Blob N a = nodes := by
  ext b
  rw [Blob,mem_filter]
  constructor
  · rintro ⟨_,p⟩
    rcases p with _|⟨_,step⟩
    · exact ha
    · exact (bound h step).2
  · intro hb
    exact ⟨h.live _ hb,reach h ha hb⟩

private lemma rank_core {N : Network} (h : Fixed N) {a : ℕ} (ha : a ∈ nodes) :
    Rank N a = 2 := by
  have eq : ((nodes ×ˢ nodes).filter fun e => e.1 < e.2 ∧ UAdj N e.1 e.2) =
      ((nodes ×ˢ nodes).filter fun e => e.1 < e.2 ∧ e.2 ∈ links e.1) := by
    apply filter_congr
    intro e mem
    obtain ⟨u,v⟩ := mem_product.mp mem
    rw [h.edge _ u _ v]
  unfold Rank
  dsimp only
  rw [blob_eq h ha,eq]
  decide +kernel

private lemma rank_other {N : Network} (h : Fixed N) {a : ℕ}
    (ha : a ∈ N.vertices.erase N.root) (off : a ∉ nodes) : Rank N a = 0 := by
  have eq : Blob N a = {a} := by
    ext b
    rw [Blob,mem_filter,mem_singleton]
    constructor
    · rintro ⟨_,p⟩
      rcases p.cases_head with e|⟨_,step,_⟩
      · exact e.symm
      · exact (off (bound h step).1).elim
    · rintro rfl
      exact ⟨ha,.refl⟩
  simp [Rank,eq]

lemma exact_two {N : Network} (h : Fixed N) : ExactLevelTwo N := by
  refine ⟨?_,7,h.live 7 (by decide),rank_core h (by decide)⟩
  intro a ha
  by_cases mem : a ∈ nodes
  · exact le_of_eq (rank_core h mem)
  · rw [rank_other h ha mem]
    decide

end LevelTwoWern.Theta
