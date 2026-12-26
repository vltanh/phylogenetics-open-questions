module
public import LocalAlignmentRegions.Diagram
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LocalAlignmentRegions
open Finset
open scoped Classical

variable {V E : Type} {src dst : E → V} {w : E → ℝ} {active : E → Prop}

theorem concat {a b c : V} {p q : List E}
    (x : Walk src dst a b p) (y : Walk src dst b c q) :
    Walk src dst a c (p ++ q) := by
  induction x with
  | nil => exact y
  | cons e _ ih => exact Walk.cons _ (ih y)

theorem before {a b : V} {p : List E} (walk : Walk src dst a b p)
    (e : E) (mem : e ∈ p) :
    src e = a ∨ ∃ f ∈ p, dst f = src e := by
  induction walk with
  | nil => simp at mem
  | @cons f v es _ ih =>
    rcases List.mem_cons.mp mem with rfl | m
    · exact Or.inl rfl
    rcases ih m with eq | ⟨g,inG,eq⟩
    · exact Or.inr ⟨_,List.mem_cons_self,eq.symm⟩
    · exact Or.inr ⟨_,List.mem_cons_of_mem _ inG,eq⟩

theorem firstEdge {a b : V} {p : List E} (walk : Walk src dst a b p) :
    a = b ∨ ∃ f ∈ p, src f = a := by
  cases walk with
  | nil => exact Or.inl rfl
  | cons f _ => exact Or.inr ⟨f,by simp,rfl⟩

theorem afterEdge {a b : V} {p : List E} (walk : Walk src dst a b p)
    (e : E) (mem : e ∈ p) :
    dst e = b ∨ ∃ f ∈ p, src f = dst e := by
  induction walk with
  | nil => simp at mem
  | @cons f v es tail ih =>
    rcases List.mem_cons.mp mem with rfl | m
    · exact (firstEdge tail).imp_right fun ⟨g,m,eq⟩ => ⟨g,List.mem_cons_of_mem _ m,eq⟩
    rcases ih m with eq | ⟨g,inG,eq⟩
    · exact Or.inl eq
    · exact Or.inr ⟨_,List.mem_cons_of_mem _ inG,eq⟩

theorem prior (a : V) (rank : V → ℕ)
    (inc : ∀ e, rank (src e) < rank (dst e))
    (pred : ∀ e, active e → src e = a ∨ ∃ f, active f ∧ dst f = src e)
    (e : E) (he : active e) :
    ∃ p, Walk src dst a (src e) p ∧ Uses active p := by
  rcases pred e he with eq | ⟨f,hf,eq⟩
  · rw [eq]
    exact ⟨[], Walk.nil _, by simp [Uses]⟩
  obtain ⟨p,hp,h⟩ := prior a rank inc pred f hf
  have edge : Walk src dst (src f) (dst f) [f] := Walk.cons _ (Walk.nil _)
  rw [← eq]
  refine ⟨_,concat hp edge,?_⟩
  intro g m
  rcases List.mem_append.mp m with z | z
  · exact h _ z
  · exact (List.mem_singleton.mp z).symm ▸ hf
termination_by rank (src e)
decreasing_by rw [← eq]; exact inc f

theorem onward (b : V) (rank : V → ℕ)
    (dec : ∀ e, rank (dst e) < rank (src e))
    (succ : ∀ e, active e → dst e = b ∨ ∃ f, active f ∧ src f = dst e)
    (e : E) (he : active e) :
    ∃ p, Walk src dst (dst e) b p ∧ Uses active p := by
  rcases succ e he with eq | ⟨f,hf,eq⟩
  · rw [eq]
    exact ⟨[], Walk.nil _, by simp [Uses]⟩
  obtain ⟨p,hp,h⟩ := onward b rank dec succ f hf
  rw [← eq]
  refine ⟨_, Walk.cons f hp, ?_⟩
  exact List.forall_mem_cons.mpr ⟨hf,h⟩
termination_by rank (dst e)
decreasing_by rw [← eq]; exact dec f

theorem trimEdges (a b : V) (paths : Finset (List E))
    (all : ∀ p, p ∈ paths ↔ Walk src dst a b p)
    (rank rev : V → ℕ) (inc : ∀ e, rank (src e) < rank (dst e))
    (dec : ∀ e, rev (dst e) < rev (src e)) (active : E → Prop) :
    (∀ e, active e → ∃ p ∈ paths, e ∈ p ∧ Uses active p) ↔
    (∀ e, active e → src e = a ∨ ∃ f, active f ∧ dst f = src e) ∧
    (∀ e, active e → dst e = b ∨ ∃ f, active f ∧ src f = dst e) := by
  constructor
  · intro h
    constructor <;> intro e he <;> obtain ⟨p,hp,m,u⟩ := h e he
    · exact (before ((all p).mp hp) e m).imp_right
        fun ⟨f,hf,eq⟩ => ⟨f,u f hf,eq⟩
    · exact (afterEdge ((all p).mp hp) e m).imp_right
        fun ⟨f,hf,eq⟩ => ⟨f,u f hf,eq⟩
  · rintro ⟨pred,succ⟩ e he
    obtain ⟨p,hp,u⟩ := prior a rank inc pred e he
    obtain ⟨q,hq,v⟩ := onward b rev dec succ e he
    refine ⟨_, (all _).mpr (concat hp (Walk.cons e hq)), by simp, ?_⟩
    intro f hf
    simp at hf
    rcases hf with m | rfl | m
    · exact u _ m
    · exact he
    · exact v _ m

end LocalAlignmentRegions
