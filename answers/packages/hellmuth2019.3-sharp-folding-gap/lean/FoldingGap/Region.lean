module

public import FoldingGap.RegionDefs
public import FoldingGap.Switching

@[expose] public section

noncomputable section
namespace FoldingGap
open Finset
open scoped Classical BigOperators

namespace Region

variable {V S : Type} {N : Graph V S} {r u v z : V} {U F : V → Prop}

theorem below (h : Region N r U) (ok : Multi N) (m : U v) : N.rank r < N.rank v := by
  have path := ok.from_root v
  induction path with
  | refl => exact (h.root m).elim
  | @tail p q _ e ih =>
    by_cases eq : p = r
    · exact eq ▸ ok.increases p q e
    · have ne : q ≠ r := fun eq => h.omitPoint (eq ▸ m)
      exact (ih ((h.closed p q e eq ne).mpr m)).trans (ok.increases p q e)

theorem descends (h : Region N r U) (ok : Multi N) (m : U u) (p : Reach N u v) : U v := by
  induction p with
  | refl => exact m
  | @tail x y _ e ih =>
    have q := h.below ok ih
    exact (h.closed x y e (fun a => q.ne' (congrArg _ a))
      (fun b => (q.trans (ok.increases _ _ e)).ne' (congrArg _ b))).mp ih

theorem constant {v : V} (h : Region N r U) (ok : Multi N)
    (s : Side N z F) (out : ¬U z) (m : U v) : F v ↔ F r := by
  have ne : v ≠ r := fun e => h.omitPoint (e ▸ m)
  have nz : v ≠ z := fun e => out (e ▸ m)
  obtain ⟨p,e,f⟩ := s.select v (fun g => h.root (g ▸ m)) nz
  by_cases eq : p = r
  · exact eq ▸ f.symm
  have hp := (h.closed _ _ e eq ne).mpr m
  exact f.symm.trans (h.constant ok s out hp)
termination_by N.rank v
decreasing_by exact ok.increases _ _ e

theorem split (h : Region N r U) (ok : Multi N) (s : Side N z F)
    (a : U u) (b : U v) (x : F u) (y : ¬F v) : U z := by
  by_contra out
  exact y ((h.constant ok s out b).mpr ((h.constant ok s out a).mp x))

theorem boundary (h : Region N r U) (ok : Multi N) (p : Boundary N v) :
    U v ↔ ∀ a, U (N.leaf a) := by
  obtain ⟨a,b,c,locked,z,F,s,x,y,t,_,u,e,d⟩ := p
  have q : Reach N z v := by
    by_cases m : F v
    · exact s.selected ok m
    · exact (s.selected ok (show F u by tauto)).tail e
  constructor
  · intro m
    have nz : U z := by
      by_contra out
      have f := h.constant ok s out m
      by_cases eq : u = r
      · exact d (by rw [eq,f])
      have n := (h.closed _ _ e eq (fun e => h.omitPoint (e ▸ m))).mpr m
      exact d ((h.constant ok s out n).trans f.symm)
    exact locked r U h (h.descends ok nz (s.selected ok x))
      (h.descends ok nz (s.selected ok y))
  · intro all
    exact h.descends ok (h.split ok s (all a) (all c) x t) q

theorem implications (h : Region N r U) (ok : Multi N)
    {a b c : S} (ab : Shows N a b c) (bc : Shows N b c a) :
    (U (N.leaf a) ∧ U (N.leaf b) → U (N.leaf c)) ∧
    (U (N.leaf b) ∧ U (N.leaf c) → U (N.leaf a)) ∧
    (U (N.leaf a) ∧ U (N.leaf c) → U (N.leaf b)) := by
  obtain ⟨_,z,F,s,x,y,n⟩ := ab
  obtain ⟨_,w,G,t,p,q,m⟩ := bc
  exact ⟨fun h' => h.descends ok (h.split ok t h'.2 h'.1 p m) (t.selected ok q),
    fun h' => h.descends ok (h.split ok s h'.1 h'.2 y n) (s.selected ok x),
    fun h' => h.descends ok (h.split ok s h'.1 h'.2 x n) (s.selected ok y)⟩

end Region

end FoldingGap
