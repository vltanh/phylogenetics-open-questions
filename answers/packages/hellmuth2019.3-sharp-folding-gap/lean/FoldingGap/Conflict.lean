module

public import FoldingGap.Boundary

@[expose] public section

noncomputable section
namespace FoldingGap
open Finset
open scoped Classical BigOperators

namespace Multi

variable {V S : Type} {N : Graph V S} {u v w x y z j : V}

variable (ok : Multi N)
include ok

theorem comparable {F : V → Prop} (s : Anchored N j z F)
    (p : F u) (q : Reach N y u)
    (safe : ¬Reach N z j ∨ ¬Reach N j u) : Reach N z y ∨ Reach N y z := by
  induction q with
  | refl => exact .inl (s.selected ok p)
  | @tail r t path e ih =>
    by_cases ne : t = z
    · exact .inr (ne ▸ path.tail e)
    have h : t ≠ j := fun m => safe.elim
      (fun d => d (m ▸ s.selected ok p)) (fun d => d (by rw [m]))
    exact ih ((s.fixed _ _ e ne h).mpr p)
      (safe.imp_right (fun d q => d (q.tail e)))

omit ok in
theorem lost {F : V → Prop} (s : Anchored N j z F) (p : Reach N z u) (miss : ¬F u) :
    Reach N z j ∧ Reach N j u := by
  induction p with
  | refl => exact (miss s.start).elim
  | @tail r t q e ih =>
    by_cases h : t = j
    · exact ⟨h ▸ q.tail e,by rw [h]⟩
    have ne : t ≠ z := fun d => miss (d.symm ▸ s.start)
    have m := ih (fun a => miss ((s.fixed _ _ e ne h).mp a))
    exact ⟨m.1,m.2.tail e⟩

theorem below_pole {F : V → Prop} (s : Anchored N j z F) (p : Reach N z j) (q : Reach N j u) :
    F j ↔ F u := by
  induction q with
  | refl => exact Iff.rfl
  | @tail x y r e ih =>
    have h := (ok.ordered r).trans_lt (ok.increases _ _ e)
    have no : y ≠ j := fun t => h.ne' (congrArg _ t)
    have ne : y ≠ z := fun eq => ((ok.ordered p).trans_lt h).ne' (congrArg _ eq)
    exact ih.trans (s.fixed _ _ e ne no)

theorem crosses {F : V → Prop} (s : Anchored N j z F) (pos : F x) (neg : ¬F y)
    (p : Reach N j x) (q : Reach N j y) : ¬ Reach N z j := by
  intro h
  exact neg ((ok.below_pole s h q).mp ((ok.below_pole s h p).mpr pos))

theorem on_chain {F G : V → Prop} (s : Anchored N j z F) (t : Anchored N j w G)
    (fx : F x) (fy : ¬F y) (gy : G y) (p : Reach N z w) :
    ¬ Reach N j x ∧ Reach N j y := by
  have h := lost s (p.trans (t.selected ok gy)) fy
  exact ⟨fun q => ok.crosses s fx fy q h.2 h.1,h.2⟩

theorem middle {F G : V → Prop} (s : Anchored N j z F) (t : Anchored N j w G)
    (fx : F x) (fu : F u) (fy : ¬F y) (gx : ¬G x) (gu : G u) (gy : G y)
    (pu : Reach N j u) : ¬ Reach N j x := by
  intro px
  have q := ok.crosses t gu gx pu px
  have pw := (ok.comparable t gu pu (.inl q)).resolve_left q
  have py := pw.trans (t.selected ok gy)
  rcases ok.comparable t gu (s.selected ok fu) (.inl q) with h|h
  · exact (ok.on_chain t s gy gx fx h).1 py
  · exact (ok.on_chain s t fx fy gy h).1 px

theorem conflict (only : ∀ v, Boundary N v → v = j) {a b c : S}
    (lock : Locked N a b) (more : Locked N b c) (ab : Shows N a b c) (bc : Shows N b c a) :
    (Reach N j (N.leaf a) ∧ ¬Reach N j (N.leaf b) ∧ ¬Reach N j (N.leaf c)) ∨
    (¬Reach N j (N.leaf a) ∧ Reach N j (N.leaf b) ∧ ¬Reach N j (N.leaf c)) ∨
    (¬Reach N j (N.leaf a) ∧ ¬Reach N j (N.leaf b) ∧ Reach N j (N.leaf c)) := by
  obtain ⟨_,z,F,s₀,x,u,y⟩ := ab
  have s : Anchored N j z F := ⟨s₀,fun p v e ne h => by
    by_contra d
    exact h (only v ⟨a,b,c,lock,z,F,s₀,x,u,y,ne,p,e,d⟩)⟩
  obtain ⟨_,w,G,t₀,r,v,q⟩ := bc
  have t : Anchored N j w G := ⟨t₀,fun p u e ne h => by
    by_contra d
    exact h (only u ⟨b,c,a,more,w,G,t₀,r,v,q,ne,p,e,d⟩)⟩
  by_cases h : Reach N j (N.leaf b)
  · exact .inr (.inl ⟨ok.middle s t x u y q r v h,h,ok.middle t s v r q y u x h⟩)
  rcases ok.comparable s u (t.selected ok r) (.inr h) with g|g
  · have split := ok.on_chain s t x y v g
    exact .inr (.inr ⟨split.1,h,split.2⟩)
  · have split := ok.on_chain t s v q x g
    exact .inl ⟨split.2,h,split.1⟩

end Multi

end FoldingGap
