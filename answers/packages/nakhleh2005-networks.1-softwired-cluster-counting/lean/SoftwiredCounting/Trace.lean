module

public import SoftwiredCounting.Formula
public import SoftwiredCounting.TraceDefs

@[expose] public section

namespace SoftwiredCounting

theorem marker_row {n d m t q : ℕ} {V : Type} (G : Panel n d m)
    (A : Interior V n d m t q) (a : Fin n → Bool) (p : Taps m)
    (r : Lamps m t) (b : Bool) (z : Fin q → Bool) :
    sideTape b (panelRead G a p r) z ∈ traceFamily G A := by
  classical
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
  · intro h
    have := congrFun (congrArg (fun x : Tape d m t q => x.1.1) h) b
    simp [sideTape, monoTape, sideBit] at this
  · intro h
    have := congrFun (congrArg (fun x : Tape d m t q => x.1.1) h) (!b)
    simp [sideTape, monoTape, sideBit] at this
  · refine ⟨⟨a,p,r,fun i => if z i then b else !b⟩,.row b 0,Prod.ext rfl ?_⟩
    funext i
    change z i = decide ((0 : Fin (q + 1)).val ≤ i.val ∧ (if z i then b else !b) = b)
    cases z i <;> simp

theorem trace_routes {n d m t q : ℕ} {V : Type} (G : Panel n d m)
    (A : Interior V n d m t q) : Routed G t q (traceFamily G A) := by
  classical
  refine ⟨marker_row G A, ?_⟩
  intro w hw
  obtain ⟨s,u,rfl⟩ := (Finset.mem_filter.mp hw).2.2.2
  cases u with
  | row b j =>
    exact .inr ⟨s.source,s.arm,s.lamp,b,fun i => decide (j.val ≤ i.val ∧ s.marker i = b),rfl⟩
  | marker i => exact .inl (.inr ⟨i,rfl⟩)
  | interior v => exact .inl (.inl fun _ => rfl)

theorem trace_decoder {x d c t q : ℕ} {V : Type} (H : Formula x d c)
    (A : Interior V (x + x) d ((x + c) + (x + c)) t q) (ht : x + x < t)
    (hq : 2 + d + ((x + c) + (x + c)) * t ≤ q) :
    (traceFamily (doubledPanel H) A).card / (2 * 2 ^ q) /
        (2 ^ t) ^ ((x + c) + (x + c)) = (models H).card := by
  exact model_decoder H _ (trace_routes _ A) ht hq

end SoftwiredCounting
