module
public import LocalAlignmentRegions.Live
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LocalAlignmentRegions
open Finset
open scoped Classical

variable {V E : Type} {src dst : E → V} {w : E → ℝ} {active : E → Prop}

theorem diagram (a b : V) (ab : a ≠ b) (tails : V → Finset (List E))
    (nonempty : ∀ v, (tails v).Nonempty) (base : tails b = {[]})
    (extend : ∀ e p, p ∈ tails (dst e) → e :: p ∈ tails (src e))
    (all : ∀ p, p ∈ tails a ↔ Walk src dst a b p)
    (rank rev : V → ℕ) (inc : ∀ e, rank (src e) < rank (dst e))
    (dec : ∀ e, rev (dst e) < rev (src e))
    (w : E → ℝ) (active : E → Prop) :
    (∀ e, active e ↔ ∃ p ∈ tails a, e ∈ p ∧ ∀ q ∈ tails a, weight w q ≤ weight w p) ↔
    (∃ e, active e) ∧
    (∀ e, active e → src e = a ∨ ∃ f, active f ∧ dst f = src e) ∧
    (∀ e, active e → dst e = b ∨ ∃ f, active f ∧ src f = dst e) ∧
    ∃ h, Certificate src dst w active h := by
  have walk : ∀ p ∈ tails a, Walk src dst a b p := fun p => (all p).mp
  have tr := trimEdges a b (tails a) all rank rev inc dec active
  constructor
  · intro labels
    have ex := recover a b tails nonempty base extend walk w active labels
    obtain ⟨p,hp,best⟩ := exists_max_image (tails a) (weight w) (nonempty a)
    obtain ⟨e,mem,_⟩ := (firstEdge (walk p hp)).resolve_left ab
    have trim : ∀ f, active f → ∃ q ∈ tails a, f ∈ q ∧ Uses active q := by
      intro f on
      obtain ⟨q,hq,m,g⟩ := (labels f).mp on
      exact ⟨q,hq,m,(ex _ hq).mp g⟩
    have live : ∃ q ∈ tails a, Uses active q := ⟨p,hp,(ex _ hp).mp best⟩
    exact ⟨⟨e,(ex _ hp).mp best _ mem⟩,(tr.mp trim).1,(tr.mp trim).2,
      (exactCell a b tails nonempty base extend walk w active live trim).mp ex⟩
  · rintro ⟨⟨e,on⟩,pred,succ,h,cert⟩
    have trim := tr.mpr ⟨pred,succ⟩
    obtain ⟨p,hp,_,good⟩ := trim e on
    have ex := certified walk ⟨p,hp,good⟩ h cert
    intro f
    constructor
    · intro hf
      obtain ⟨q,hq,m,u⟩ := trim f hf
      exact ⟨q,hq,m,(ex _ hq).mpr u⟩
    · rintro ⟨q,hq,m,g⟩
      exact (ex _ hq).mp g _ m

end LocalAlignmentRegions
