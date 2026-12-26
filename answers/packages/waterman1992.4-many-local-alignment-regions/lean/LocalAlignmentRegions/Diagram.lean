module
public import LocalAlignmentRegions.Tight
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LocalAlignmentRegions
open Finset
open scoped Classical

variable {V E : Type} {src dst : E → V} {w : E → ℝ} {active : E → Prop}

theorem recover (a b : V) (tails : V → Finset (List E))
    (nonempty : ∀ v, (tails v).Nonempty) (base : tails b = {[]})
    (extend : ∀ e p, p ∈ tails (dst e) → e :: p ∈ tails (src e))
    (walk : ∀ p ∈ tails a, Walk src dst a b p)
    (w : E → ℝ) (active : E → Prop)
    (support : ∀ e, active e ↔ ∃ p ∈ tails a, e ∈ p ∧ ∀ q ∈ tails a, weight w q ≤ weight w p) :
    Exact (tails a) w active := by
  obtain ⟨r,hr,win⟩ := exists_max_image (tails a) (weight w) (nonempty a)
  obtain ⟨h,ub,le⟩ := potentials src dst a b tails nonempty base extend w _ win
  have tight (e : E) (he : active e) : h (src e) + w e = h (dst e) := by
    obtain ⟨p,hp,mem,opt⟩ := (support e).mp he
    have t := telescope (walk _ hp) h le
    exact (t.2.mp (by linarith [t.1,opt _ hr])) e mem
  intro p hp
  constructor
  · intro best e he
    exact (support e).mpr ⟨p,hp,he,best⟩
  · intro uses q hq
    have eq := (telescope (walk _ hp) h le).2.mpr fun e he => tight e (uses e he)
    linarith [(telescope (walk _ hq) h le).1]

theorem exactCell (a b : V) (tails : V → Finset (List E))
    (nonempty : ∀ v, (tails v).Nonempty) (base : tails b = {[]})
    (extend : ∀ e p, p ∈ tails (dst e) → e :: p ∈ tails (src e))
    (walk : ∀ p ∈ tails a, Walk src dst a b p)
    (w : E → ℝ) (active : E → Prop)
    (live : ∃ p ∈ tails a, Uses active p)
    (trim : ∀ e, active e → ∃ p ∈ tails a, e ∈ p ∧ Uses active p) :
    Exact (tails a) w active ↔ ∃ h, Certificate src dst w active h := by
  constructor
  · intro ex
    obtain ⟨r,hr,use⟩ := live
    obtain ⟨δ,pos,upper⟩ := penalize hr use ex
    let bwt (e : E) := if active e then w e else w e + δ
    obtain ⟨h,ub,step⟩ := potentials src dst a b tails nonempty base extend bwt _ upper
    have le (e) : h (src e) + w e ≤ h (dst e) := by
      specialize step e
      unfold bwt at step
      split at step <;> linarith
    refine ⟨h,fun e => ?_⟩
    split
    next yes =>
      obtain ⟨p,hp,mem,good⟩ := trim e yes
      have hi := (ex p hp).mpr good r hr
      have t := telescope (walk _ hp) h le
      exact ((t.2.mp (by linarith [t.1])) e mem).symm
    next no =>
      specialize step e
      simp only [bwt,ite_eq_right no] at step
      linarith
  · rintro ⟨h,cert⟩
    exact certified walk live h cert

theorem closedCell (a b : V) (tails : V → Finset (List E))
    (nonempty : ∀ v, (tails v).Nonempty) (base : tails b = {[]})
    (extend : ∀ e p, p ∈ tails (dst e) → e :: p ∈ tails (src e))
    (walk : ∀ p ∈ tails a, Walk src dst a b p)
    (w : E → ℝ) (active : E → Prop)
    (trim : ∀ e, active e → ∃ p ∈ tails a, e ∈ p ∧ Uses active p) :
    (∀ p ∈ tails a, Uses active p → ∀ q ∈ tails a, weight w q ≤ weight w p) ↔
    ∃ h : V → ℝ, (∀ e, h (src e) + w e ≤ h (dst e)) ∧
      ∀ e, active e → h (src e) + w e = h (dst e) := by
  constructor
  · intro ex
    obtain ⟨r,hr,win⟩ := exists_max_image (tails a) (weight w) (nonempty a)
    obtain ⟨h,ub,le⟩ := potentials src dst a b tails nonempty base extend w _ win
    refine ⟨h,le,fun e he => ?_⟩
    obtain ⟨p,hp,mem,good⟩ := trim e he
    have t := telescope (walk _ hp) h le
    exact (t.2.mp (by linarith [t.1,ex _ hp good _ hr])) e mem
  · rintro ⟨h,le,eq⟩ p hp use q hq
    have t := (telescope (walk _ hp) h le).2.mpr fun e he => eq e (use e he)
    linarith [(telescope (walk _ hq) h le).1]

end LocalAlignmentRegions
