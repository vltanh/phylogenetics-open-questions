module

public import BlockParsimony.Bands
public import BlockParsimony.Columns

set_option autoImplicit false

@[expose] public section

namespace BlockParsimony

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

variable {V A B : Type} {g : Net V} {vs : List V} {P : Partition V B}
variable {k : ℕ} {b : B} {v : V} {s t : Switch V} {x y : V → A}

theorem mem_body : v ∈ body P vs b ↔ v ∈ vs ∧ P.tag v = b := by
  simp [body,group]

theorem Split.port (H : Split P g vs k) (b : B) :
    P.entry b ∈ vs ∧ P.tag (P.entry b) = b :=
  mem_body.mp (H.root b)

theorem parent_eq (h : ¬g.retic v) (i : Bool) :
    g.parent v i = g.parent v false := by
  have he : g.parent v false = g.parent v true := not_not.mp h
  cases i <;> simp [he]

theorem parent_mem (g : Net V) (i : Bool) (v : V) : g.parent v i ∈ g.parents v := by
  cases i <;> simp [Net.parents]

theorem pinned_parent {i : Bool} (h : g.Ordered vs) (hv : v ∈ vs)
    (hp : g.parent v i ≠ g.sink) : g.parent v i ∈ vs :=
  (h.incoming hv i).resolve_right hp

theorem arc_zero {i : Switch V} {a : V → A} (hp : g.parent v (i v) ≠ g.sink)
    (h : arc g mismatch i a v = 0) :
    a v = a (g.parent v (i v)) := by
  by_contra he
  simp [arc,hp,mismatch,bit,he] at h

theorem arc_le_one (g : Net V) (v : V) (s : Switch V) (x : V → A) :
    arc g mismatch s x v ≤ 1 := by
  unfold arc mismatch
  split
  · omega
  · exact bit_le _

theorem Split.flat (H : Split P g vs k) (hb : localCharge g vs P b s x = 0) :
    ∀ v ∈ body P vs b, x v = x (P.entry b) := by
  have go : ∀ u ∈ vs, P.tag u = b → x u = x (P.entry b) := by
    refine H.ordered.induce (fun u => P.tag u = b → x u = x (P.entry b)) ?_
    intro u hu ih he
    by_cases hr : u = P.entry b
    · rw [hr]
    have hp := mem_body.mp (H.inside u hu (by rwa [he]) (s u))
    have hv : u ∈ (body P vs b).erase (P.entry b) :=
      mem_erase.mpr ⟨hr,mem_body.mpr ⟨hu,he⟩⟩
    have hc : arc g mismatch s x u = 0 := Nat.eq_zero_of_le_zero
      ((single_le_sum (f:=arc g mismatch s x) (fun _ _ => Nat.zero_le _) hv).trans hb.le)
    have hn : g.parent u (s u) ≠ g.sink := fun e => H.ordered.free (e ▸ hp.1)
    exact (arc_zero hn hc).trans (ih _ hp.1 (hp.2.trans he))
  exact fun u hu => go u (mem_body.mp hu).1 (mem_body.mp hu).2

theorem Split.entry_cost (H : Split P g vs k) (s : Switch V) (x : V → A) (b : B) :
    energy g mismatch (body P vs b) s x =
      arc g mismatch s x (P.entry b) + localCharge g vs P b s x := by
  exact (add_sum_erase _ (arc g mismatch s x) (H.root b)).symm

theorem Split.uniform (H : Split P g vs k) (ht : active P vs x y b = 1)
    (hn : noise g vs P s t x y b = 0) :
    ∀ v ∈ body P vs b, x v ≠ y v := by
  have hx := H.flat (s:=s) (x:=x) (b:=b) (by unfold noise at hn;omega)
  have hy := H.flat (s:=t) (x:=y) (b:=b) (by unfold noise at hn;omega)
  unfold active bit at ht
  split at ht
  · rename_i he
    obtain ⟨u,hu,hne⟩ := he
    intro v hv h
    apply hne
    rw [hx _ hu,hy _ hu,←hx _ hv,←hy _ hv,h]
  · contradiction

theorem regroup [Fintype B] (S : Finset V) (tag : V → B)
    (g : Net V) (d : A → A → ℕ) (s : Switch V) (x : V → A) :
    ∑ b, energy g d (group S tag b) s x = energy g d S s x :=
  sum_fiberwise S tag (arc g d s x)

theorem Split.total [Fintype B] (H : Split P g vs k) (s t : Switch V) (x y : V → A) :
    ∑ b, (noise g vs P s t x y b + load g s t x y (P.entry b)) =
      BlockParsimony.energy g mismatch vs.toFinset s x +
      BlockParsimony.energy g mismatch vs.toFinset t y := by
  rw [←regroup _ P.tag _ _ s,←regroup _ P.tag _ _ t, ←sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  change _ = BlockParsimony.energy _ _ (body P vs b) _ _ + BlockParsimony.energy _ _ (body P vs b) _ _
  rw [H.entry_cost,H.entry_cost]
  unfold noise load
  omega

end
end BlockParsimony
