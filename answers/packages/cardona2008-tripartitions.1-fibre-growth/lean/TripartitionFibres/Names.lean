module

public import TripartitionFibres.Completions
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TripartitionFibresChallenge

open Network Spot
namespace Spine
variable {d k : ℕ}

def split : Spot d k ≃ Index d k ⊕ Unit ⊕ Fin k ⊕ Fin k where
  toFun
    | b i => .inl i
    | a => .inr (.inl ())
    | h j => .inr (.inr (.inl j))
    | z j => .inr (.inr (.inr j))
  invFun
    | .inl i => b i
    | .inr (.inl _) => a
    | .inr (.inr (.inl j)) => h j
    | .inr (.inr (.inr j)) => z j
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with x | _ | y | w <;> rfl

theorem spot_card : Fintype.card (Spot d k) = d+3*k+5 := by
  rw [Fintype.card_congr split]
  simp [Index]
  omega

def toSpot : FamilyVertex k → Spot k k
  | .inl t =>
    if t.val = 0 then start k k else if t.val = 1 then p k k
    else if t.val = 2 then g k k else if t.val = 3 then a else c k k
  | .inr (i,t) =>
    if t.val = 0 then send k i.succ else if t.val = 1 then fork k i
    else if t.val = 2 then h i else z i

set_option maxHeartbeats 2000000 in
theorem toSpot_inj : Function.Injective (toSpot (k := k)) := by
  intro u v hv
  rcases u with s | ⟨i,s⟩ <;> rcases v with t | ⟨j,t⟩ <;>
    fin_cases s <;> fin_cases t <;>
    simp [toSpot,start,p,g,c,send,fork,Fin.ext_iff] at * <;> omega

def chart (k : ℕ) : FamilyVertex k ≃ Spot k k :=
  Equiv.ofBijective toSpot ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨toSpot_inj, by rw [spot_card];simp [FamilyVertex];omega⟩)

theorem named (i : Fin (k+2)) : chart k (namedLeaf i) = tip k i := by
  change toSpot _ = _
  unfold namedLeaf tip
  split_ifs <;> rfl

set_option maxHeartbeats 2000000 in
theorem base_named (hk : 0 < k) (u v : FamilyVertex k) :
    reductionArc u v = true ↔ base (chart k u) (chart k v) := by
  change reductionArc u v = true ↔ base (toSpot u) (toSpot v)
  rcases u with s | ⟨i,s⟩ <;> rcases v with t | ⟨j,t⟩ <;>
    fin_cases s <;> fin_cases t <;>
    simp [toSpot,start,p,g,c,send,fork,Fin.ext_iff,reductionArc,base] <;> omega

theorem red_iso (hk : 0 < k) :
    ArcIso (reduction k) (graph (base : Relation k k)) := by
  refine ⟨chart k,rfl,named,fun u v => Bool.eq_iff_iff.mpr ?_⟩
  exact (base_named hk u v).trans edge.symm

theorem rec_name (j : Option (Fin k)) : chart k (receiver j) = get k j := by
  cases j <;> rfl

def route (π : Equiv.Perm (Option (Fin k))) : Assignment k k :=
  fun i => π (finSuccEquiv k i)

theorem route_bij (π : Equiv.Perm (Option (Fin k))) : Function.Bijective (route π) :=
  π.bijective.comp (finSuccEquiv k).bijective

theorem route_inj : Function.Injective (route (k := k)) := by
  intro π σ e
  apply Equiv.ext
  intro j
  obtain ⟨i,rfl⟩ := (finSuccEquiv k).surjective j
  exact congrFun e i

theorem route_surj (f : Assignment k k) (hf : Function.Bijective f) :
    ∃ π, route π = f := by
  refine ⟨(finSuccEquiv k).symm.trans (Equiv.ofBijective f hf),?_⟩
  funext i
  simp [route]

theorem extra_name (π : Equiv.Perm (Option (Fin k))) (u v : FamilyVertex k) :
    jump (route π) (chart k u) (chart k v) ↔
      (match u with
      | .inl t => t.val = 0 ∧ v = receiver (π none)
      | .inr (i,t) => t.val = 0 ∧ v = receiver (π (some i))) := by
  have hs (i : Fin (k+1)) :
      jump (route π) (send k i) (chart k v) ↔ v = receiver (route π i) := by
    rw [jump_from,← rec_name,(chart k).injective.eq_iff]
  rcases u with t | ⟨i,t⟩
  · by_cases ht : t.val = 0
    · have eq : t = 0 := Fin.ext ht
      subst t
      exact (hs 0).trans (by simp [route])
    have hn : ∀ i, chart k (.inl t) ≠ send k i := by
      change ∀ i, toSpot (.inl t) ≠ send k i
      fin_cases t <;> simp [toSpot,p,g,c,send,Fin.ext_iff] at * <;> omega
    simp only [no_jump_from _ hn,ht,false_and]
  · by_cases ht : t.val = 0
    · have eq : t = 0 := Fin.ext ht
      subst t
      exact (hs i.succ).trans (by simp [route])
    have hn : ∀ j, chart k (.inr (i,t)) ≠ send k j := by
      change ∀ j, toSpot (.inr (i,t)) ≠ send k j
      fin_cases t <;> simp [toSpot,fork,send,Fin.ext_iff] at *; omega
    simp only [no_jump_from _ hn,ht,false_and]

theorem complete_iso (hk : 0 < k) (π : Equiv.Perm (Option (Fin k))) :
    ArcIso (completion π) (full (route π)) := by
  refine ⟨chart k,rfl,named,fun u v => Bool.eq_iff_iff.mpr ?_⟩
  suffices aux : ∀ u v : FamilyVertex k, completionArc π u v = true ↔
      (full (route π)).arc (chart k u) (chart k v) = true from aux u v
  intro u v
  rw [links_edge,extra_name,← base_named hk]
  cases u <;> simp [completionArc]

end Spine

end TripartitionFibresChallenge
