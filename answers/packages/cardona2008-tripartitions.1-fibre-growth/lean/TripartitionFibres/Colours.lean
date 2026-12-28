module

public import TripartitionFibres.Strict

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TripartitionFibresChallenge

open Network Spot
namespace Spine
variable {d k l : ℕ}

def collapse (l : ℕ) : Spot d k → Spot l k
  | b i => if i.val = 0 then start l k else if i.val ≤ d+1 then p l k else
    b ⟨l+(i.val-d),by omega⟩
  | a => a
  | h i => h i
  | z i => z i

theorem collapse_root (x : Spot d k) :
    collapse l x = start l k ↔ x = start d k := by
  cases x with
  | b i =>
    simp only [collapse]
    split_ifs <;> simp only [p,start,Spot.b.injEq,Fin.ext_iff,true_iff] <;> omega
  | _ => simp [collapse,start]

theorem collapse_sees (x : Spot d k) (i : Fin (k+2)) :
    sees x (tip d i) ↔ sees (collapse l x) (tip l i) := by
  cases x <;> simp only [collapse,tip] <;> split_ifs <;>
    simp [start,p,c,sees] <;> omega

structure Anchored (f : Assignment d k) : Prop where
  onto : Function.Surjective f
  root : f 0 = none

variable {f : Assignment d k} {t : Assignment l k}

theorem collapse_dom (hf : Anchored f) (ht : Anchored t) (x : Spot d k) (i : Fin (k+2)) :
    (full f).dominates x (tip d i) ↔ (full t).dominates (collapse l x) (tip l i) := by
  unfold tip
  split_ifs
  · rw [dom_a,dom_a]
    simpa only [tip,Fin.val_zero,↓reduceDIte] using
      (collapse_sees (l:=l) x ⟨0,by omega⟩)
  · rw [dom_c f hf.root,dom_c t ht.root,collapse_root]
    cases x <;> simp only [collapse] <;> (try split_ifs) <;> simp [p,start] <;> omega
  · rw [dom_z f hf.onto hf.root,dom_z t ht.onto ht.root,collapse_root]
    cases x <;> simp only [collapse] <;> (try split_ifs) <;> simp [p,start]

theorem common_profile (hf : Anchored f) (ht : Anchored t) (x : Spot d k) :
    (full f).profile x = (full t).profile (collapse l x) := by
  refine Prod.ext ?_ ?_
  · ext i
    rw [mem_cluster_iff,mem_cluster_iff,reach (form f),reach (form t)]
    exact collapse_sees _ _
  · ext i
    rw [mem_strict_cluster_iff,mem_strict_cluster_iff]
    exact collapse_dom hf ht x i

theorem support_subset (hf : Anchored f) (ht : Anchored t) :
    (full f).support ⊆ (full t).support := by
  intro key hk
  obtain ⟨x,hx,hn⟩ := (has_profile (valid (form f)) (in_root f) _).mp hk
  exact (has_profile (valid (form t)) (in_root t) _).mpr
    ⟨_,(common_profile hf ht x).symm.trans hx, fun e => hn ((collapse_root x).mp e)⟩

theorem same_support (hf : Anchored f) (ht : Anchored t) :
    (full f).support = (full t).support :=
  Set.Subset.antisymm (support_subset hf ht) (support_subset ht hf)

theorem mass_eq {q : Assignment d k} (h₁ : Anchored f) (h₂ : Anchored q)
    (hm : many f = many q) : (full f).multiplicity = (full q).multiplicity := by
  have hd (x : Spot d k) : (full f).inDegree x = (full q).inDegree x := by
    by_cases e : x = start d k
    · rw [e,in_root,in_root]
    by_cases he : ∃ i, x = get d i
    · obtain ⟨i,rfl⟩ := he
      rw [in_get,in_get,hm]
    have hn : ∀ i, x ≠ get d i := fun i h => he ⟨i,h⟩
    rw [in_one f e hn,in_one q e hn]
  have hp (x : Spot d k) : (full f).profile x = (full q).profile x :=
    (common_profile h₁ h₂ x).trans (common_profile h₂ h₂ x).symm
  funext key
  unfold multiplicity
  refine sum_congr rfl (fun x _ => ?_)
  rw [hp,hd]

theorem marked_absent (ht : Anchored f) (x : Spot d k)
    (ha : (full f).dominates x a) (hc : (full f).dominates x (c d k)) : x = start d k := by
  rw [dom_a] at ha
  rcases (dom_c f ht.root).mp hc with h | ⟨j,rfl,hj⟩
  · exact h
  · change j.val ≤ d+1 at ha
    omega

theorem marked_forces {q : Assignment d k} (hf : Function.Bijective f)
    (hq : Anchored q) (he : (full f).support = (full q).support) : f 0 = none := by
  obtain ⟨i,hi⟩ := hf.2 none
  by_contra hn
  have hne : send k i ≠ start d k := by
    intro eq
    have ht : i = 0 := (send_inj (j:=0) (k:=k)).mp eq
    exact hn (ht ▸ hi)
  have hm := (has_profile (valid (form f)) (in_root f) _).mpr ⟨send k i,rfl,hne⟩
  rw [he] at hm
  obtain ⟨x,hx,hxx⟩ := (has_profile (valid (form q)) (in_root q) _).mp hm
  have hw (j : Fin (k+2)) :
      (full f).dominates (send k i) (tip d j) → (full q).dominates x (tip d j) := by
    intro hd
    have ht := (mem_strict_cluster_iff x j (N := full q))
    apply ht.mp
    unfold strictCluster
    rw [hx]
    exact (mem_strict_cluster_iff _ _).mpr hd
  exact hxx (marked_absent hq x (hw ⟨0,by omega⟩ ((dom_a f).mpr (by
    change i.val ≤ d+1;omega))) (hw ⟨1,by omega⟩ (donor_forces_c f hf.1 i hi)))

end Spine

end TripartitionFibresChallenge
