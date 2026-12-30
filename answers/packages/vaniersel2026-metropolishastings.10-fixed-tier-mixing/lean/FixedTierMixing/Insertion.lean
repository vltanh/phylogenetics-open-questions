module

public import FixedTierMixing.CodeDefs
public import FixedTierMixing.Tube

set_option autoImplicit false

@[expose] public section

namespace FixedTierMixing.Proof

open Finset
open scoped Classical

variable {k p v t a : ℕ} {A : ArcBag} {H T : Multiset ℕ}

lemma mem_roster (k v : ℕ) : v ∈ roster k ↔ 1 ≤ v ∧ v ≤ 2*k+1 := by
  induction k with
  | zero => simp [roster]; omega
  | succ i ih =>
    simp only [roster,Multiset.mem_add,Multiset.mem_singleton,ih]
    omega

lemma tail_bound (k v : ℕ) (h : v ∈ branches k) : v ≤ 2*k := by
  induction k with
  | zero => simpa [branches] using h
  | succ k ih =>
    simp only [branches,Multiset.mem_add,Multiset.mem_singleton] at h
    rcases h with (h|h)|h
    · exact (ih h).trans (by omega)
    · omega
    · omega

lemma roster_nodup (k : ℕ) : (roster k).Nodup := by
  induction k with
  | zero => simp [roster]
  | succ k ih =>
    rw [roster,add_comm,Multiset.singleton_add,Multiset.nodup_cons]
    constructor
    · simp [mem_roster]
    rw [add_comm,Multiset.singleton_add,Multiset.nodup_cons]
    exact ⟨by simp [mem_roster],ih⟩

lemma target_ok (w : Word (k+1)) : target w ∈ roster k := by
  rw [mem_roster]
  have h := (w (Fin.last k)).isLt
  simp only [Fin.val_last] at h
  unfold target
  omega

lemma host_of_mem (h : v ∈ A.map Prod.snd) : ∃ p B, A = B + arc p v := by
  obtain ⟨⟨p,u⟩,hm,rfl⟩ := Multiset.mem_map.mp h
  obtain ⟨B,eq⟩ := Multiset.exists_cons_of_mem hm
  exact ⟨p,B,eq.trans (by rw [arc,add_comm,Multiset.singleton_add])⟩

lemma no_host (h : ((A + arc p v).map Prod.snd).Nodup) : v ∉ A.map Prod.snd := by
  rw [arc,add_comm,Multiset.singleton_add,Multiset.map_cons,Multiset.nodup_cons] at h
  exact h.1

lemma no_redirect (h : v ∉ A.map Prod.snd) : redirect A v t = A := by
  rw [redirect]
  conv_rhs => rw [← Multiset.map_id A]
  apply Multiset.map_congr rfl
  rintro ⟨x,y⟩ hx
  have ne : y ≠ v := fun e => h (Multiset.mem_map.mpr ⟨_,hx,e⟩)
  simp [bump,ne]

lemma at_host (h : ((A + arc p v).map Prod.snd).Nodup) (t a : ℕ) :
    grow (A + arc p v) v t a = A + arc p t + arc t v + arc t a := by
  have r := no_redirect (t:=t) (no_host h)
  unfold redirect at r
  simp only [grow,redirect,Multiset.map_add,arc,Multiset.map_singleton]
  rw [show bump v t v = t by simp [bump],r]

lemma reached_growth (tree : TreeOn H T (A + arc p v)) (t a : ℕ) :
    ∀ x y, (x,y) ∈ A + arc p t + arc t v + arc t a →
      Directed (A + arc p t + arc t v + arc t a) 0 y := by
  let B := A + arc p t + arc t v + arc t a
  have pt : (p,t) ∈ B := by simp [B,arc]
  have tv : (t,v) ∈ B := by simp [B,arc]
  have ta : (t,a) ∈ B := by simp [B,arc]
  have step (u z) (e : (u,z) ∈ A + arc p v) (pre : Directed B 0 u) : Directed B 0 z := by
    simp only [arc,Multiset.mem_add,Multiset.mem_singleton,Prod.mk.injEq] at e
    rcases e with e|⟨rfl,rfl⟩
    · exact .next pre (by simp [B,e])
    exact .next (.next pre pt) tv
  have old : (p,v) ∈ A + arc p v := by simp [arc]
  have lift := directed_transfer (previous_reached (by rw [tree.heads]; exact tree.nodup)
    (by rw [tree.heads]; exact tree.root) old (tree.reach _ _ old)) step
  have rt := Directed.next lift pt
  intro x y e
  simp only [arc,Multiset.mem_add,Multiset.mem_singleton,Prod.mk.injEq] at e
  rcases e with ((e|⟨rfl,rfl⟩)|⟨rfl,rfl⟩)|⟨rfl,rfl⟩
  · exact directed_transfer (tree.reach _ _ (Multiset.mem_add.mpr (.inl e))) step
  · exact rt
  · exact .next rt tv
  · exact .next rt ta

end FixedTierMixing.Proof
