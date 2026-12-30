module

public import DirectRF.Distance
public import DirectRF.JointDefs

@[expose] public section

namespace DirectRF

open Finset

theorem total_overlap {V W K C : Type} [DecidableEq K] [DecidableEq C]
    (x : V → C) (y : W → C) (a : V → K) (b : W → K)
    (exactKey : ∀ i j, a i = b j ↔ x i = y j)
    (s : Finset V) (t : Finset W) :
    overlap a b s t = overlap x y s t := by
  classical
  have pairs (k) (hk : k ∈ s.image a ∩ t.image b) :
      ∃ v w, v ∈ s ∧ w ∈ t ∧ a v = k ∧ b w = k := by
    obtain ⟨hv,hw⟩ := mem_inter.mp hk
    obtain ⟨v,vs,vk⟩ := mem_image.mp hv
    obtain ⟨w,wt,wk⟩ := mem_image.mp hw
    exact ⟨v,w,vs,wt,vk,wk⟩
  choose v w spec using pairs
  have shared (k) (hk : k ∈ s.image a ∩ t.image b) :
      a (v k hk) = b (w k hk) :=
    (spec k hk).2.2.1.trans (spec k hk).2.2.2.symm
  have eq (k) (hk : k ∈ s.image a ∩ t.image b) :
      x (v k hk) = y (w k hk) := (exactKey _ _).mp (shared k hk)
  unfold overlap
  apply sum_bij (fun k hk => x (v k hk))
  · intro k hk
    exact mem_inter.mpr ⟨mem_image.mpr ⟨_,(spec k hk).1,rfl⟩,
      mem_image.mpr ⟨_,(spec k hk).2.1,(eq k hk).symm⟩⟩
  · intro c hc d hd h
    have e := (exactKey _ _).mpr (h.trans (eq d hd))
    exact (spec c hc).2.2.1.symm.trans (e.trans (spec d hd).2.2.2)
  · intro z hz
    obtain ⟨l,r⟩ := mem_inter.mp hz
    obtain ⟨i,hi,left⟩ := mem_image.mp l
    obtain ⟨j,hj,right⟩ := mem_image.mp r
    have k := (exactKey i j).mpr (left.trans right.symm)
    have hk := mem_inter.mpr ⟨mem_image.mpr ⟨i,hi,rfl⟩,
      mem_image.mpr ⟨j,hj,k.symm⟩⟩
    exact ⟨a i,hk,((exactKey _ _).mp ((spec _ hk).2.2.1.trans k)).trans right⟩
  · intro k hk
    have e := multiplicity x y a b exactKey s t _ _ (shared k hk)
    simpa only [(spec k hk).2.2.1,(spec k hk).2.2.2,← eq k hk] using e

theorem eligibility {V W K C : Type} [DecidableEq K] [DecidableEq C]
    (x : V → C) (y : W → C) (a : V → K) (b : W → K)
    (exactKey : ∀ i j, a i = b j ↔ x i = y j)
    (s : Finset V) (t : Finset W) (ok : W → Prop) [DecidablePred ok]
    (weight : V → ℕ) : charge a b s t ok weight = charge x y s t ok weight := by
  unfold charge
  refine sum_congr rfl fun v _ => ?_
  refine if_congr ?_ rfl rfl
  exact exists_congr fun w => and_congr_right fun _ => and_congr_right fun _ => exactKey _ _

theorem paired_key {V W R S K H : Type} (x : V → R) (y : W → R) (a : V → K) (b : W → K)
    (u : V → S) (v : W → S) (c : V → H) (d : W → H)
    (reach : ∀ i j, a i = b j ↔ x i = y j)
    (strict : ∀ i j, c i = d j ↔ u i = v j) (i : V) (j : W) :
    (a i,c i) = (b j,d j) ↔ (x i,u i) = (y j,v j) := by
  rw [Prod.mk.injEq,Prod.mk.injEq,reach,strict]

theorem strict_pair {V W R K L : Type} [DecidableEq L]
    (x : V → R) (y : W → R) (a : V → K) (b : W → K)
    (u : V → Finset L) (v : W → Finset L) (p : L → ℤ)
    (reach : ∀ i j, a i = b j ↔ x i = y j) (i : V) (j : W)
    (order : ∀ q, ∃ l r : ℤ, l ≤ r ∧ ∀ z, z ∈ u q ↔ l ≤ p z ∧ p z < r) :
    (a i,Moment p (u i)) = (b j,Moment p (v j)) ↔ (x i,u i) = (y j,v j) := by
  apply paired_key x y a b u v (fun q => Moment p (u q)) (fun q => Moment p (v q)) reach
  intro q t
  obtain ⟨l,r,le,cut⟩ := order q
  exact ⟨interval p _ _ l r le (fun z _ => cut z),congrArg (Moment p)⟩

end DirectRF
