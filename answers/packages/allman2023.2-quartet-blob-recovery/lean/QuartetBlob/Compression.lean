module

public import QuartetBlob.Masks
public import QuartetBlob.Overlap
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset

set_option autoImplicit false

@[expose] public section

namespace QuartetBlobProof

open QuartetBlob

variable {n : ℕ}

open Finset

variable [NeZero n] {a b c : ℕ} {B : Finset Entry} {P Q R : Entry}

lemma best_spec (n : ℕ) [NeZero n] (hB : B.Nonempty) :
    best n B ∈ B ∧ ∀ Q ∈ B, Better n (best n B) Q := by
  let cost := fun q : Entry => (imageSet n q.1).card
  obtain ⟨p,hp,top⟩ := B.exists_max_image cost hB
  let leaders := B.filter (fun q => cost q = cost p)
  have existQ : leaders.Nonempty := ⟨p,mem_filter.mpr ⟨hp,rfl⟩⟩
  obtain ⟨q,hq,low⟩ := leaders.exists_min_image Prod.snd existQ
  obtain ⟨hqh,hqv⟩ := mem_filter.mp hq
  refine Classical.epsilon_spec (p := fun q => q ∈ B ∧ ∀ r ∈ B, Better n q r) ?_
  refine ⟨q,hqh,?_⟩
  intro r hr
  refine ⟨(top r hr).trans hqv.ge,fun eq => low r (mem_filter.mpr ⟨hr,?_⟩)⟩
  exact eq.symm.trans hqv

lemma kept_subset : keep n a b B ⊆ B := by
  intro p hp
  obtain ⟨H,hH,rfl⟩ := mem_image.mp hp
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hH
  let F := B.filter (fun r => mask n a b r = mask n a b q)
  have hn : F.Nonempty := ⟨q,mem_filter.mpr ⟨hq,rfl⟩⟩
  exact (mem_filter.mp (best_spec n hn).1).1

lemma kept_rep (n a b : ℕ) [NeZero n] (h : P ∈ B) :
    ∃ Q ∈ keep n a b B, Replaces n a b Q P := by
  let H := mask n a b P
  let F := B.filter (fun q => mask n a b q = H)
  have hp : P ∈ F := mem_filter.mpr ⟨h,rfl⟩
  obtain ⟨u,v⟩ := best_spec n (show F.Nonempty from ⟨P,hp⟩)
  exact ⟨_,mem_image.mpr ⟨H,mem_image_of_mem _ h,rfl⟩,(mem_filter.mp u).2,v P hp⟩

theorem bounded_states (ha : a < 2*n) (hb : b < 2*n) (B : Finset Entry) :
    (keep n a b B).card ≤ 16 := by
  have sub : B.image (mask n a b) ⊆ (wall n a b).powerset := by
    intro s hs
    obtain ⟨p,_,rfl⟩ := mem_image.mp hs
    exact mem_powerset.mpr inter_subset_right
  refine card_image_le.trans ((card_le_card sub).trans ?_)
  rw [card_powerset]
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (tiny_wall ha hb)

lemma replaces_trans (h : Replaces n a b P Q) (g : Replaces n a b Q R) : Replaces n a b P R := by
  refine ⟨h.1.trans g.1, g.2.1.trans h.2.1,?_⟩
  intro eq
  have := h.2.1
  have := g.2.1
  exact (h.2.2 (by omega)).trans (g.2.2 (by omega))

lemma replaces_join {cap : ℕ} (bn : b < 2*n)
    {L R L' R' : Entry} (h : Region cap a c L.1 L.2) (g : Region cap c b R.1 R.2)
    (h' : Region cap a c L'.1 L'.2) (g' : Region cap c b R'.1 R'.2)
    (l : Replaces n a c L' L) (r : Replaces n c b R' R) :
    Replaces n a b (merge a b L' R') (merge a b L R) := by
  have joint : shared n a c b L' R' = shared n a c b L R := by
    unfold shared
    rw [l.1,r.1]
  constructor
  · rw [mask_recurrence bn h' g',joint,mask_recurrence bn h g]
  have u := score_recurrence bn h g
  have v := score_recurrence bn h' g'
  rw [l.1,r.1,joint] at v
  have := l.2.1
  have := r.2.1
  exact ⟨by omega,fun _ => Nat.add_le_add (l.2.2 (by omega)) (r.2.2 (by omega))⟩

end QuartetBlobProof
