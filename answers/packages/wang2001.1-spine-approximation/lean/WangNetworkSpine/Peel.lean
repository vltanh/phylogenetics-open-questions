module

public import WangNetworkSpine.Plans
public import WangNetworkSpine.Assemble

set_option autoImplicit false

@[expose] public section

namespace WangNetworkSpineChallenge
noncomputable section
open Finset
open scoped Classical

variable {n m k h r : ℕ} {M : Matrix n m} {P Q R C : Sites m}
  {F S U T A B : Finset (Sites m)} {x y : Fin m}

lemma peak_iff : P ∈ peak S ↔ P ∈ S ∧ P ≠ ∅ ∧ ∀ Q ∈ S, P ⊆ Q → P = Q := by
  simp [peak]

lemma peak_sub : peak S ⊆ S := filter_subset _ _

lemma residue_sub : residue S ⊆ S := sdiff_subset

lemma zero_res (e : ∅ ∈ S) : ∅ ∈ residue S :=
  mem_sdiff.mpr ⟨e,fun k => (peak_iff.mp k).2.1 rfl⟩

lemma peak_above (h : P ∈ S) (g : P ≠ ∅) : ∃ Q ∈ peak S, P ⊆ Q := by
  obtain ⟨Q,t,l⟩ := (S.filter (fun Q => P ⊆ Q)).exists_max_image card
    ⟨P,mem_filter.mpr ⟨h,Subset.rfl⟩⟩
  obtain ⟨t,u⟩ := mem_filter.mp t
  refine ⟨Q,peak_iff.mpr ⟨t,fun y => g (Subset.antisymm (u.trans y.le) (empty_subset _)),?_⟩,u⟩
  exact fun R s p => eq_of_subset_of_card_le p (l _ (mem_filter.mpr ⟨s,u.trans p⟩))

lemma privateSite.ne (e : privateSite S P x) : P ≠ ∅ :=
  ne_empty_iff_nonempty.mpr ⟨x,e.2.1⟩

lemma privateSite.spec (e : privateSite S P x) (g : Q ∈ S.erase P) : x ∉ Q :=
  fun a => (mem_erase.mp g).1 (e.2.2 Q (mem_erase.mp g).2 a)

lemma privateSite.absent (e : privateSite S P x) (g : Q ∈ trim S P x) : x ∉ Q := by
  rcases mem_insert.mp g with rfl|u
  · simp
  · exact e.spec u

lemma privateSite.zero (e : privateSite S P x) (h : ∅ ∈ S) : ∅ ∈ trim S P x :=
  mem_insert_of_mem (mem_erase.mpr ⟨e.ne.symm,h⟩)

def weight (S : Finset (Sites m)) := S.card + (sitesOf S).card

lemma privateSite.dec (e : privateSite S P x) : weight (trim S P x) < weight S := by
  have d : (trim S P x).card ≤ S.card :=
    (card_insert_le _ _).trans (card_erase_add_one e.1).le
  apply Nat.add_lt_add_of_le_of_lt d
  apply card_lt_card
  refine ⟨?_,fun q => ?_⟩
  · intro y t
    obtain ⟨Q,u,l⟩ := sites_iff.mp t
    rcases mem_insert.mp u with rfl|a
    · exact sites_iff.mpr ⟨P,e.1,(mem_erase.mp l).2⟩
    · exact sites_iff.mpr ⟨Q,(mem_erase.mp a).2,l⟩
  · obtain ⟨Q,u,l⟩ := sites_iff.mp (q (sites_iff.mpr ⟨P,e.1,e.2.1⟩))
    exact e.absent u l

lemma pay_dec (g : (peak S).Nonempty) : weight (residue (residue S)) < weight S := by
  have t := (residue_sub (S := residue S)).trans residue_sub
  obtain ⟨Q,b⟩ := g
  refine Nat.add_lt_add_of_lt_of_le (card_lt_card ⟨t,fun y =>
    (mem_sdiff.mp (residue_sub (y (peak_sub b)))).2 b⟩) (card_le_card ?_)
  intro x h
  obtain ⟨P,k,u⟩ := sites_iff.mp h
  exact sites_iff.mpr ⟨P,t k,u⟩

/-- `thm:plan` Stripping private sites and the upper layers terminates on any rooted profile set. -/
theorem Proof.schedule_exists {m : ℕ} (S : Finset (Sites m)) (e : ∅ ∈ S) :
    ∃ r k, Schedule S r k := by
  induction S using (measure weight).wf.induction with
  | h S ih =>
    by_cases h : (peak S).Nonempty
    · by_cases t : shared S
      · obtain ⟨r,k,f⟩ := ih _ (pay_dec h) (zero_res (zero_res e))
        exact ⟨_,_,.pay t h f⟩
      unfold shared at t
      push Not at t
      obtain ⟨P,p,x,d,u⟩ := t
      have a : privateSite S P x := ⟨p,d,fun Q c g => by by_contra r; exact u Q c r g⟩
      obtain ⟨r,k,f⟩ := ih _ a.dec (a.zero e)
      exact ⟨_,_,.cut a f⟩
    · have d : S = {∅} := by
        ext P
        rw [mem_singleton]
        refine ⟨fun t => ?_,fun k => k.symm ▸ e⟩
        by_contra n
        obtain ⟨Q,u,_⟩ := peak_above t n
        exact h ⟨_,u⟩
      rw [d]
      exact ⟨0,0,.stop⟩

end
end WangNetworkSpineChallenge
