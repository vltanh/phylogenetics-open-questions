module

public import WangNetworkSpine.Meld

set_option autoImplicit false

@[expose] public section

namespace WangNetworkSpineChallenge
noncomputable section
open Finset
open scoped Classical

variable {n m k h r : ℕ} {M : Matrix n m} {P Q R C : Sites m}
  {F S U T A B : Finset (Sites m)} {x y : Fin m}

lemma sites_peak (T : Finset (Sites m)) : sitesOf (peak T) = sitesOf T := by
  refine Subset.antisymm (sites_mono peak_sub) ?_
  intro x q
  obtain ⟨P,p,y⟩ := sites_iff.mp q
  obtain ⟨Q,u,b⟩ := peak_above p (ne_empty_iff_nonempty.mpr ⟨x,y⟩)
  exact sites_iff.mpr ⟨_,u,b y⟩

lemma batch_cost (t : residue (residue S) ⊆ U) :
    (S \ U).card ≤ (peak S).card + (peak (residue S)).card := by
  refine le_trans (card_le_card ?_) (card_union_le (peak S) (peak (residue S)))
  intro P p
  obtain ⟨g,n⟩ := mem_sdiff.mp p
  by_contra r
  exact n (t (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨g,fun l => r (mem_union_left _ l)⟩,
    fun l => r (mem_union_right _ l)⟩))

lemma pay_batch (z : ∅ ∈ S) (u : residue (residue S) ⊆ U) (e : sitesOf U ⊆ sitesOf S)
    (d : k ≤ h + (peak (residue (residue S))).card)
    (p : Pending S U (sitesOf S) k) : Built S (h + stepCost S) := by
  rcases p with ⟨x,y⟩|⟨n,a,b⟩
  · exact ⟨U,k,by unfold stepCost;omega,y,x,e⟩
  have t := u (zero_res (zero_res z))
  have l := b.batch (T := S \ U) t a (by
    intro P j
    exact ⟨empty_subset _,active_in (mem_sdiff.mp j).1,(mem_sdiff.mp j).2⟩)
  have y : S \ U ≠ ∅ := fun f => n (sdiff_eq_empty_iff_subset.mp f)
  rw [ite_eq_right y] at l
  have w : S \ U ⊆ S := sdiff_subset
  have r : S \ U ∪ U = S ∪ U := by ext; simp
  have v := batch_cost u
  refine ⟨_,_,?_,l.weaken (union_subset w (erase_insert_subset _ _)),?_,?_⟩
  · unfold stepCost; omega
  · rw [r]; exact subset_union_left
  · rw [r]
    intro x b
    obtain ⟨P,g,z⟩ := sites_iff.mp b
    rcases mem_union.mp g with j|j
    · exact active_in j z
    · exact e (active_in j z)

lemma pay_mature (z : ∅ ∈ S) (u : residue (residue S) ⊆ U)
    (e : sitesOf U ⊆ sitesOf (residue (residue S)))
    (d : k ≤ h + (peak (residue (residue S))).card)
    (p : Pending S U (sitesOf (residue (residue S))) k) : Built S (h + stepCost S) := by
  have t : sitesOf (residue (residue S)) ⊆ sitesOf S :=
    sites_mono (residue_sub.trans residue_sub)
  by_cases f : sitesOf S ∈ U
  · have a := Subset.antisymm (active_in f |>.trans e) t
    rw [← a] at p
    exact pay_batch z u (e.trans t) d p
  rcases p with ⟨x,y⟩|⟨n,a,b⟩
  · exact ⟨U,k,by unfold stepCost;omega,y,x,e.trans t⟩
  have v := b.mutate a t f (fun _ j => inter_subset_left.trans ((active_in j).trans e))
  have m := v.weaken (insert_subset_insert _ (erase_insert_subset _ _))
  refine pay_batch z (u.trans (subset_insert _ _)) ?_ d (pending_step n m)
  rw [sites_insert]
  exact union_subset Subset.rfl (e.trans t)

lemma Built.pay (z : ∅ ∈ S) (b : Built (residue (residue S)) k) :
    Built S (k + stepCost S) := by
  obtain ⟨U,c,d,a,j,u⟩ := b
  have x := a.weaken (residue_sub.trans residue_sub)
  obtain ⟨V,t,r,l,i,_,q⟩ := collect x (j (zero_res (zero_res z))) (peak_sub.trans j)
  rw [sites_peak] at q
  exact pay_mature z (j.trans l) (i.trans u) (r.trans (Nat.add_le_add_right d _)) q

lemma Built.cut (e : privateSite S P x) (b : Built (trim S P x) k) : Built S k := by
  obtain ⟨U,c,d,a,j,u⟩ := b
  have y : x ∉ sitesOf U := by
    intro z
    obtain ⟨Q,t,g⟩ := sites_iff.mp (u z)
    exact e.absent t g
  have w : P ∉ U := fun t => y (active_in t e.2.1)
  have q : sitesOf (trim S P x) ⊆ sitesOf S := by
    rw [trim,sites_insert]
    exact union_subset ((erase_subset _ _).trans (active_in e.1)) (sites_mono (erase_subset _ _))
  have f := a.mutate (j (mem_insert_self _ _)) (erase_subset x P) w (by
    intro R r b p
    obtain ⟨g,z⟩ := mem_inter.mp p
    exact mem_erase.mpr ⟨fun u => y (u ▸ active_in r g),z⟩)
  refine ⟨_,_,d,f.weaken ?_,?_,?_⟩
  · exact insert_subset e.1 ((erase_insert_subset _ _).trans (erase_subset _ _))
  · intro R t
    by_cases v : R = P
    · exact mem_insert.mpr (.inl v)
    exact mem_insert_of_mem (j (mem_insert_of_mem (mem_erase.mpr ⟨v,t⟩)))
  · rw [sites_insert]
    exact union_subset (active_in e.1) (u.trans q)

lemma schedule_build (t : Schedule S r k) (z : ∅ ∈ S) : Built S k := by
  induction t with
  | stop => exact ⟨_,0,le_rfl,Can.start _,Subset.rfl,Subset.rfl⟩
  | cut p _ ih => exact (ih (p.zero z)).cut p
  | pay _ _ _ ih => exact (ih (zero_res (zero_res z))).pay z

/-- `thm:rebuild` Reverse replay of a schedule builds a labelled network within its cost allowance. -/
theorem Proof.schedule_upper {n m : ℕ} (M : Matrix n m) (r k : ℕ)
    (t : Schedule (projections M univ) r k) : ∃ c, Achievable M c ∧ c ≤ k := by
  obtain ⟨U,c,l,g,a,_⟩ := schedule_build t (Proof.zero_profile_member _ _)
  refine ⟨_,g.finish ?_ ?_,l⟩
  · exact fun i => a (by simpa using profile_mem M univ i)
  · intro P p
    obtain ⟨i,k⟩ := profile_iff.mp p
    exact ⟨i,by simpa using k⟩

end
end WangNetworkSpineChallenge
