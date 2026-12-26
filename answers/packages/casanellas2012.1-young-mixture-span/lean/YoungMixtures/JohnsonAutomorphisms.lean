import YoungMixtures.JohnsonStates

/-! Partial supporting result, supplied as classical prior context:
the Johnson action on two-element subsets is 2-closed once the ground set
has at least five elements. No novelty is claimed for this classification.
Complete source-reviewed proof draft; no Lean compilation is claimed. -/

noncomputable section
open scoped BigOperators Classical

namespace YoungMixtures.Johnson

section Automorphisms
variable {α : Type} [Fintype α]

def pairState (a b : α) (hab : a ≠ b) : State α :=
  ⟨{a,b},Finset.card_pair hab⟩

theorem state_eq_pair (s : State α) {a b : α} (hab : a ≠ b)
    (ha : a ∈ s.val) (hb : b ∈ s.val) : s.val = {a,b} := by
  have hs : ({a,b} : Finset α) ⊆ s.val := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ha
    · exact hb
  exact (Finset.eq_of_subset_of_card_le hs
    (by simpa only [s.property,Finset.card_pair hab] using Nat.le_refl 2)).symm

theorem state_pair_at (s : State α) (a : α) (ha : a ∈ s.val) :
    ∃ b, a ≠ b ∧ s.val = {a,b} := by
  obtain ⟨u,v,huv,hs⟩ := Finset.card_eq_two.mp s.property
  have h : a = u ∨ a = v := by simpa [hs] using ha
  rcases h with rfl | rfl
  · exact ⟨v,huv,hs⟩
  · exact ⟨u,huv.symm,by simpa [Finset.pair_comm] using hs⟩

theorem pairState_other_injective (a b c : α) (hab : a ≠ b) (hac : a ≠ c)
    (h : pairState a b hab = pairState a c hac) : b = c := by
  have hb : b ∈ (pairState a c hac).val := by
    rw [← h]
    simp [pairState]
  simpa [pairState,Ne.symm hab] using hb

/-- A two-set meeting {a,b} but avoiding a must contain b. -/
theorem forced_other (s t : State α) (a b : α) (ht : t.val = {a,b})
    (hi : (s.val ∩ t.val).Nonempty) (ha : a ∉ s.val) : b ∈ s.val := by
  obtain ⟨x,hx⟩ := hi
  have hxs := (Finset.mem_inter.mp hx).1
  have hxt : x = a ∨ x = b := by
    simpa [ht] using (Finset.mem_inter.mp hx).2
  rcases hxt with rfl | rfl
  · exact (ha hxs).elim
  · exact hxs

/-- Every pairwise-intersecting family of at least four distinct two-sets
has a common ground element. A family without a common point is a triangle. -/
theorem intersecting_family_center (F : Finset (State α)) (hF : 4 ≤ F.card)
    (hi : ∀ s ∈ F, ∀ t ∈ F, (s.val ∩ t.val).Nonempty) :
    ∃ a, ∀ s ∈ F, a ∈ s.val := by
  obtain ⟨s,hs,t,ht,hst⟩ := Finset.one_lt_card.mp (by omega : 1 < F.card)
  obtain ⟨a,ha⟩ := hi s hs t ht
  have has := (Finset.mem_inter.mp ha).1
  have hat := (Finset.mem_inter.mp ha).2
  obtain ⟨b,hab,hsb⟩ := state_pair_at s a has
  obtain ⟨c,hac,htc⟩ := state_pair_at t a hat
  have hbc : b ≠ c := by
    intro h
    apply hst
    apply Subtype.ext
    rw [hsb,htc,h]
  by_cases hall : ∀ u ∈ F, a ∈ u.val
  · exact ⟨a,hall⟩
  push_neg at hall
  obtain ⟨u,hu,hau⟩ := hall
  have hbu := forced_other u s a b hsb (hi u hu s hs) hau
  have hcu := forced_other u t a c htc (hi u hu t ht) hau
  have hubc := state_eq_pair u hbc hbu hcu
  have hsub : F ⊆ {s,t,u} := by
    intro v hv
    by_cases hav : a ∈ v.val
    · obtain ⟨x,hx⟩ := hi v hv u hu
      have hxv := (Finset.mem_inter.mp hx).1
      have hxu : x = b ∨ x = c := by
        simpa [hubc] using (Finset.mem_inter.mp hx).2
      rcases hxu with rfl | rfl
      · have hvs : v = s := by
          apply Subtype.ext
          rw [state_eq_pair v hab hav hxv,hsb]
        simp [hvs]
      · have hvt : v = t := by
          apply Subtype.ext
          rw [state_eq_pair v hac hav hxv,htc]
        simp [hvt]
    · have hbv := forced_other v s a b hsb (hi v hv s hs) hav
      have hcv := forced_other v t a c htc (hi v hv t ht) hav
      have hvu : v = u := by
        apply Subtype.ext
        rw [state_eq_pair v hbc hbv hcv,hubc]
      simp [hvu]
  have hcard := Finset.card_le_card hsub
  have hthree : ({s,t,u} : Finset (State α)).card ≤ 3 := Finset.card_le_three
  omega

def star (a : α) : Finset (State α) := Finset.univ.filter (fun s => a ∈ s.val)

@[simp] theorem mem_star (a : α) (s : State α) : s ∈ star a ↔ a ∈ s.val := by
  simp [star]

/-- The star has at least |α|-1 elements, witnessed by its distinct other ends. -/
theorem star_card_lower (a : α) : Fintype.card α - 1 ≤ (star a).card := by
  let N : Finset α := Finset.univ.erase a
  let e : N ↪ State α := {
    toFun := fun b => pairState a b.val (Ne.symm (Finset.mem_erase.mp b.property).1)
    inj' := by
      intro b c h
      apply Subtype.ext
      exact pairState_other_injective a b.val c.val _ _ h }
  have hsub : N.attach.map e ⊆ star a := by
    intro s hs
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hs
    simp [e,pairState]
  have hcard := Finset.card_le_card hsub
  simpa [N,Finset.card_erase_of_mem] using hcard

/-- A point is determined by membership in all pairs incident with it. -/
theorem determined_by_star (hα : 3 ≤ Fintype.card α) (a b : α)
    (h : ∀ s : State α, a ∈ s.val → b ∈ s.val) : b = a := by
  have hsmall : ({a,b} : Finset α).card < (Finset.univ : Finset α).card := by
    have htwo : ({a,b} : Finset α).card ≤ 2 := Finset.card_le_two
    simp only [Finset.card_univ]
    omega
  obtain ⟨c,hc,hcnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hsmall
  have hca : c ≠ a := by intro he; subst c; simp at hcnot
  have hcb : c ≠ b := by intro he; subst c; simp at hcnot
  have hb := h (pairState a c hca.symm) (by simp [pairState])
  have hba : b = a ∨ b = c := by simpa [pairState] using hb
  exact hba.resolve_right (Ne.symm hcb)

theorem intersection_preserved (σ : Equiv.Perm (State α))
    (hσ : ∀ a b, overlap (σ a) (σ b) = overlap a b)
    (a b : State α) (hi : (a.val ∩ b.val).Nonempty) :
    ((σ a).val ∩ (σ b).val).Nonempty := by
  have hc : ((σ a).val ∩ (σ b).val).card = (a.val ∩ b.val).card :=
    congrArg Fin.val (hσ a b)
  apply Finset.card_pos.mp
  rw [hc]
  exact Finset.card_pos.mpr hi

/-- Each image star has a common ground point; this follows from the
four-element clique lemma, not an assumed automorphism classification. -/
theorem image_star_center (hα : 5 ≤ Fintype.card α) (σ : Equiv.Perm (State α))
    (hσ : ∀ a b, overlap (σ a) (σ b) = overlap a b) (a : α) :
    ∃ b, ∀ s : State α, a ∈ s.val → b ∈ (σ s).val := by
  let F := (star a).map σ.toEmbedding
  have hF : 4 ≤ F.card := by
    have hc := star_card_lower a
    simp only [F,Finset.card_map]
    omega
  have hi : ∀ s ∈ F, ∀ t ∈ F, (s.val ∩ t.val).Nonempty := by
    intro s hs t ht
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hs
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp ht
    apply intersection_preserved σ hσ
    exact ⟨a,Finset.mem_inter.mpr ⟨(mem_star a u).mp hu,(mem_star a v).mp hv⟩⟩
  obtain ⟨b,hb⟩ := intersecting_family_center F hF hi
  refine ⟨b,?_⟩
  intro s hs
  apply hb (σ s)
  exact Finset.mem_map.mpr ⟨s,(mem_star a s).mpr hs,rfl⟩

/-- The ground-set permutation is recovered from image stars. -/
theorem overlap_preserving_induced (hα : 5 ≤ Fintype.card α)
    (σ : Equiv.Perm (State α))
    (hσ : ∀ a b, overlap (σ a) (σ b) = overlap a b) :
    ∃ g : Equiv.Perm α, statePerm g = σ := by
  choose f hf using (fun a => image_star_center hα σ hσ a)
  have hinv : ∀ a b, overlap (σ.symm a) (σ.symm b) = overlap a b := by
    intro a b
    simpa using (hσ (σ.symm a) (σ.symm b)).symm
  choose k hk using (fun a => image_star_center hα σ.symm hinv a)
  have hleft : Function.LeftInverse k f := by
    intro a
    apply determined_by_star (by omega : 3 ≤ Fintype.card α) a (k (f a))
    intro s hs
    have h := hk (f a) (σ s) (hf a s hs)
    simpa using h
  have hfinj := hleft.injective
  let g : Equiv.Perm α := Equiv.ofBijective f ⟨hfinj,Finite.surjective_of_injective hfinj⟩
  refine ⟨g,?_⟩
  apply Equiv.ext
  intro s
  obtain ⟨a,b,hab,hs⟩ := Finset.card_eq_two.mp s.property
  have hfa := hf a s (by simp [hs])
  have hfb := hf b s (by simp [hs])
  have hneq : f a ≠ f b := fun h => hab (hfinj h)
  have hp := state_eq_pair (σ s) hneq hfa hfb
  apply Subtype.ext
  calc
    (statePerm g s).val = {f a,f b} := by
      change s.val.map g.toEmbedding = _
      rw [hs, Finset.map_insert, Finset.map_singleton]
      rfl
    _ = (σ s).val := hp.symm

theorem statePerm_injective (hα : 3 ≤ Fintype.card α) :
    Function.Injective (statePerm : Equiv.Perm α → Equiv.Perm (State α)) := by
  intro g h he
  apply Equiv.ext
  intro a
  have hp : h.symm (g a) = a := by
    apply determined_by_star hα a (h.symm (g a))
    intro s hs
    have hm := (mem_statePerm g s a).mpr hs
    rw [he] at hm
    apply (mem_statePerm h s (h.symm (g a))).mp
    simpa using hm
  simpa using congrArg h hp

theorem overlap_preserving_uniquely_induced (hα : 5 ≤ Fintype.card α)
    (σ : Equiv.Perm (State α))
    (hσ : ∀ a b, overlap (σ a) (σ b) = overlap a b) :
    ∃! g : Equiv.Perm α, statePerm g = σ := by
  obtain ⟨g,hg⟩ := overlap_preserving_induced hα σ hσ
  refine ⟨g,hg,?_⟩
  intro h hh
  exact statePerm_injective (by omega : 3 ≤ Fintype.card α) (hh.trans hg.symm)

theorem pair_orbit_preserving_mem_group (hα : 5 ≤ Fintype.card α)
    (σ : Equiv.Perm (State α))
    (hσ : ∀ a b : State α, ∃ g ∈ group, g a = σ a ∧ g b = σ b) : σ ∈ group := by
  have ho : ∀ a b, overlap (σ a) (σ b) = overlap a b := by
    intro a b
    obtain ⟨g,⟨p,rfl⟩,ha,hb⟩ := hσ a b
    rw [← ha,← hb]
    exact overlap_statePerm p a b
  obtain ⟨g,hg⟩ := overlap_preserving_induced hα σ ho
  rw [← hg]
  exact statePerm_mem g

end Automorphisms

theorem johnson_two_closed (q : ℕ) (σ : Equiv.Perm (JState q))
    (hσ : ∀ a b, overlap (σ a) (σ b) = overlap a b) :
    ∃ g : Equiv.Perm (Ground q), statePerm g = σ := by
  apply overlap_preserving_induced (σ := σ) (hσ := hσ)
  simp only [Ground,Fintype.card_sum,Fintype.card_fin]
  omega

theorem johnson_pair_orbit_closed (q : ℕ) (σ : Equiv.Perm (JState q))
    (hσ : ∀ a b : JState q, ∃ g ∈ group, g a = σ a ∧ g b = σ b) : σ ∈ group := by
  apply pair_orbit_preserving_mem_group (σ := σ) (hσ := hσ)
  simp only [Ground,Fintype.card_sum,Fintype.card_fin]
  omega

end YoungMixtures.Johnson
