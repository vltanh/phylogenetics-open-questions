import ChordalLassos.Defs

namespace ChordalLassos

universe u v
variable {X : Type u} {I : Type v} [DecidableEq X]

lemma fin3_two_others (i : Fin 3) :
    ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  fin_cases i <;> decide

lemma fin3_avoid (i j : Fin 3) : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
  fin_cases i <;> fin_cases j <;> decide

lemma fin3_exhaust (a b c r : Fin 3) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : r = a ∨ r = b ∨ r = c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases r <;> simp_all

lemma active_mono {branch : I → X → Fin 3} {S R : Finset X} {v : I}
    (hsub : R ⊆ S) (h : Active branch R v) : Active branch S v := by
  intro i
  obtain ⟨a, ha, hi⟩ := h i
  exact ⟨a, hsub ha, hi⟩

lemma active_three_le {branch : I → X → Fin 3} {S : Finset X} {v : I}
    (h : Active branch S v) : 3 ≤ S.card := by
  obtain ⟨a, ha, h0⟩ := h 0
  obtain ⟨b, hb, h1⟩ := h 1
  obtain ⟨c, hc, h2⟩ := h 2
  have hab : a ≠ b := by
    intro e; subst b
    exact (by decide : (0 : Fin 3) ≠ 1) (h0.symm.trans h1)
  have hac : a ≠ c := by
    intro e; subst c
    exact (by decide : (0 : Fin 3) ≠ 2) (h0.symm.trans h2)
  have hbc : b ≠ c := by
    intro e; subst c
    exact (by decide : (1 : Fin 3) ≠ 2) (h1.symm.trans h2)
  have hs : ({a, b, c} : Finset X) ⊆ S := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
  have hcard := Finset.card_le_card hs
  simpa [hab, hac, hbc, Ne.symm hab, Ne.symm hac, Ne.symm hbc] using hcard

lemma singleton_not_active_erase {branch : I → X → Fin 3} {S : Finset X}
    {v : I} {x : X} (h : SingletonBranch branch S v x) :
    ¬ Active branch (S.erase x) v := by
  intro hv
  obtain ⟨a, ha, hax⟩ := hv (branch v x)
  exact (Finset.mem_erase.mp ha).1 (h a (Finset.mem_erase.mp ha).2 hax)

lemma lost_is_singleton {branch : I → X → Fin 3} {S : Finset X}
    {v : I} {x : X} (hv : Active branch S v)
    (hlost : ¬ Active branch (S.erase x) v) : SingletonBranch branch S v x := by
  classical
  obtain ⟨i, hi⟩ := not_forall.mp hlost
  obtain ⟨a, ha, hai⟩ := hv i
  have hax : a = x := by
    by_contra hne
    exact hi ⟨a, Finset.mem_erase.mpr ⟨hne, ha⟩, hai⟩
  subst a
  intro b hb hbx
  by_contra hne
  exact hi ⟨b, Finset.mem_erase.mpr ⟨hne, hb⟩, hbx.trans hai⟩

lemma parent_pair (B : BinaryBranchSystem X I) (G : CordGraph X)
    {S : Finset X} {v : I} {x : X} (hc : Covers B G S)
    (hv : Active B.branch S v) (hs : SingletonBranch B.branch S v x) :
    ∃ y ∈ S, ∃ z ∈ S, G.edge x y ∧ G.edge x z ∧
      B.branch v x ≠ B.branch v y ∧ B.branch v x ≠ B.branch v z ∧
      B.branch v y ≠ B.branch v z := by
  obtain ⟨j, k, hij, hik, hjk⟩ := fin3_two_others (B.branch v x)
  obtain ⟨a, ha, y, hy, hax, hyj, hxy⟩ := hc v hv _ j hij
  have hax' := hs a ha hax
  subst a
  obtain ⟨b, hb, z, hz, hbx, hzk, hxz⟩ := hc v hv _ k hik
  have hbx' := hs b hb hbx
  subst b
  refine ⟨y, hy, z, hz, hxy, hxz, ?_, ?_, ?_⟩
  · simpa [hyj] using hij
  · simpa [hzk] using hik
  · simpa [hyj, hzk] using hjk

lemma triangle_at_singleton (B : BinaryBranchSystem X I) (G : CordGraph X)
    {S : Finset X} {v : I} {x : X} (hx : x ∈ S)
    (hc : Covers B G S) (hv : Active B.branch S v)
    (hs : SingletonBranch B.branch S v x) (hsi : SimplicialOn G S x) :
    TriangleAt B G S v := by
  obtain ⟨y, hy, z, hz, hxy, hxz, cxy, cxz, cyz⟩ := parent_pair B G hc hv hs
  have hyz : y ≠ z := fun h => cyz (congrArg (B.branch v) h)
  exact ⟨x, hx, y, hy, z, hz, hxy, hxz, hsi y hy z hz hyz hxy hxz,
    cxy, cxz, cyz⟩

/-- The key transport lemma.  The new neighbor lies in x's branch at u. -/
lemma replacement_neighbor (B : BinaryBranchSystem X I) (G : CordGraph X)
    {S : Finset X} {v u : I} {x : X} (hx : x ∈ S)
    (hc : Covers B G S) (hv : Active B.branch S v)
    (hs : SingletonBranch B.branch S v x) (hu : Active B.branch (S.erase x) u) :
    ∃ z ∈ S.erase x, G.edge x z ∧ B.branch u z = B.branch u x := by
  have huv : u ≠ v := by
    intro h; subst u
    exact singleton_not_active_erase hs hu
  obtain ⟨i, j, hcompat⟩ := B.compatible u v huv
  have hi : i = B.branch u x := by
    by_contra hne
    have hxj : B.branch v x = j := (hcompat x).resolve_left (Ne.symm hne)
    obtain ⟨k, _, hik, _, _⟩ := fin3_two_others i
    obtain ⟨a, ha, hak⟩ := hu k
    have hav : B.branch v a ≠ j := by
      intro haj
      exact (Finset.mem_erase.mp ha).1
        (hs a (Finset.mem_erase.mp ha).2 (haj.trans hxj.symm))
    have hau : B.branch u a = i := (hcompat a).resolve_right hav
    exact hik (hau.symm.trans hak)
  obtain ⟨p, hpx, hpj⟩ := fin3_avoid (B.branch v x) j
  obtain ⟨a, ha, z, hz, hax, hzp, hxz⟩ := hc v hv _ p (Ne.symm hpx)
  have hax' := hs a ha hax
  subst a
  have hzx : z ≠ x := by
    intro h; subst z
    exact hpx hzp.symm
  have hzj : B.branch v z ≠ j := by
    intro h
    exact hpj (hzp.symm.trans h)
  exact ⟨z, Finset.mem_erase.mpr ⟨hzx, hz⟩, hxz,
    ((hcompat z).resolve_right hzj).trans hi⟩

/-- Covers survive deletion of a simplicial observed taxon. -/
theorem cover_erase (B : BinaryBranchSystem X I) (G : CordGraph X)
    {S : Finset X} {v : I} {x : X} (hx : x ∈ S)
    (hc : Covers B G S) (hv : Active B.branch S v)
    (hs : SingletonBranch B.branch S v x) (hsi : SimplicialOn G S x) :
    Covers B G (S.erase x) := by
  intro u hu i j hij
  obtain ⟨z, hz, hxz, hzu⟩ := replacement_neighbor B G hx hc hv hs hu
  have hzS := (Finset.mem_erase.mp hz).2
  obtain ⟨a, ha, b, hb, hai, hbj, hab⟩ :=
    hc u (active_mono (Finset.erase_subset x S) hu) i j hij
  by_cases hax : a = x
  · subst a
    have hbx : b ≠ x := by
      intro h; subst b
      exact hij (hai.symm.trans hbj)
    have hzb : z ≠ b := by
      intro h; subst b
      exact hij (hai.symm.trans (hzu.symm.trans hbj))
    exact ⟨z, hz, b, Finset.mem_erase.mpr ⟨hbx, hb⟩,
      hzu.trans hai, hbj, hsi z hzS b hb hzb hxz hab⟩
  · by_cases hbx : b = x
    · subst b
      have haz : a ≠ z := by
        intro h; subst a
        exact hij (hai.symm.trans (hzu.trans hbj))
      exact ⟨a, Finset.mem_erase.mpr ⟨hax, ha⟩, z, hz, hai,
        hzu.trans hbj, hsi a ha z hzS haz (G.symm hab) hxz⟩
    · exact ⟨a, Finset.mem_erase.mpr ⟨hax, ha⟩,
        b, Finset.mem_erase.mpr ⟨hbx, hb⟩, hai, hbj, hab⟩

lemma triangle_mono (B : BinaryBranchSystem X I) (G : CordGraph X)
    {S R : Finset X} {v : I} (hsub : R ⊆ S) (ht : TriangleAt B G R v) :
    TriangleAt B G S v := by
  obtain ⟨a, ha, b, hb, c, hc, h⟩ := ht
  exact ⟨a, hsub ha, b, hsub hb, c, hsub hc, h⟩

lemma chordal_mono (G : CordGraph X) {S R : Finset X}
    (hsub : R ⊆ S) (h : ChordalOn G S) : ChordalOn G R := by
  intro A hA hne
  exact h A (Finset.Subset.trans hA hsub) hne

/-- All-size chordal cover theorem; no metric or lasso implication is assumed. -/
theorem chordal_cover_triplet (B : BinaryBranchSystem X I) (G : CordGraph X)
    (S : Finset X) (hch : ChordalOn G S) (hc : Covers B G S) :
    TripletCover B G S := by
  classical
  have aux : ∀ n : ℕ, ∀ S : Finset X, S.card = n →
      ChordalOn G S → Covers B G S → TripletCover B G S := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro S hn hch hc u hu
      have hsize := active_three_le hu
      obtain ⟨a, ha, _⟩ := hu 0
      obtain ⟨x, hx, hsi⟩ := hch S (by intro q hq; exact hq) ⟨a, ha⟩
      obtain ⟨v, hv, hs⟩ := B.parent_exists S x hx hsize
      have hc' := cover_erase B G hx hc hv hs hsi
      have hch' := chordal_mono G (Finset.erase_subset x S) hch
      have hlt : (S.erase x).card < n := by
        rw [Finset.card_erase_of_mem hx]
        omega
      by_cases hu' : Active B.branch (S.erase x) u
      · exact triangle_mono B G (Finset.erase_subset x S)
          (ih (S.erase x).card hlt (S.erase x) rfl hch' hc' u hu')
      · exact triangle_at_singleton B G hx hc hu (lost_is_singleton hu hu') hsi
  exact aux S.card S rfl hch hc

theorem triplet_implies_cover (B : BinaryBranchSystem X I) (G : CordGraph X)
    (S : Finset X) (ht : TripletCover B G S) : Covers B G S := by
  intro v hv i j hij
  obtain ⟨a, ha, b, hb, c, hc, eab, eac, ebc, cab, cac, cbc⟩ := ht v hv
  rcases fin3_exhaust (B.branch v a) (B.branch v b) (B.branch v c) i cab cac cbc
      with hi | hi | hi
  all_goals
    rcases fin3_exhaust (B.branch v a) (B.branch v b) (B.branch v c) j cab cac cbc
      with hj | hj | hj
  all_goals first
    | exact False.elim (hij (hi.trans hj.symm))
    | exact ⟨a, ha, b, hb, hi.symm, hj.symm, eab⟩
    | exact ⟨a, ha, c, hc, hi.symm, hj.symm, eac⟩
    | exact ⟨b, hb, a, ha, hi.symm, hj.symm, G.symm eab⟩
    | exact ⟨b, hb, c, hc, hi.symm, hj.symm, ebc⟩
    | exact ⟨c, hc, a, ha, hi.symm, hj.symm, G.symm eac⟩
    | exact ⟨c, hc, b, hb, hi.symm, hj.symm, G.symm ebc⟩

theorem chordal_cover_iff_triplet (B : BinaryBranchSystem X I) (G : CordGraph X)
    (S : Finset X) (hch : ChordalOn G S) :
    Covers B G S ↔ TripletCover B G S :=
  ⟨chordal_cover_triplet B G S hch, triplet_implies_cover B G S⟩

end ChordalLassos
