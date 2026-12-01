module
public import PendantKernel.TreeMaps
@[expose] public section
namespace PendantKernel

theorem triple_inter_pair (a b c : Nat) (nd : [a,b,c].Nodup) (C : Finset Nat) :
    ({a,b,c} : Finset Nat) ∩ C = {a,b} ↔ a ∈ C ∧ b ∈ C ∧ c ∉ C := by
  have neq : a ≠ b ∧ a ≠ c ∧ b ≠ c := by simpa [and_assoc] using nd
  constructor
  · intro h
    have aC : a ∈ C := (Finset.mem_inter.mp (show a ∈ ({a,b,c} : Finset Nat) ∩ C by rw [h]; simp)).2
    have bC : b ∈ C := (Finset.mem_inter.mp (show b ∈ ({a,b,c} : Finset Nat) ∩ C by rw [h]; simp)).2
    refine ⟨aC,bC,?_⟩
    intro hc
    have : c ∈ ({a,b} : Finset Nat) := h ▸ Finset.mem_inter.mpr ⟨by simp,hc⟩
    simpa [Ne.symm neq.2.1,Ne.symm neq.2.2] using this
  · rintro ⟨ha,hb,hc⟩
    ext x
    simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
    aesop

theorem close_eq_side (T : Tree) (a b c : Nat) (nd : [a,b,c].Nodup) :
    close T a b c = side {a,b,c} {a,b} T := by
  apply Bool.eq_iff_iff.mpr
  simp only [close,side_any,List.any_eq_true,decide_eq_true_iff,triple_inter_pair a b c nd]

theorem close_restrict (keep : Nat → Bool) (T R : Tree) (hR : restrict keep T = some R)
    (a b c : Nat) (nd : [a,b,c].Nodup)
    (hk : ∀ x ∈ ({a,b,c} : Finset Nat), keep x = true) : close T a b c = close R a b c := by
  rw [close_eq_side T a b c nd,close_eq_side R a b c nd]
  have h := side_restrict {a,b,c} {a,b} (by simp) keep hk T
  rw [hR] at h
  exact h.symm

theorem certificate_restrict (V W M : Finset Nat) (Q : Table) (R : Tree)
    (wf : wellFormed V Q) (good : Certified V M Q R) (Wsub : W ⊆ V)
    (outside : ∃ o ∈ W, o ∉ M) (many : 2 ≤ (W ∩ M).card) :
    ∃ R', Certified W (W ∩ M) Q R' := by
  classical
  rcases good with ⟨properM,sizeM,validR,inside,trip,pair,uniform⟩
  have nonempty : (W ∩ M).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨R',hR',validR'⟩ := restrict_valid M (W ∩ M) R validR Finset.inter_subset_right nonempty
  have outsub : W\(W ∩ M) ⊆ V\M := by
    intro o ho
    obtain ⟨hoW,hno⟩ := Finset.mem_sdiff.mp ho
    refine Finset.mem_sdiff.mpr ⟨Wsub hoW,?_⟩
    intro hoM
    exact hno (Finset.mem_inter.mpr ⟨hoW,hoM⟩)
  refine ⟨R',?_,many,validR',?_,?_,?_,?_⟩
  · apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨Finset.inter_subset_left,?_⟩
    intro heq
    obtain ⟨o,hoW,hoM⟩ := outside
    have hi : o ∈ W ∩ M := by rw [heq]; exact hoW
    exact hoM (Finset.mem_inter.mp hi).2
  · intro q hq
    obtain ⟨qsub,qcard⟩ := Finset.mem_powersetCard.mp hq
    have qM : q ⊆ M := qsub.trans Finset.inter_subset_right
    have qV : q ⊆ V := qM.trans properM.le
    have w := wf q (Finset.mem_powersetCard.mpr ⟨qV,qcard⟩)
    have hs : (Q q).Nonempty := Finset.card_pos.mp (by rw [w.2]; omega)
    have hc : (q\Q q).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_sdiff_of_subset w.1,qcard,w.2]; omega)
    have eqApart := apart_restrict q (Q q) hs hc (fun x => decide (x ∈ W ∩ M))
      (fun x hx => by simpa using qsub hx) R R' hR'
    rw [← eqApart]
    exact inside q (Finset.mem_powersetCard.mpr ⟨qM,qcard⟩)
  · intro a ha b hb c hc nd o ho
    have heq := close_restrict (fun x => decide (x ∈ W ∩ M)) R R' hR' a b c nd
      (by intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
          · simpa using ha
          · rcases Finset.mem_insert.mp hx with rfl | hx
            · simpa using hb
            · have heq : x = c := Finset.mem_singleton.mp hx
              simpa only [heq,decide_eq_true_iff] using hc)
    rw [← heq]
    exact trip a (Finset.mem_inter.mp ha).2 b (Finset.mem_inter.mp hb).2
      c (Finset.mem_inter.mp hc).2 nd o (outsub ho)
  · intro a ha b hb hab x hx y hy hxy
    exact pair a (Finset.mem_inter.mp ha).2 b (Finset.mem_inter.mp hb).2 hab
      x (outsub hx) y (outsub hy) hxy
  · intro a ha b hb x hx y hy z hz nd
    exact uniform a (Finset.mem_inter.mp ha).2 b (Finset.mem_inter.mp hb).2
      x (outsub hx) y (outsub hy) z (outsub hz) nd

end PendantKernel
