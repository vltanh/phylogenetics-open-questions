module
public import PendantKernel.TreeMaps
@[expose] public section
namespace PendantKernel

theorem selector_tree (V : Finset Nat) (Q : Table) (groups : Finset (Finset Nat))
    (wf : wellFormed V Q) (good : partition V Q groups) (T : Tree) (validT : valid V T)
    (W : Finset Nat) (hW : W ∈ transversals V (project groups) (groups.image rep))
    (nonempty : (groups.image rep).Nonempty) :
    ∃ U, valid (groups.image rep) U ∧ ∀ q ∈ W.powersetCard 4,
      apart U (q.image (project groups)) (Q (q.image (project groups))) = apart T q (Q q) := by
  classical
  obtain ⟨Wsub,Wim,Winj⟩ := (mem_transversals V (project groups) (groups.image rep) W).mp hW
  have Wnonempty : W.Nonempty := by
    by_contra h
    have he : W = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    rw [he,Finset.image_empty] at Wim
    exact nonempty.ne_empty Wim.symm
  obtain ⟨R,hR,validR⟩ := restrict_valid V W T validT Wsub Wnonempty
  let U := relabel (project groups) R
  have validU : valid (groups.image rep) U := by
    have h := relabel_valid W R validR (project groups) Winj
    rwa [Wim] at h
  refine ⟨U,validU,?_⟩
  intro q hq
  obtain ⟨qW,qcard⟩ := Finset.mem_powersetCard.mp hq
  have qV : q ⊆ V := qW.trans Wsub
  have hqV : q ∈ V.powersetCard 4 := Finset.mem_powersetCard.mpr ⟨qV,qcard⟩
  have injq : Set.InjOn (project groups) q := fun x hx y hy h => Winj (qW hx) (qW hy) h
  have w := wf q hqV
  rw [← projected_preference V Q groups wf good U q hqV injq]
  change apart (relabel (project groups) R) (q.image (project groups))
    ((Q q).image (project groups)) = apart T q (Q q)
  rw [apart_relabel W R (project groups) Winj (by rw [validR.2]) q (Q q) qW w.1]
  have hs : (Q q).Nonempty := Finset.card_pos.mp (by rw [w.2]; omega)
  have hc : (q\Q q).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_sdiff_of_subset w.1,qcard,w.2]; omega)
  exact (apart_restrict q (Q q) hs hc (fun x => decide (x ∈ W))
    (fun x hx => by simpa using qW hx) T R hR).symm

theorem sum_image_quartets (W : Finset Nat) (f : Nat → Nat) (inj : Set.InjOn f W)
    (F : Finset Nat → Nat) :
    (∑ q ∈ W.powersetCard 4, F (q.image f)) = ∑ S ∈ (W.image f).powersetCard 4, F S := by
  classical
  apply Finset.sum_bij (fun q _ => q.image f)
  · intro q hq
    obtain ⟨qsub,qcard⟩ := Finset.mem_powersetCard.mp hq
    refine Finset.mem_powersetCard.mpr ⟨Finset.image_subset_image qsub,?_⟩
    rw [Finset.card_image_of_injOn (fun x hx y hy h => inj (qsub hx) (qsub hy) h),qcard]
  · intro q hq r hr heq
    exact image_injective_in W q r f inj (Finset.mem_powersetCard.mp hq).1
      (Finset.mem_powersetCard.mp hr).1 heq
  · intro S hS
    obtain ⟨Ssub,Scard⟩ := Finset.mem_powersetCard.mp hS
    let q := W.filter (fun x => f x ∈ S)
    have qsub : q ⊆ W := Finset.filter_subset _ _
    have qim : q.image f = S := by
      ext y
      constructor
      · intro hy
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
        exact (Finset.mem_filter.mp hx).2
      · intro hy
        obtain ⟨x,hx,hfx⟩ := Finset.mem_image.mp (Ssub hy)
        exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,by simpa only [hfx] using hy⟩,hfx⟩
    have qcard : q.card = 4 := by
      have hc := Finset.card_image_of_injOn (fun x hx y hy h => inj (qsub hx) (qsub hy) h)
      rw [qim,Scard] at hc
      exact hc.symm
    exact ⟨q,Finset.mem_powersetCard.mpr ⟨qsub,qcard⟩,qim⟩
  · intro q hq
    rfl

def fibreWeight (V : Finset Nat) (f : Nat → Nat) (S : Finset Nat) : Nat :=
  ∏ r ∈ S, (V.filter (fun x => f x = r)).card

def quartetError (Q : Table) (T : Tree) (q : Finset Nat) : Nat :=
  if apart T q (Q q) then 0 else 1

def observedCost (V : Finset Nat) (f : Nat → Nat) (Q : Table) (T : Tree) (W : Finset Nat) : Nat :=
  ∑ q ∈ W.powersetCard 4, fibreWeight V f (q.image f)*quartetError Q T q

theorem selector_cost_lower (V : Finset Nat) (Q : Table) (groups : Finset (Finset Nat))
    (wf : wellFormed V Q) (good : partition V Q groups) (T : Tree) (validT : valid V T)
    (W : Finset Nat) (hW : W ∈ transversals V (project groups) (groups.image rep))
    (nonempty : (groups.image rep).Nonempty) :
    optimum (groups.image rep) Q (mass groups) ≤ observedCost V (project groups) Q T W := by
  classical
  obtain ⟨U,validU,preserves⟩ := selector_tree V Q groups wf good T validT W hW nonempty
  obtain ⟨Wsub,Wim,Winj⟩ := (mem_transversals V (project groups) (groups.image rep) W).mp hW
  apply (optimum_le_score (groups.image rep) Q (mass groups) U validU).trans_eq
  calc
    score (groups.image rep) Q U (mass groups) =
        ∑ S ∈ (groups.image rep).powersetCard 4,
          fibreWeight V (project groups) S*quartetError Q U S := by
      unfold score fibreWeight quartetError
      apply Finset.sum_congr rfl
      intro S hS
      have coeff : (∏ r ∈ S, (V.filter (fun x => project groups x = r)).card) =
          ∏ r ∈ S, mass groups r := by
        apply Finset.prod_congr rfl
        intro r hr
        exact projected_fibre_mass V Q groups good r ((Finset.mem_powersetCard.mp hS).1 hr)
      rw [coeff]
      split <;> simp
    _ = ∑ q ∈ W.powersetCard 4,
        fibreWeight V (project groups) (q.image (project groups))*
          quartetError Q U (q.image (project groups)) := by
      rw [← Wim]
      exact (sum_image_quartets W (project groups) Winj _).symm
    _ = observedCost V (project groups) Q T W := by
      apply Finset.sum_congr rfl
      intro q hq
      simp only [quartetError,preserves q hq]

end PendantKernel
