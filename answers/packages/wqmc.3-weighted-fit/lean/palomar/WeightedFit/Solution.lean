module
public import WeightedFit.Main
@[expose] public section
namespace WeightedFitChallenge
open WeightedFit
open scoped BigOperators

-- Same signatures, proved from the library. The Challenge is never imported.

theorem weightedFit_one_iff {Q : Type*} [finite : Fintype Q] [nonempty : Nonempty Q]
    (a b : Q → Fin 3) (u v : Q → ℝ)
    (hu : ∀ q, 0<u q) (hv : ∀ q, 0<v q) :
    weightedFit a b u v=1 ↔ ∀ q, a q=b q ∧ u q=v q := by
  exact WeightedFit.weightedFit_one_iff a b u v hu hv

theorem fibre_positive_iff (t : ℝ) :
    Positive (fibre t) ↔ -(1:ℝ)/29 < t ∧ t < (1:ℝ)/25 := by
  exact WeightedFit.fibre_positive_iff t

theorem fibre_profile (t : ℝ) (ht : -(1:ℝ)/29 < t ∧ t < (1:ℝ)/25)
    (q : Fin 15) : catWeight (fibre t) q = profile q := by
  exact WeightedFit.fibre_profile t ht q

theorem fibre_homothetic_iff (s t : ℝ) : Homothetic (fibre s) (fibre t) ↔ s=t := by
  exact WeightedFit.fibre_homothetic_iff s t

theorem fibre_fit_one (s t : ℝ)
    (hs : -(1:ℝ)/29 < s ∧ s < (1:ℝ)/25)
    (ht : -(1:ℝ)/29 < t ∧ t < (1:ℝ)/25)
    (a : Fin 15 → Fin 3) :
    weightedFit a a (catWeight (fibre s)) (catWeight (fibre t)) = 1 := by
  exact WeightedFit.fibre_fit_one s t hs ht a

theorem cat_rigid_unequal {l m : Six} (hl : Positive l) (hm : Positive m)
    (hne : l 4 ≠ l 5) (h : catSame l m) : Homothetic l m := by
  exact WeightedFit.cat_rigid_unequal hl hm hne h

theorem cat_rigid_left_unequal {l m : Six} (hl : Positive l) (hm : Positive m)
    (hne : l 0 ≠ l 1) (h : catSame l m) : Homothetic l m := by
  exact WeightedFit.cat_rigid_left_unequal hl hm hne h

theorem bal_rigid_unequal {l m : Six} (hl : Positive l) (hm : Positive m)
    (hne : l 4 ≠ l 5) (h : balSame l m) : Homothetic l m := by
  exact WeightedFit.bal_rigid_unequal hl hm hne h

theorem cat_rigid_matched {l m : Six} (hl : Positive l) (hm : Positive m)
    (hmat : catMatched l) (h : catSame l m) : Homothetic l m := by
  exact WeightedFit.cat_rigid_matched hl hm hmat h

theorem balanced_weights_iff {l m : Six} (hl : Positive l) (hm : Positive m) :
    (∀ q, balWeight l q=balWeight m q) ↔ Homothetic l m := by
  exact WeightedFit.balanced_weights_iff hl hm

theorem balanced_fit_one_iff {l m : Six} (hl : Positive l) (hm : Positive m)
    (a : Fin 15 → Fin 3) :
    weightedFit a a (balWeight l) (balWeight m)=1 ↔ Homothetic l m := by
  exact WeightedFit.balanced_fit_one_iff hl hm a

theorem seven_weights_iff {l m : Seven} (hl : PositiveSeven l) (hm : PositiveSeven m) :
    (∀ q, catSevenWeight l q=catSevenWeight m q) ↔ HomotheticSeven l m := by
  exact WeightedFit.seven_weights_iff hl hm

theorem seven_fit_one_iff {l m : Seven} (hl : PositiveSeven l) (hm : PositiveSeven m)
    (a : Fin 35 → Fin 3) :
    weightedFit a a (catSevenWeight l) (catSevenWeight m)=1 ↔ HomotheticSeven l m := by
  exact WeightedFit.seven_fit_one_iff hl hm a

theorem internal_attachment_recover
    (a b t a' b' t' K₁ K₂ : ℝ)
    (ha : 0<a) (hb : 0<b) (ht : 0<t)
    (ha' : 0<a') (hb' : 0<b') (ht' : 0<t')
    (hK₁ : 0<K₁) (hK₂ : 0<K₂)
    (hsum : a+b=a'+b')
    (h₁ : localQuartetWeight a (K₁+t+b)=localQuartetWeight a' (K₁+t'+b'))
    (h₂ : localQuartetWeight b (K₂+t+a)=localQuartetWeight b' (K₂+t'+a')) :
    a=a' ∧ b=b' ∧ t=t' := by
  exact WeightedFit.internal_attachment_recover a b t a' b' t' K₁ K₂ ha hb ht ha' hb' ht' hK₁ hK₂ hsum h₁ h₂

theorem pendant_attachment_recover
    (a b t a' b' t' K : ℝ)
    (hden : K+a+t+2*b≠0) (hden' : K+a'+t'+2*b'≠0)
    (hsum : a+b=a'+b') (htip : b+t=b'+t')
    (hw : localQuartetWeight b (K+a+t)=localQuartetWeight b' (K+a'+t')) :
    a=a' ∧ b=b' ∧ t=t' := by
  exact WeightedFit.pendant_attachment_recover a b t a' b' t' K hden hden' hsum htip hw

end WeightedFitChallenge
