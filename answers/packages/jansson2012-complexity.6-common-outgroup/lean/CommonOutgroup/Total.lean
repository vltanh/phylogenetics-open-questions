module

public import CommonOutgroup.Classes
public import CommonOutgroup.Common
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
namespace CommonOutgroup

noncomputable section

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {H B : Hierarchy V}
    {S K : Finset (Taxon V)} {n : ℕ} {x : Taxon V} {R : Finset (Triple V)}

theorem sum_classes (hh : IsTree H) (S : Finset (Taxon V)) (f : Taxon V → ℕ) :
    ∑ x ∈ S, f x = ∑ K ∈ S.image (relatives H S), ∑ x ∈ K, f x := by
  let J := S.image (relatives H S)
  have hd : (J : Set (Finset (Taxon V))).PairwiseDisjoint id := by
    intro K hK U hU hne
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hK
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hU
    exact disjoint_left.mpr fun _ hx' hy' =>
      hne ((class_equal hh hx hx').symm.trans (class_equal hh hy hy'))
  have he : J.biUnion id = S := by
    ext x
    constructor
    · intro h
      obtain ⟨K,hK,hx⟩ := mem_biUnion.mp h
      obtain ⟨_,_,rfl⟩ := mem_image.mp hK
      exact class_subset _ _ _ hx
    · intro hx
      exact mem_biUnion.mpr ⟨_,mem_image.mpr ⟨x,hx,rfl⟩,in_class H hx⟩
  exact (congrArg (fun A => ∑ x ∈ A, f x) he.symm).trans (sum_biUnion hd)

theorem largest_class (hb : IsTree B)
    (hK : K ⊆ S) (hk : K.Nonempty) (hB : ∀ x ∈ K, relatives B S x ⊆ K) :
    ∃ m t, m + t = K.card ∧
      ∑ x ∈ K, localWeight S.card (relatives B S x).card ≤
        m * localWeight S.card m + t * localWeight S.card t := by
  obtain ⟨x,hx,hmax⟩ := exists_max_image K (fun x => (relatives B S x).card) hk
  let M := relatives B S x
  let T := K \ M
  have hm : M ⊆ K := hB x hx
  have he : M.card + T.card = K.card :=
    (add_comm _ _).trans (card_sdiff_add_card_eq_card hm)
  let f (y : Taxon V) := localWeight S.card (relatives B S y).card
  have hu (y : Taxon V) (hy : y ∈ T) : f y ≤ localWeight S.card T.card := by
    obtain ⟨hy',hym⟩ := mem_sdiff.mp hy
    have hyK := hK hy'
    have hyt : relatives B S y ⊆ T := by
      intro z hz
      refine mem_sdiff.mpr ⟨hB y hy' hz,?_⟩
      intro h
      have e : relatives B S y = M :=
        (class_equal hb hyK hz).symm.trans (class_equal hb (hK hx) h)
      exact hym (e ▸ in_class B hyK)
    have hp : (relatives B S y).card ≤ M.card := hmax y hy'
    have hs := card_le_card hK
    exact push_weight (card_pos.mpr ⟨y,in_class B hyK⟩) (card_le_card hyt) (by omega)
  have hv : ∑ y ∈ M, f y = M.card * localWeight S.card M.card := by
    have hw : ∀ y ∈ M, f y = localWeight S.card M.card := by
      intro y hy
      unfold f
      rw [class_equal hb (hK hx) hy]
    rw [sum_congr rfl hw, sum_const, smul_eq_mul]
  refine ⟨M.card,T.card,he,?_⟩
  rw [← sum_sdiff (f := f) hm,hv,add_comm]
  exact Nat.add_le_add_left (sum_le_card_nsmul T f _ hu) _

theorem local_comparison (hb : AhoTree R B) (hh : IsTree H) (hf : R ⊆ shown H)
    (hs : S ∈ B) (hn : S.card ≤ n) (hx : x ∈ S) :
    let K := relatives H S x
    baseWeight n * (∑ y ∈ K, localWeight S.card (relatives B S y).card) ≤
      (baseWeight n + surplus n) * (∑ y ∈ K, localWeight S.card (relatives H S y).card) := by
  let K := relatives H S x
  have hk : K ⊂ S := proper_class hh (hb.1.2.1 _ hs) x
  have hB (y : Taxon V) (hy : y ∈ K) : relatives B S y ⊆ K :=
    (class_refinement hb hh hf hs (hk.1 hy)).trans (class_nested hh hy)
  obtain ⟨m,t,he,hm⟩ := largest_class hb.1 hk.1 ⟨x,in_class H hx⟩ hB
  have heq : ∀ y ∈ K, localWeight S.card (relatives H S y).card =
      localWeight S.card K.card := by
    intro y hy
    rw [class_equal hh hx hy]
  dsimp only
  rw [sum_congr rfl heq,sum_const,smul_eq_mul]
  exact (Nat.mul_le_mul_left _ hm).trans (split_bound he (card_lt_card hk) hn)

theorem node_comparison (hb : AhoTree R B) (hh : IsTree H) (hf : R ⊆ shown H)
    (hs : S ∈ B) (hn : S.card ≤ n) :
    baseWeight n * (atNode B S).card ≤
      (baseWeight n + surplus n) * (atNode H S).card := by
  rw [node_card,node_card,sum_classes hh S,sum_classes hh S
    (fun x => localWeight S.card (relatives H S x).card),mul_sum,mul_sum]
  apply sum_le_sum
  intro K hK
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hK
  exact local_comparison hb hh hf hs hn hx

theorem total_bound (hb : AhoTree R B) (hh : IsTree H) (hf : R ⊆ shown H) :
    let v := Fintype.card (Taxon V)
    baseWeight v * (shown B).card ≤ (baseWeight v + surplus v) * (shown H).card := by
  dsimp only
  have hsub : B.biUnion (atNode H) ⊆ shown H := by
    intro t ht
    obtain ⟨S,_,h⟩ := mem_biUnion.mp ht
    exact node_sound _ _ h
  refine le_trans ?_ (Nat.mul_le_mul_left _ (card_le_card hsub))
  rw [← cover_shown hb.1,card_biUnion (node_disjoint hb.1 (fun _ _ _ _ => Subset.refl _)),
    card_biUnion (node_disjoint hb.1 (fun _ hs _ hx => class_refinement hb hh hf hs hx)),
    mul_sum,mul_sum]
  exact sum_le_sum fun _ hs => node_comparison hb hh hf hs (card_le_univ _)

theorem run_total (hh : IsTree H) (hf : R ⊆ shown H) :
    let v := Fintype.card (Taxon V)
    baseWeight v * score (runBUILD R) ≤ (baseWeight v + surplus v) * score H := by
  have h := total_bound (run_aho hh hf) hh hf
  dsimp only at *
  rw [shown_twice,shown_twice,mul_left_comm,mul_left_comm _ 2] at h
  exact Nat.le_of_mul_le_mul_left h (by decide)

end

end CommonOutgroup
