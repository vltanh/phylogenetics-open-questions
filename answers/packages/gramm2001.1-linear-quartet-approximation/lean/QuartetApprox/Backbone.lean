module
public import QuartetApprox.BlockSampling
public import QuartetApprox.Prediction
@[expose] public section
namespace QuartetApprox

def badPlacements (m : Nat) (A : Finset Nat) (data : Profile) (B t : Tree Nat) : Finset Nat :=
  (Finset.range m \ A).filter (fun x => predict data B x≠truePlace A x t)

def errorCoverage (A : Finset Nat) (tri : List Nat) : Finset Nat :=
  tri.toFinset.filter (fun x => tri.toFinset.erase x⊆A)

/-- Every incorrect position is charged to an actual erroneous three-leaf input. -/
theorem badPlacements_card_le (m : Nat) (A : Finset Nat) (t B : Tree Nat) (data : Profile)
    (valid : onLabels m t) (hp : prune (fun y => decide (y∈A)) t=some B) :
    (badPlacements m A data B t).card ≤
      ∑ tri∈erroneousTriples m data t, (errorCoverage A tri).card := by
  have hsub : badPlacements m A data B t⊆
      (erroneousTriples m data t).biUnion (errorCoverage A) := by
    intro x hx
    obtain ⟨hx,hwrong⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxm,hxA⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨tri,htri,hxt,hcover⟩ := wrong_prediction_error m A t B data valid hp x hxm hxA hwrong
    exact Finset.mem_biUnion.mpr ⟨tri,htri,Finset.mem_filter.mpr ⟨hxt,hcover⟩⟩
  exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le

namespace LeafBlocks
theorem erased_triple_count {xs : List Nat} {b q w : Nat} (P : LeafBlocks xs b q w)
    (unique : xs.Nodup) (hb : 2≤b) (s : Finset Nat) (hs : s.card=3)
    (x : Nat) (hx : x∈s) :
    q^2*(Finset.univ.filter (fun f : Fin b → Fin q => s.erase x⊆P.sample f)).card≤q^b := by
  have herase : (s.erase x).card=2 := by rw [Finset.card_erase_of_mem hx,hs]
  obtain ⟨u,v,huv,huvset⟩ := Finset.card_eq_two.mp herase
  have hset : Finset.univ.filter (fun f : Fin b → Fin q => s.erase x⊆P.sample f)=
      Finset.univ.filter (fun f => u∈P.sample f ∧ v∈P.sample f) := by
    ext f
    simp [huvset,Finset.insert_subset_iff,Finset.singleton_subset_iff]
  rw [hset]
  exact P.pair_selected_count unique hb u v huv

theorem coverage_average_bound {xs : List Nat} {b q w : Nat} (P : LeafBlocks xs b q w)
    (unique : xs.Nodup) (hb : 2≤b) (tri : List Nat)
    (htri : tri.Nodup) (length : tri.length=3) :
    q^2*(∑ f : Fin b → Fin q, (errorCoverage (P.sample f) tri).card)≤3*q^b := by
  have hcard : tri.toFinset.card=3 := by rw [List.toFinset_card_of_nodup htri,length]
  have hswap : (∑ f : Fin b → Fin q, (errorCoverage (P.sample f) tri).card)=
      ∑ x∈tri.toFinset, (Finset.univ.filter (fun f : Fin b → Fin q => tri.toFinset.erase x⊆P.sample f)).card := by
    simp only [errorCoverage,Finset.card_filter]
    rw [Finset.sum_comm]
  rw [hswap,Finset.mul_sum]
  calc
    _ ≤ ∑ _x∈tri.toFinset, q^b := Finset.sum_le_sum (fun x hx => P.erased_triple_count unique hb _ hcard x hx)
    _ = 3*q^b := by simp [hcard]

theorem bad_samples_bound {b q w : Nat} (m : Nat) (t : Tree Nat)
    (P : LeafBlocks (labels t) b q w) (valid : onLabels m t) (hb : 2≤b)
    (data : Profile) (B : (Fin b → Fin q) → Tree Nat)
    (hp : ∀ f, prune (fun x => decide (x∈P.sample f)) t=some (B f)) :
    q^2*(∑ f : Fin b → Fin q, (badPlacements m (P.sample f) data (B f) t).card)≤
      q^b*3*score 3 m data t := by
  have hu := nodup_onLabels m t valid
  calc
    _ ≤ q^2*(∑ f : Fin b → Fin q, ∑ tri∈erroneousTriples m data t,
        (errorCoverage (P.sample f) tri).card) :=
      Nat.mul_le_mul_left _ (Finset.sum_le_sum (fun f _ => badPlacements_card_le m _ t _ data valid (hp f)))
    _ = ∑ tri∈erroneousTriples m data t,
        q^2*(∑ f : Fin b → Fin q, (errorCoverage (P.sample f) tri).card) := by
      rw [Finset.sum_comm,Finset.mul_sum]
    _ ≤ ∑ _tri∈erroneousTriples m data t, 3*q^b := by
      apply Finset.sum_le_sum
      intro tri htri
      have hquery := ((mem_erroneousTriples m data t tri).mp htri).1
      have hs := (mem_choose 3 _ _).mp hquery
      exact P.coverage_average_bound hu hb tri (List.nodup_range.sublist hs.1) hs.2
    _ = q^b*3*score 3 m data t := by simp [erroneousTriples_card]; ring
end LeafBlocks

/-- Source lemma 2 on the original executable prediction rule. -/
theorem actual_good_backbone (m b : Nat) (hb : 2≤b) (hm : 2*b≤ m) (t : Tree Nat)
    (valid : onLabels m t) (data : Profile) :
    ∃ A ⊆ Finset.range m, A.card=b ∧ ∃ B : Tree Nat,
      prune (fun x => decide (x∈A)) t=some B ∧
      (∀ e∈edgeNames B, ((Finset.range m \ A).filter (fun x => truePlace A x t=e)).card
        ≤4*((m+b-1)/b)) ∧
      m^2*((Finset.range m \ A).filter (fun x => predict data B x≠truePlace A x t)).card
        ≤12*b^2*score 3 m data t := by
  classical
  have hbpos : 0<b := by omega
  have hlen : (labels t).length=m := by simpa using valid.length_eq
  let q := (labels t).length/b
  let P := balancedPartition (labels t) b hbpos
  have hq : 2≤q := by
    dsimp [q]
    rw [hlen]
    exact (Nat.le_div_iff_mul_le hbpos).mpr (by simpa [Nat.mul_comm] using hm)
  have hgeometry (f : Fin b → Fin q) := sampled_backbone_geometry m b hbpos t valid f
  let B (f : Fin b → Fin q) : Tree Nat := Classical.choose (hgeometry f).2.2
  have hB (f : Fin b → Fin q) := Classical.choose_spec (hgeometry f).2.2
  have hp (f : Fin b → Fin q) :
      prune (fun x => decide (x∈P.sample f)) t=some (B f) := (hB f).1
  have average := P.bad_samples_bound m t valid hb data B hp
  let samples : Finset (Fin b → Fin q) := Finset.univ
  have hcard : samples.card=q^b := by simp [samples]
  have hnonempty : samples.Nonempty := ⟨(fun _ => ⟨0,by omega⟩),Finset.mem_univ _⟩
  have half : m≤2*b*q := by
    have hdecomp := Nat.mod_add_div m b
    have hmod := Nat.mod_lt m hbpos
    have hmul : b≤b*q := Nat.le_mul_of_pos_right b (by omega)
    have hqeq : m/b=q := by dsimp [q]; rw [hlen]
    rw [hqeq] at hdecomp
    nlinarith
  have havg : q^2*(∑ f∈samples,(badPlacements m (P.sample f) data (B f) t).card)≤
      samples.card*3*score 3 m data t := by
    simpa [samples,hcard] using average
  obtain ⟨f,hf,hgood⟩ := repair_sample samples hnonempty
    (fun f => (badPlacements m (P.sample f) data (B f) t).card)
    (score 3 m data t) m b q half havg
  refine ⟨P.sample f,(hgeometry f).1,(hgeometry f).2.1,B f,(hB f).1,(hB f).2,?_⟩
  exact hgood

end QuartetApprox
