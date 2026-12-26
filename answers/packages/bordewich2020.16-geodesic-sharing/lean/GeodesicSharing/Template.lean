module
public import GeodesicSharing.Move
@[expose] public noncomputable section
namespace GeodesicSharing
open scoped NNReal ENNReal Classical
open Finset

variable {x y : V} {X W : Finset V} {d : Dist} {E : Finset Pair} {G H : Network}

abbrev Params := (V → Point) × (Edge → ℝ≥0)

def models (X : Finset V) (d : Dist) (E : Finset Pair) (H : Network) : Set Params :=
  Set.Icc 0 ((fun _ _ => diam X d),fun _ => diam X d) ∩
  {p | Safe p.1 p.2 H ∧ (∀ x ∈ terminals E, p.1 x = place X d x) ∧
    ∀ q ∈ E, ∃ T ∈ H.powerset, Trace q.1 q.2 T ∧ bill p.2 T ≤ d q.1 q.2}

theorem continuous_bill (H : Network) : Continuous (fun p : Params => bill p.2 H) :=
  continuous_finsetSum H fun e _ => (continuous_apply e).comp continuous_snd

theorem compact_models : IsCompact (models X d E H) := by
  apply isCompact_Icc.inter_right
  apply IsClosed.and
  · simp only [Safe,Close,Set.ofPred_forall]
    refine isClosed_iInter fun e => isClosed_iInter fun _ => isClosed_iInter fun i => ?_
    apply IsClosed.and <;> apply isClosed_le <;> fun_prop
  apply IsClosed.and
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun _ =>
      isClosed_eq ((continuous_apply x).comp continuous_fst) continuous_const
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun q => isClosed_iInter fun _ => ?_
  let B := H.powerset.filter (Trace q.1 q.2)
  have eq : {p : Params | ∃ T ∈ H.powerset, Trace q.1 q.2 T ∧ bill p.2 T ≤ d q.1 q.2} =
      ⋃ T ∈ B, {p : Params | bill p.2 T ≤ d q.1 q.2} := by
    ext p
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion,B,mem_filter]
    constructor
    · rintro ⟨t,i,j,k⟩;exact ⟨t,⟨i,j⟩,k⟩
    rintro ⟨t,⟨i,j⟩,k⟩;exact ⟨t,i,j,k⟩
  rw [eq]
  exact isClosed_biUnion_finset fun T _ => isClosed_le (continuous_bill T) continuous_const

def topologies (W : Finset V) (E : Finset Pair) :=
  ((W ×ˢ W).image fun q => (q.1,q.2,(1 : ℝ≥0))).powerset.filter
    fun H => (vertices H).card ≤ limit E

def costs (W X : Finset V) (d : Dist) (E : Finset Pair) :=
  ⋃ H ∈ topologies W E, (fun p : Params => bill p.2 H) '' models X d E H

theorem compact_costs : IsCompact (costs W X d E) :=
  (topologies W E).finite_toSet.isCompact_biUnion fun H _ =>
    compact_models.image (continuous_bill H)

theorem realize_cost (hd : validMetric X d) (s : E ⊆ pairs X) {a : ℝ≥0}
    (m : a ∈ costs W X d E) :
    ∃ G, realizes d E G ∧ mass G ≤ a ∧ (vertices G).card ≤ limit E := by
  obtain ⟨H,i⟩ := Set.mem_iUnion.mp m
  obtain ⟨b,⟨p,⟨_,k,z,t⟩,rfl⟩⟩ := Set.mem_iUnion.mp i
  let U := (vertices H).image p.1
  obtain ⟨Y,y,j⟩ := fresh X U.card
  obtain ⟨n,r,fix,inv⟩ := name_space U _ hd.inj y.ge j
  obtain ⟨G,g,h,l,c,w⟩ := move (r := r) k n fun v hv => (inv _ (mem_image_of_mem p.1 hv)).2
  have low (x) (a : x ∈ terminals E) (y) (b : y ∈ terminals E) :
      (d x y : ℝ≥0∞) ≤ distIn G x y :=
    h.lower hd (terminals_sub s b) (fix _ (terminals_sub s a)).2 (fix _ (terminals_sub s b)).2
  refine ⟨G,realize_of_walks g low ?_,l,c.trans (mem_filter.mp b).2⟩
  intro q u
  obtain ⟨T,i,a,o⟩ := t q u
  have v := a.send (n ∘ p.1) (w := p.2) fun e he => w _ (mem_powerset.mp i he)
  simp only [Function.comp_apply,z _ (term1 u),z _ (term2 u),
    (fix _ (terminals_sub s (term1 u))).1,(fix _ (terminals_sub s (term2 u))).1] at v
  rwa [← le_antisymm o (le_dist_iff.mp (low _ (term1 u) _ (term2 u)) _ v)]

end GeodesicSharing
