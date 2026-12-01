import CaterpillarDistance.Gallery
import TimeTreeLimit.UnitGrid

/-! Exact bridge from concrete prefix-clade unit moves to the profile formula.
The source input is literal discrete unit-move shortestness for the fixed
FindPath schedule, restricted using published DCT caterpillar convexity. -/
namespace CaterpillarDistance

noncomputable section

theorem catOf_chosen {n : ℕ} (c : CatChamber n) : catOfOrder (chosenOrder c)=c := by
  apply cat_ext
  funext j
  exact (chosenOrder_realizes c j).symm

theorem same_profile_gallery {n : ℕ} (c d : CatChamber n)
    (u v : TimeTreeLimit.Clock (n+1)) (hu : TimeTreeLimit.Cone u)
    (hv : TimeTreeLimit.Cone v) (heq : catProfile c u hu=catProfile d v hv) :
    ∃ p : TimeTreeLimit.Walk CatAdj (c,u) (d,v),
      TimeTreeLimit.walkCost TimeTreeLimit.l1 p=0 := by
  let h := catProfile c u hu
  have hc : InFine (chosenOrder c) h :=
    catProfile_inFine c (chosenOrder c) (chosenOrder_realizes c) u hu
  have hd : InFine (chosenOrder d) h := by
    dsimp [h]
    rw [heq]
    exact catProfile_inFine d (chosenOrder d) (chosenOrder_realizes d) v hv
  have cu : fineClocks (chosenOrder c) h=u :=
    catProfile_clocks c (chosenOrder c) (chosenOrder_realizes c) u hu
  have cv : fineClocks (chosenOrder d) h=v := by
    dsimp [h]
    rw [heq]
    exact catProfile_clocks d (chosenOrder d) (chosenOrder_realizes d) v hv
  have gallery := zero_tie_gallery h (chosenOrder c) (chosenOrder d) hc hd
  rw [catOf_chosen, catOf_chosen, cu, cv] at gallery
  exact gallery

theorem walk_realization {n : ℕ} {x y : CatChamber n × TimeTreeLimit.Clock (n+1)}
    (p : TimeTreeLimit.Walk CatAdj x y) :
    ∀ (hx : TimeTreeLimit.Cone x.2) (hy : TimeTreeLimit.Cone y.2),
    ∃ q : FineWalk (catProfile x.1 x.2 hx) (catProfile y.1 y.2 hy),
      fineWalkCost q=TimeTreeLimit.walkCost TimeTreeLimit.l1 p := by
  induction p with
  | nil c u hu =>
      intro hx hy
      exact ⟨.nil (catProfile c u hx),rfl⟩
  | @segment c u v hu hv z tail ih =>
      intro hx hy
      obtain ⟨q,hq⟩ := ih hv hy
      refine ⟨.segment (chosenOrder c) (catProfile c u hx) (catProfile c v hv)
        (catProfile_inFine c (chosenOrder c) (chosenOrder_realizes c) u hx)
        (catProfile_inFine c (chosenOrder c) (chosenOrder_realizes c) v hv) q,?_⟩
      simp only [fineWalkCost,TimeTreeLimit.walkCost,hq,cat_segment_cost]
  | @facet c d i u hu tie edge z tail ih =>
      intro hx hy
      obtain ⟨q,hq⟩ := ih hu hy
      have eqp : catProfile c u hx=catProfile d u hu :=
        cat_facet_profile i c d u hu tie edge
      rw [eqp]
      exact ⟨q,hq⟩

theorem fine_walk_lift {n : ℕ} {h g : Profile (Fin (n+2))} (p : FineWalk h g) :
    ∀ (c d : CatChamber n) (u v : TimeTreeLimit.Clock (n+1))
      (hu : TimeTreeLimit.Cone u) (hv : TimeTreeLimit.Cone v),
      catProfile c u hu=h → catProfile d v hv=g →
    ∃ q : TimeTreeLimit.Walk CatAdj (c,u) (d,v),
      TimeTreeLimit.walkCost TimeTreeLimit.l1 q=fineWalkCost p := by
  induction p with
  | nil h =>
      intro c d u v hu hv eh eg
      exact same_profile_gallery c d u v hu hv (eh.trans eg.symm)
  | @segment o h r hh hr z tail ih =>
      intro c d u v hu hv eh eg
      have ch := fineClocks_cone o h hh
      have cr := fineClocks_cone o r hr
      obtain ⟨last,hlast⟩ := ih (catOfOrder o) d (fineClocks o r) v cr hv
        (profile_from_fine o r hr) eg
      obtain ⟨first,hfirst⟩ := same_profile_gallery c (catOfOrder o) u (fineClocks o h)
        hu ch (eh.trans (profile_from_fine o h hh).symm)
      let rest : TimeTreeLimit.Walk CatAdj (catOfOrder o,fineClocks o h) (d,v) :=
        .segment (catOfOrder o) (fineClocks o h) (fineClocks o r) ch cr last
      refine ⟨TimeTreeLimit.appendWalk first rest,?_⟩
      rw [TimeTreeLimit.appendWalk_cost,hfirst]
      simp only [rest,TimeTreeLimit.walkCost,hlast,fineWalkCost,zero_add]
      rfl

theorem cat_metric_eq_fine {n : ℕ} (c d : CatChamber n)
    (u v : TimeTreeLimit.Clock (n+1)) (hu : TimeTreeLimit.Cone u)
    (hv : TimeTreeLimit.Cone v) :
    TimeTreeLimit.distance CatAdj TimeTreeLimit.l1 (c,u) (d,v)
      = fineDistance (catProfile c u hu) (catProfile d v hv) := by
  unfold TimeTreeLimit.distance fineDistance
  congr 1
  ext r
  constructor
  · rintro ⟨p,rfl⟩
    exact walk_realization p hu hv
  · rintro ⟨p,rfl⟩
    exact fine_walk_lift p c d u v hu hv rfl rfl

theorem cat_metric_formula (subdivision : AffineIntervalSubdivision)
    {n : ℕ} (c d : CatChamber n) (u v : TimeTreeLimit.Clock (n+1))
    (hu : TimeTreeLimit.Cone u) (hv : TimeTreeLimit.Cone v) :
    TimeTreeLimit.distance CatAdj TimeTreeLimit.l1 (c,u) (d,v)
      = formula (catProfile c u hu) (catProfile d v hv) := by
  rw [cat_metric_eq_fine c d u v hu hv,caterpillar_l1_formula subdivision]

def dctDistance {n : ℕ} (c : CatChamber n) (p : TimeTreeLimit.IClock (n+1))
    (d : CatChamber n) (q : TimeTreeLimit.IClock (n+1)) : ℝ :=
  sInf {r | ∃ w : TimeTreeLimit.UnitGridWalk CatAdj (c,p) (d,q),
    TimeTreeLimit.unitGridCost w=r}

theorem dct_minimum_value {n : ℕ} {c d : CatChamber n}
    {p q : TimeTreeLimit.IClock (n+1)} {D : ℝ}
    (minimum : TimeTreeLimit.UnitGridMinimum CatAdj (c,p) (d,q) D) :
    dctDistance c p d q=D := by
  rcases minimum with ⟨⟨w,hw⟩,lower⟩
  have bounded : BddBelow {r | ∃ w : TimeTreeLimit.UnitGridWalk CatAdj (c,p) (d,q),
      TimeTreeLimit.unitGridCost w=r} := by
    refine ⟨D,?_⟩
    rintro r ⟨p,rfl⟩
    exact lower p
  apply le_antisymm
  · exact csInf_le bounded ⟨w,hw⟩
  · have nonempty : {r | ∃ w : TimeTreeLimit.UnitGridWalk CatAdj (c,p) (d,q),
        TimeTreeLimit.unitGridCost w = r}.Nonempty := ⟨D, ⟨w, hw⟩⟩
    apply le_csInf nonempty
    rintro r ⟨p,rfl⟩
    exact lower p

def rankedClock (n : ℕ) : TimeTreeLimit.IClock (n+1) := fun i => (i.val : ℤ)+1

theorem rankedClock_valid (n : ℕ) : TimeTreeLimit.IValid (rankedClock n) := by
  constructor
  · intro i
    exact le_rfl
  · intro i j _
    dsimp [rankedClock]
    omega

def rankedDistance {n : ℕ} (c d : CatChamber n) : ℝ :=
  dctDistance c (rankedClock n) d (rankedClock n)

def slackProfile {n : ℕ} (c : CatChamber n) (p : TimeTreeLimit.IClock (n+1))
    (hp : TimeTreeLimit.IValid p) : Profile (Fin (n+2)) :=
  catProfile c (TimeTreeLimit.slack 1 p) (TimeTreeLimit.slack_cone (by norm_num) hp)

theorem ranked_slack_profile {n : ℕ} (c d : CatChamber n) :
    slackProfile c (rankedClock n) (rankedClock_valid n)
      = slackProfile d (rankedClock n) (rankedClock_valid n) := by
  apply profile_ext
  funext a
  simp [slackProfile,catProfile,TimeTreeLimit.slack,rankedClock]

theorem discrete_schedule_formula (subdivision : AffineIntervalSubdivision)
    {n : ℕ} {c d : CatChamber n} (es : List (TimeTreeLimit.Event (n+1)))
    (source : ∀ p q : TimeTreeLimit.IClock (n+1),
      TimeTreeLimit.IValid p → TimeTreeLimit.IValid q →
      TimeTreeLimit.UnitGridMinimum CatAdj (c,p) (d,q)
        ((TimeTreeLimit.execute 1 es (TimeTreeLimit.embed 1 p) (TimeTreeLimit.embed 1 q)).2))
    {p q : TimeTreeLimit.IClock (n+1)} (hp : TimeTreeLimit.IValid p)
    (hq : TimeTreeLimit.IValid q) :
    dctDistance c p d q = formula (slackProfile c p hp) (slackProfile d q hq)
      + (TimeTreeLimit.crossings es : ℝ) := by
  rw [dct_minimum_value (source p q hp hq)]
  rw [TimeTreeLimit.grid_distance_decomposition es
    (fun u v hu hv => TimeTreeLimit.grid_minimum_iff_unit_minimum.mpr (source u v hu hv))
    hp hq]
  rw [cat_metric_formula subdivision]
  rfl

theorem ranked_distance_crossings (subdivision : AffineIntervalSubdivision)
    {n : ℕ} {c d : CatChamber n} (es : List (TimeTreeLimit.Event (n+1)))
    (source : ∀ p q : TimeTreeLimit.IClock (n+1),
      TimeTreeLimit.IValid p → TimeTreeLimit.IValid q →
      TimeTreeLimit.UnitGridMinimum CatAdj (c,p) (d,q)
        ((TimeTreeLimit.execute 1 es (TimeTreeLimit.embed 1 p) (TimeTreeLimit.embed 1 q)).2)) :
    rankedDistance c d=(TimeTreeLimit.crossings es : ℝ) := by
  unfold rankedDistance
  rw [discrete_schedule_formula subdivision es source
    (rankedClock_valid n) (rankedClock_valid n),ranked_slack_profile c d,formula_self,zero_add]

/-- The full claimed result on concrete prefix-clade trees and arbitrary
strict integer clocks. Only the published unit minimum and a general affine
interval subdivision foundation are external hypotheses. -/
theorem dct_caterpillar_formula (subdivision : AffineIntervalSubdivision)
    {n : ℕ} {c d : CatChamber n} (es : List (TimeTreeLimit.Event (n+1)))
    (source : ∀ p q : TimeTreeLimit.IClock (n+1),
      TimeTreeLimit.IValid p → TimeTreeLimit.IValid q →
      TimeTreeLimit.UnitGridMinimum CatAdj (c,p) (d,q)
        ((TimeTreeLimit.execute 1 es (TimeTreeLimit.embed 1 p) (TimeTreeLimit.embed 1 q)).2))
    {p q : TimeTreeLimit.IClock (n+1)} (hp : TimeTreeLimit.IValid p)
    (hq : TimeTreeLimit.IValid q) :
    dctDistance c p d q = rankedDistance c d
      + formula (slackProfile c p hp) (slackProfile d q hq) := by
  rw [discrete_schedule_formula subdivision es source hp hq,
    ranked_distance_crossings subdivision es source]
  ring

end

end CaterpillarDistance
