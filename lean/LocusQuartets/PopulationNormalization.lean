module

public import LocusQuartets.Population
public import LocusQuartets.SpeciesDisplay
public import LocusQuartets.Votes

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets

open MeasureTheory Species
open scoped Classical

variable {α Ω : Type*} {W : Weights α}

/-- Reversing the two sides of a split leaves the weight unchanged. -/
def SymmetricWeights (W : Weights α) : Prop := ∀ A C, W A C = W C A

namespace Frame

variable {f g : Frame α} {T : Geometry.Topology α}

/-- Choose the first label of a displayed split. -/
private def start (f : Frame α) : Fin 4 → Frame α
  | 0 => f
  | 1 => ⟨f.y,f.x,f.z,f.w,f.xy.symm,f.zw,f.yz,f.yw,f.xz,f.xw⟩
  | 2 => ⟨f.z,f.w,f.x,f.y,f.zw,f.xy,f.xz.symm,f.yz.symm,f.xw.symm,f.yw.symm⟩
  | 3 => ⟨f.w,f.z,f.x,f.y,f.zw.symm,f.xy,f.xw.symm,f.yw.symm,f.xz.symm,f.yz.symm⟩

private def orient (f : Frame α) (i : Fin 4 × Bool) :=
  if i.2 then flip (start f i.1) else start f i.1

private theorem start_injective (f : Frame α) : Function.Injective (fun i => (start f i).x) := by
  intro i j h
  fin_cases i <;> fin_cases j <;>
    simp [start,f.xy,f.xz,f.xw,f.yz,f.yw,f.zw,f.xy.symm,f.xz.symm,
      f.xw.symm,f.yz.symm,f.yw.symm,f.zw.symm] at h ⊢

private theorem orient_injective (f : Frame α) : Function.Injective (orient f) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ h
  have h₁ (x : Fin 4 × Bool) : (orient f x).x = (start f x.1).x := by
    unfold orient
    split <;> rfl
  have e := congrArg Frame.x h
  rw [h₁,h₁] at e
  have : i = j := start_injective f e
  subst j
  have hne : flip (start f i) ≠ start f i :=
    fun he => (start f i).zw.symm (congrArg Frame.z he)
  cases b <;> cases c <;> simp [orient,hne,Ne.symm hne] at h ⊢

private theorem orient_weight (hw : SymmetricWeights W) (f : Frame α) (i : Fin 4 × Bool) :
    (orient f i).weight W = f.weight W := by
  suffices he : (start f i.1).weight W = f.weight W by
    unfold orient
    split
    · rw [flip_weight,he]
    · exact he
  generalize i.1 = j
  fin_cases j <;> simp only [start,weight]
  · rw [Set.pair_comm f.y f.x]
  · exact hw _ _
  · rw [Set.pair_comm f.w f.z,hw]

private theorem orient_shows (hf : f.Shows T) (i : Fin 4 × Bool) : (orient f i).Shows T := by
  suffices he : (start f i.1).Shows T by unfold orient; split; exact (flip_iff ..).mpr he; exact he
  generalize i.1 = j
  change T.Displays f.x f.y f.z f.w at hf
  fin_cases j
  · exact hf
  · exact hf.swap_left
  · exact hf.symm
  · exact hf.symm.swap_left

variable [DecidableEq α]

private theorem orient_focus (f : Frame α) (i : Fin 4 × Bool) : focus (orient f i) = focus f := by
  rcases i with ⟨j,b⟩
  fin_cases j <;> cases b <;> ext x <;>
    simp only [focus,orient,start,flip,Equiv.coe_fn_mk,ite_true,ite_false,
      Bool.false_eq_true,Finset.mem_insert,Finset.mem_singleton] <;> tauto

private theorem same_start (hf : f.Shows T) (hg : g.Shows T)
    (he : focus g = focus f) (hx : g.x = f.x) : g = f ∨ g = flip f := by
  have ha (a : α) (h : a ∈ focus g) : a = f.x ∨ a = f.y ∨ a = f.z ∨ a = f.w := by
    simpa [focus] using (he ▸ h : a ∈ focus f)
  have hy := ha g.y (by simp [focus])
  have hz := ha g.z (by simp [focus])
  have hw := ha g.w (by simp [focus])
  have hc : ¬ T.Displays f.x f.z f.y f.w := no_cross hf
  have ho : ¬ T.Displays f.x f.w f.y f.z := no_other hf
  change T.Displays g.x g.y g.z g.w at hg
  have hg' := hg.swap_right
  have h₀ := g.xy
  have h₁ := g.xz
  have h₂ := g.xw
  have h₃ := g.yz
  have h₄ := g.yw
  have h₅ := g.zw
  suffices (g.y = f.y ∧ g.z = f.z ∧ g.w = f.w) ∨
      (g.y = f.y ∧ g.z = f.w ∧ g.w = f.z) by
    cases f
    cases g
    simp only [flip,Equiv.coe_fn_mk,mk.injEq] at *
    grind
  grind

private theorem mem_orient (hf : f.Shows T) (hg : g.Shows T) (he : focus g = focus f) :
    ∃ i, orient f i = g := by
  have hx : ∃ j, g.x = (start f j).x := by
    have h : g.x ∈ focus f := by rw [← he]; simp [focus]
    simp only [focus,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with h | h | h | h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩
  obtain ⟨j,hj⟩ := hx
  have hs : (start f j).Shows T := orient_shows hf (j,false)
  have he' : focus (start f j) = focus f := orient_focus f (j,false)
  rcases same_start hs hg (he.trans he'.symm) hj with e | e
  · exact ⟨(j,false),e.symm⟩
  · exact ⟨(j,true),e.symm⟩

end Frame

variable [DecidableEq α] {T : Geometry.Topology α}

/-- Every four-species set has a frame displaying its resolution. -/
theorem quartet_frame (T : Geometry.Topology α) {Q : Finset α} (hq : Q.card = 4) :
    ∃ f : Frame α, f.Shows T ∧ focus f = Q := by
  obtain ⟨x,y,z,w,hxy,hxz,hxw,hyz,hyw,hzw,rfl⟩ := Finset.card_eq_four.mp hq
  let f : Frame α := ⟨x,y,z,w,hxy,hzw,hxz,hxw,hyz,hyw⟩
  rcases f.one_of T with h | h | h
  · exact ⟨_,h,rfl⟩
  · refine ⟨_,h,?_⟩
    change ({x,z,y,w} : Finset α) = _
    rw [Finset.insert_comm z y]
  · refine ⟨_,h,?_⟩
    change ({x,w,y,z} : Finset α) = _
    ext
    simp only [Finset.mem_insert,Finset.mem_singleton]
    tauto

/-- Weight of the split displayed by T on an unordered species quartet. -/
def quartetWeight (W : Weights α) (T : Geometry.Topology α) (Q : Finset α) :=
  if h : Q.card = 4 then (quartet_frame T h).choose.weight W else 0

theorem quartetWeight_eq (hw : SymmetricWeights W) {f : Frame α} (hf : f.Shows T) :
    quartetWeight W T (focus f) = f.weight W := by
  have h := (quartet_frame T (focus_card f)).choose_spec
  obtain ⟨i,hi⟩ := Frame.mem_orient hf h.1 h.2
  rw [quartetWeight,dite_eq_left (focus_card f),← hi,Frame.orient_weight hw]

variable [Fintype α]

/-- One family contributes one weight per four-element subset. -/
def quartetObjective (W : Weights α) (T : Geometry.Topology α) :=
  ∑ Q ∈ Finset.powersetCard 4 Finset.univ, quartetWeight W T Q

private theorem displayed_sum (hw : SymmetricWeights W) {f : Frame α} (hf : f.Shows T) :
    ∑ g ∈ (Finset.univ.filter fun g : Frame α => g.Shows T) with focus g = focus f,
      g.weight W = 8 * quartetWeight W T (focus f) := by
  have hs : ((Finset.univ.filter fun g : Frame α => g.Shows T).filter
      fun g => focus g = focus f) = Finset.univ.image (Frame.orient f) := by
    ext g
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
    constructor
    · exact fun h => Frame.mem_orient hf h.1 h.2
    · rintro ⟨i,rfl⟩
      exact ⟨Frame.orient_shows hf i,Frame.orient_focus f i⟩
  rw [hs,Finset.sum_image (Frame.orient_injective f).injOn,quartetWeight_eq hw hf]
  simp only [Frame.orient_weight hw]
  norm_num

/-- The two choices of side order and the two orders within each pair
account for the factor eight. -/
theorem objective_eq_eight (hw : SymmetricWeights W) (T : Geometry.Topology α) :
    objective W T = 8 * quartetObjective W T := by
  unfold objective quartetObjective
  rw [← Finset.sum_filter,Finset.mul_sum]
  have hm (f : Frame α) (_ : f ∈ Finset.univ.filter fun g : Frame α => g.Shows T) :
      focus f ∈ Finset.powersetCard 4 Finset.univ :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,focus_card f⟩
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  apply Finset.sum_congr rfl
  intro Q hQ
  obtain ⟨f,hf,rfl⟩ := quartet_frame T (Finset.mem_powersetCard.mp hQ).2
  exact displayed_sum hw hf

/-- The empirical score is the average of the single-family scores.
The factor eight comes solely from ordering the quartet. -/
theorem scores_eq_eight {V : ℕ → Ω → Weights α} {ω : Ω} (h : ∀ i, SymmetricWeights (V i ω))
    (m : ℕ) (T : Geometry.Topology α) :
    scores V ω m T = 8 * sampleMean (fun i ω => quartetObjective (V i ω) T) ω m := by
  rw [sampleMean,← mul_div_assoc,Finset.mul_sum]
  simp_rw [← objective_eq_eight (h _) T]
  unfold scores objective
  rw [Finset.sum_comm,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro f _
  by_cases hf : f.Shows T <;> simp [hf,Frame.weight,average]

theorem scores_iff_quartets {V : ℕ → Ω → Weights α} {ω : Ω} (h : ∀ i, SymmetricWeights (V i ω))
    (m : ℕ) (T : Geometry.Topology α) :
    Optimal (scores V ω m) T ↔
      Optimal (fun U => sampleMean (fun i ω => quartetObjective (V i ω) U) ω m) T := by
  unfold Optimal
  simp only [scores_eq_eight h,mul_le_mul_iff_right₀ (show (0:ℝ) < 8 by norm_num)]

variable [MeasurableSpace Ω] {μ : Measure Ω} {Y : Ω → Weights α}

theorem IntegrableWeights.quartet_integrable (hi : IntegrableWeights μ Y)
    (hw : ∀ᵐ ω ∂μ, SymmetricWeights (Y ω)) (T : Geometry.Topology α) :
    Integrable (fun ω => quartetObjective (Y ω) T) μ := by
  apply ((hi.objective_integrable T).div_const 8).congr
  filter_upwards [hw] with ω hω
  simp only [objective_eq_eight hω]
  ring

theorem population_eq_eight (hw : ∀ᵐ ω ∂μ, SymmetricWeights (Y ω))
    (T : Geometry.Topology α) :
    population μ Y T = 8 * ∫ ω, quartetObjective (Y ω) T ∂μ := by
  rw [population,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hw] with ω hω
  exact objective_eq_eight hω T

theorem population_iff_quartets (hw : ∀ᵐ ω ∂μ, SymmetricWeights (Y ω))
    (T : Geometry.Topology α) :
    Optimal (population μ Y) T ↔ Optimal (fun U => ∫ ω, quartetObjective (Y ω) U ∂μ) T := by
  unfold Optimal
  simp only [population_eq_eight hw,mul_le_mul_iff_right₀ (show (0:ℝ) < 8 by norm_num)]

omit [MeasurableSpace Ω] in
theorem Six.vote_eq_four {V : ℕ → Ω → Weights Six.Taxon} {i : ℕ} {ω : Ω}
    (hw : SymmetricWeights (V i ω)) (B T : Six.Tree) :
    vote V B T i ω = 4 * (quartetObjective (V i ω) B - quartetObjective (V i ω) T) := by
  have he := objective_sub (V i ω) B T
  rw [objective_eq_eight hw,objective_eq_eight hw,← Finset.sum_filter] at he
  change _ = 2 * vote V B T i ω at he
  linarith

end LocusQuartets
