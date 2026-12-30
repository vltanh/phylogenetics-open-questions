module

public import LocusQuartets.Species
public import LocusQuartets.Process

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets.Species

open MeasureTheory

variable {α : Type*}

namespace Tree

/-- Greatest root-to-tip duration. Sampling need not be simultaneous. -/
def height : Tree α → ℝ
  | .leaf _ => 0
  | .fork l e r f => max (e.duration + l.height) (f.duration + r.height)

theorem height_nonneg (t : Tree α) : 0 ≤ t.height := by
  induction t with
  | leaf => exact le_rfl
  | fork l e r f ih _ => exact (add_nonneg e.duration.coe_nonneg ih).trans (le_max_left _ _)

theorem height_synchronous {t : Tree α} {H : NNReal} (h : t.Synchronous H) :
    t.height = H := by
  induction t generalizing H with
  | leaf => rw [height,show H = 0 from h]; rfl
  | fork l e r f ih jh =>
    obtain ⟨x,y,hx,hy,he,hf⟩ := h
    rw [height,ih hx,jh hy,add_comm (e.duration : ℝ),add_comm (f.duration : ℝ),
      ← NNReal.coe_add,← NNReal.coe_add,he,hf,max_self]

variable [DecidableEq α]

theorem branch_le_height {t : Tree α} {b : Finset α × Population}
    (hb : b ∈ t.branches) : (b.2.duration : ℝ) ≤ t.height := by
  induction t with
  | leaf => simp [branches] at hb
  | fork l e r f ih jh =>
    rw [height]
    simp only [branches,List.mem_cons,List.mem_append] at hb
    rcases hb with rfl | rfl | h | h
    · exact (le_add_of_nonneg_right l.height_nonneg).trans (le_max_left _ _)
    · exact (le_add_of_nonneg_right r.height_nonneg).trans (le_max_right _ _)
    · exact ((ih h).trans (le_add_of_nonneg_left e.duration.coe_nonneg)).trans (le_max_left _ _)
    · exact ((jh h).trans (le_add_of_nonneg_left f.duration.coe_nonneg)).trans (le_max_right _ _)

theorem internal_le_height {t : Tree α} {x : ℝ}
    (h : x ∈ t.internal Population.duration) : x ≤ 2*t.height := by
  cases t with
  | leaf => simp [internal] at h
  | fork l e r f =>
    have h₁ := le_max_left ((e.duration : ℝ) + l.height) ((f.duration : ℝ) + r.height)
    have h₂ := le_max_right ((e.duration : ℝ) + l.height) ((f.duration : ℝ) + r.height)
    rw [height]
    rw [internal,Finset.mem_union,Finset.mem_union,mem_inner,mem_inner] at h
    rcases h with (⟨b,hb,_,rfl⟩ | ⟨b,hb,_,rfl⟩) | h
    · linarith [branch_le_height hb,e.duration.coe_nonneg,l.height_nonneg]
    · linarith [branch_le_height hb,f.duration.coe_nonneg,r.height_nonneg]
    · split at h
      · rw [Finset.mem_singleton.mp h]
        linarith [l.height_nonneg,r.height_nonneg]
      · contradiction

omit [DecidableEq α] in
theorem Below.trans {r s t : Tree α} (hr : r.Below s) (hs : s.Below t) : r.Below t := by
  induction hs with
  | here => exact hr
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

end Tree

variable [DecidableEq α] {B : Full α}

theorem Full.minimum_le_height (B : Full α) (h : 4 ≤ B.tree.tips.card) :
    B.minimumDuration h ≤ 2*B.tree.height :=
  Tree.internal_le_height (Finset.min'_mem _ (B.has_internal h))

/-- Species branch hit by the unique proposal. Time starts at the species
root. The lower subtree records the affected species and their populations. -/
structure Site (B : Full α) where
  tree : Tree α
  below : tree.Below B.tree
  branch : B.tree.Branch (tree.tips : Set α)
  population : Population
  start : ℝ

def Site.stop (s : Site B) : ℝ := s.start + s.population.duration

def Tree.sites (B : Full α) : (t : Tree α) → t.Below B.tree → ℝ → List (Site B)
  | .leaf _, _, _ => []
  | .fork l e r f, ht, x =>
      let a : Site B := ⟨l,Below.trans (.left .here) ht,
        ⟨(l.tips,e),ht.branches (by simp [Tree.branches]),rfl⟩,e,x⟩
      let b : Site B := ⟨r,Below.trans (.right .here) ht,
        ⟨(r.tips,f),ht.branches (by simp [Tree.branches]),rfl⟩,f,x⟩
      a :: b :: (sites B l a.below a.stop ++ sites B r b.below b.stop)

def Full.sites (B : Full α) := B.tree.sites B .here 0

/-- Rates of the locus process and uniform bounds for all pair rates. -/
structure Clock (B : Full α) where
  birth : ℝ
  loss : ℝ
  lower : ℝ
  upper : ℝ
  birth_ge : 0 ≤ birth
  loss_ge : 0 ≤ loss
  lower_pos : 0 < lower
  ordered : lower ≤ upper
  rates : ∀ b ∈ B.tree.branches, lower ≤ b.2.rate ∧ (b.2.rate : ℝ) ≤ upper

namespace Clock

variable (p : Clock B)

def rate := (B.tree.tips.card : ℝ) * (p.birth + p.loss)

def ordinary := (2 * (B.tree.tips.card : ℝ))^2 * p.upper

def load := p.rate * B.tree.height

def exposure := p.ordinary * B.tree.height

def threshold := 4*(16*p.rate*p.ordinary + 97*p.rate^2) / p.lower

theorem rate_ge : 0 ≤ p.rate := mul_nonneg (Nat.cast_nonneg _) (add_nonneg p.birth_ge p.loss_ge)

theorem ordinary_ge : 0 ≤ p.ordinary :=
  mul_nonneg (sq_nonneg _) (p.lower_pos.le.trans p.ordered)

theorem load_ge : 0 ≤ p.load := mul_nonneg p.rate_ge B.tree.height_nonneg

theorem exposure_ge : 0 ≤ p.exposure := mul_nonneg p.ordinary_ge B.tree.height_nonneg

theorem threshold_ge : 0 ≤ p.threshold := by
  have := p.lower_pos
  have := p.rate_ge
  have := p.ordinary_ge
  unfold threshold
  positivity

/-- Conditional distribution function of the unique proposal time on
the physical interval. Its branch increments vanish at zero event rate. -/
def cdf (x : ℝ) := (Real.exp (p.rate*x) - 1)/(Real.exp p.load - 1)

def quantile (u : ℝ) := Real.log (1 + (Real.exp p.load - 1)*u) / p.rate

theorem cdf_zero : p.cdf 0 = 0 := by simp [cdf]

theorem cdf_mono : Monotone p.cdf := by
  intro x y h
  exact div_le_div_of_nonneg_right (sub_le_sub
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h p.rate_ge)) le_rfl)
    (sub_nonneg.mpr (Real.one_le_exp p.load_ge))

theorem cdf_height : p.cdf B.tree.height ≤ 1 := by
  unfold cdf
  change (Real.exp p.load - 1)/(Real.exp p.load - 1) ≤ 1
  by_cases h : Real.exp p.load - 1 = 0
  · simp [h]
  · rw [div_self h]

theorem quantile_measurable : Measurable p.quantile := by unfold quantile; fun_prop

theorem quantile_window (hr : 0 < p.rate) (hH : 0 < B.tree.height)
    {x y u : ℝ} (h : u ∈ Set.Ico (p.cdf x) (p.cdf y)) :
    p.quantile u ∈ Set.Ico x y := by
  have hd : 0 < Real.exp p.load - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hr hH))
  obtain ⟨h₁,h₂⟩ := h
  rw [cdf,div_le_iff₀ hd] at h₁
  rw [cdf,lt_div_iff₀ hd] at h₂
  have hp : 0 < 1 + (Real.exp p.load - 1)*u := by nlinarith [Real.exp_pos (p.rate*x)]
  rw [Set.mem_Ico,quantile,le_div_iff₀ hr,div_lt_iff₀ hr,
    Real.le_log_iff_exp_le hp,Real.log_lt_iff_lt_exp hp,mul_comm x,mul_comm y]
  constructor <;> nlinarith

def window (s : Site B) := p.cdf s.stop - p.cdf s.start

theorem window_ge (s : Site B) : 0 ≤ p.window s :=
  sub_nonneg.mpr (p.cdf_mono (le_add_of_nonneg_right s.population.duration.coe_nonneg))

def total (u : List (Site B)) := (u.map p.window).sum

theorem below_total {t : Tree α} (ht : t.Below B.tree) {x : ℝ}
    (hx : x + t.height ≤ B.tree.height) :
    p.total (t.sites B ht x) ≤ t.tips.card * (p.cdf B.tree.height - p.cdf x) := by
  induction t generalizing x with
  | leaf =>
    simp only [Tree.height,add_zero] at hx
    simp [total,Tree.sites,Tree.tips,sub_nonneg.mpr (p.cdf_mono hx)]
  | fork l e r f ih jh =>
    have hd := (ht.valid B.valid).2.2
    rw [Tree.height] at hx
    have hl : x + e.duration + l.height ≤ B.tree.height := by
      rw [add_assoc]
      exact (add_le_add_right (le_max_left _ _) _).trans hx
    have hr : x + f.duration + r.height ≤ B.tree.height := by
      rw [add_assoc]
      exact (add_le_add_right (le_max_right _ _) _).trans hx
    have h₁ : (1:ℝ) ≤ l.tips.card := by exact_mod_cast Finset.card_pos.mpr l.tips_nonempty
    have h₂ : (1:ℝ) ≤ r.tips.card := by exact_mod_cast Finset.card_pos.mpr r.tips_nonempty
    have he := p.cdf_mono (show x ≤ x + e.duration from le_add_of_nonneg_right e.duration.coe_nonneg)
    have hf := p.cdf_mono (show x ≤ x + f.duration from le_add_of_nonneg_right f.duration.coe_nonneg)
    rw [Tree.card_fork hd,Nat.cast_add]
    simp only [Tree.sites,total,List.map_cons,List.sum_cons,List.map_append,List.sum_append,window,
      Site.stop]
    specialize ih (Tree.Below.trans (.left .here) ht) hl
    specialize jh (Tree.Below.trans (.right .here) ht) hr
    unfold total at ih jh
    nlinarith

theorem total_le : p.total B.sites ≤ B.tree.tips.card := by
  have h := p.below_total (x := 0) (Tree.Below.here (t := B.tree)) (by simp)
  rw [p.cdf_zero,sub_zero] at h
  exact h.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) p.cdf_height)

def miss := 1 - (p.birth / p.rate + p.loss / p.rate) * p.total B.sites

theorem miss_ge : 0 ≤ p.miss := by
  unfold miss
  rw [← add_div]
  by_cases h : p.rate = 0
  · simp [h]
  have hp := lt_of_le_of_ne p.rate_ge (Ne.symm h)
  rw [sub_nonneg,div_mul_eq_mul_div,div_le_iff₀ hp,one_mul,rate,mul_comm]
  exact mul_le_mul_of_nonneg_right p.total_le (add_nonneg p.birth_ge p.loss_ge)

theorem required (hn : 4 ≤ B.tree.tips.card)
    (hH : 2*p.lower*B.tree.height ≤ 1)
    (hl : p.threshold * B.tree.height^2 ≤ B.minimumDuration hn) :
    4*(16*p.load*p.exposure + 97*p.load^2) ≤ min 1 (p.lower * B.minimumDuration hn) := by
  rw [threshold,div_mul_eq_mul_div,div_le_iff₀ p.lower_pos] at hl
  have he : 4*(16*p.load*p.exposure + 97*p.load^2) ≤ p.lower * B.minimumDuration hn := by
    unfold load exposure
    linarith
  have hb := mul_le_mul_of_nonneg_left (B.minimum_le_height hn) p.lower_pos.le
  exact le_min (he.trans (by linarith)) he

end Clock
end LocusQuartets.Species
