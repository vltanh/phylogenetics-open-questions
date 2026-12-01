module
public import Growth.Lower
public import Growth.BaseCases
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! Exact updates for the ten-leaf period on the actual deck of any finite seed. -/
@[expose] public section
namespace LeafGrowth.ResidueConstants
open Finset

abbrev I := deck G
def Saturated (t : Tree) : Prop :=
  I ⊆ deck t ∧ ∀ a ∈ I, ∀ b ∈ I, fork a b ∈ deck t

def outside (t : Tree) := deck t \ I

def available (t : Tree) (a : ℕ) := (outside t).filter (fun b => fork a b ∉ deck t)

def gain (t j : Tree) := ∑ a ∈ deck j, (available t a).card

private theorem included (t j : Tree) : deck t ⊆ deck (.node j t) :=
  fun _ hb => mem_merge.mpr (.inr (.inl hb))

theorem saturated_step {t : Tree} (h : Saturated t) (j : Tree) : Saturated (.node j t) :=
  ⟨h.1.trans (included ..), fun a ha b hb => included _ _ (h.2 a ha b hb)⟩

private theorem within_period (t : Tree) : I ⊆ deck (attach block t) := by
  intro a ha
  exact included _ _ (included _ _ (included _ _ (mem_merge.mpr (.inl ha))))

theorem twice_saturated (t : Tree) : Saturated (attach block (attach block t)) := by
  constructor
  · exact within_period _
  · intro a ha b hb
    exact included _ _ (included _ _ (included _ _ (mem_merge.mpr
      (.inr (.inr ⟨a,ha,b,within_period t hb,rfl⟩)))))

private def extra (t j : Tree) := outside (.node j t) \ outside t

private theorem outside_union (t j : Tree) :
    outside t ∪ extra t j = outside (.node j t) := by
  have sub : outside t ⊆ outside (.node j t) :=
    fun _ h => mem_sdiff.mpr ⟨included _ _ (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩
  unfold extra
  ext b
  simp only [mem_union,mem_sdiff]
  exact ⟨fun h => h.elim (fun hb=>sub hb) (·.1),fun h=>by by_cases k : b∈outside t <;> tauto⟩

private theorem extra_spec {t j : Tree} {b : ℕ} (h : b ∈ extra t j) :
    b ∈ deck (.node j t) ∧ b ∉ deck t ∧ b ∉ I := by
  simp only [extra,outside, mem_sdiff] at h
  tauto

private theorem mem_extra {t j : Tree} {b : ℕ} (h : b ∈ deck (.node j t))
    (free : b ∉ deck t) (hh : Saturated t) : b ∈ extra t j := by
  simp only [extra,outside,mem_sdiff]
  exact ⟨⟨h,fun bI=>free (hh.1 bI)⟩,fun w=>free w.1⟩

private theorem fork_membership {j t : Tree} (small : deck j ⊆ I)
    {a b : ℕ} (bI : b∉I) :
    fork a b ∈ deck (.node j t) ↔
      fork a b ∈ deck t ∨ (a∈deck j ∧ b∈deck t) := by
  constructor
  · intro e
    rcases mem_merge.mp e with e|e|⟨v,hv,w,hw,eq⟩
    · exact False.elim (bI (small (children_mem e).2))
    · exact Or.inl e
    · rcases fork_inj eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact Or.inr ⟨hv,hw⟩
      · exact False.elim (bI (small hv))
  · rintro (e|⟨ha,hb⟩)
    · exact included _ _ e
    · exact mem_merge.mpr (.inr (.inr ⟨a,ha,b,hb,rfl⟩))

private theorem extra_card {t j : Tree} (hh : Saturated t) (small : deck j ⊆ I) :
    (extra t j).card = gain t j := by
  let pairs := (deck j).sigma (fun a => available t a)
  let emit := fun p : Sigma (fun _ : ℕ => ℕ) => fork p.1 p.2
  have same : pairs.image emit = extra t j := by
    ext w
    constructor
    · rintro h
      obtain ⟨⟨a,b⟩,pair,rfl⟩ := mem_image.mp h
      obtain ⟨ha,hb⟩ := mem_sigma.mp pair
      obtain ⟨bo,free⟩ := mem_filter.mp hb
      exact mem_extra (mem_merge.mpr (.inr (.inr ⟨a,ha,b,(mem_sdiff.mp bo).1,rfl⟩))) free hh
    · intro h
      obtain ⟨mem,free,big⟩ := extra_spec h
      rcases mem_merge.mp mem with e|e|⟨a,ha,b,hb,rfl⟩
      · exact False.elim (big (small e))
      · exact False.elim (free e)
      · have bI : b ∉ I := fun q => free (hh.2 a (small ha) b q)
        exact mem_image.mpr ⟨⟨a,b⟩,mem_sigma.mpr ⟨ha, mem_filter.mpr ⟨mem_sdiff.mpr ⟨hb,bI⟩,free⟩⟩,rfl⟩
  have inj : Set.InjOn emit (↑pairs) := by
    rintro ⟨a,b⟩ h₁ ⟨c,d⟩ h₂ eq
    rcases fork_inj eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    · exact False.elim ((mem_sdiff.mp (mem_filter.mp (mem_sigma.mp h₁).2).1).2
        (small (mem_sigma.mp h₂).1))
  rw [← same,card_image_of_injOn inj]
  exact card_sigma _ _

/-- The source's upper transfer rule is exact after saturating the small joins. -/
theorem attachment_exact {t j : Tree} (hh : Saturated t) (small : deck j ⊆ I) :
    (outside (.node j t)).card = (outside t).card + gain t j ∧
    ∀ a, (available (.node j t) a).card =
      (if a ∈ deck j then 0 else (available t a).card) + gain t j := by
  have dis : Disjoint (outside t) (extra t j) := disjoint_sdiff_self_right
  constructor
  · rw [← outside_union t j,card_union_of_disjoint dis,extra_card hh small]
  · intro a
    let keep := if a ∈ deck j then ∅ else available t a
    have decomp : available (.node j t) a = keep ∪ extra t j := by
      ext b
      by_cases bo : b ∈ extra t j
      · obtain ⟨hb,free,bI⟩ := extra_spec bo
        simp only [available,mem_filter,mem_union,bo,or_true,iff_true]
        exact ⟨mem_sdiff.mpr ⟨hb,bI⟩, fun h => (fork_membership small bI).mp h |>.elim
          (fun e=>free (children_mem e).2) (fun e=>free e.2)⟩
      · have outs : b ∈ outside (.node j t) ↔ b ∈ outside t := by
          rw [← outside_union t j,mem_union]; tauto
        simp only [available,mem_filter,mem_union,bo,or_false,outs]
        by_cases hO : b ∈ outside t
        · have spec := mem_sdiff.mp hO
          rw [fork_membership small spec.2]
          by_cases ha : a ∈ deck j <;> simp [keep,ha,available,hO,spec.1]
        · by_cases ha : a ∈ deck j <;> simp [keep,ha,available,hO]
    have dk : Disjoint keep (extra t j) := by
      apply dis.mono_left
      dsimp [keep]
      split
      · simp
      · exact filter_subset ..
    rw [decomp,card_union_of_disjoint dk,extra_card hh small]
    by_cases ha : a∈deck j <;> simp [keep,ha]

def period (t : Tree) := attach block t

theorem period_saturated {t : Tree} (h : Saturated t) : Saturated (period t) :=
  saturated_step (saturated_step (saturated_step (saturated_step h _) _) _) _

private theorem deckL : deck L = {0} := by decide
private theorem deckC : deck C = {0,1} := by decide
private theorem smallL : deck L ⊆ I := by decide
private theorem smallC : deck C ⊆ I := by decide
private theorem zeroI : 0 ∈ I := by decide
private theorem oneI : 1 ∈ I := by decide

private def multiplier (a : ℕ) := if a=0 then 3 else if a=1 then 6 else 8

/-- An exact rank-one period transfer for every saturated input deck. -/
theorem period_step {t : Tree} (h : Saturated t) :
    (outside (period t)).card = (outside t).card + 8 * gain t G ∧
      gain (period t) G = 65 * gain t G := by
  let a := Tree.node G t
  let b := Tree.node L a
  let c := Tree.node C b
  let d := Tree.node L c
  let q := gain t G
  have ha : Saturated a := saturated_step h _
  have hb : Saturated b := saturated_step ha _
  have hc : Saturated c := saturated_step hb _
  have ua := attachment_exact h (j:=G) (fun _ e => e)
  have ub := attachment_exact ha (j:=L) smallL
  have uc := attachment_exact hb (j:=C) smallC
  have ud := attachment_exact hc (j:=L) smallL
  have va (x) (hx : x ∈ I) : (available a x).card = q := by
    simpa [a,q,hx] using ua.2 x
  have gb : gain a L = q := by simpa [gain,deckL] using va 0 zeroI
  have vb (x) (hx : x ∈ I) : (available b x).card = (if x=0 then 1 else 2)*q := by
    change (available (.node L a) x).card = _
    rw [ub.2,gb,va _ hx,deckL]
    by_cases he : x=0 <;> simp [he]; omega
  have gc : gain b C = 3*q := by
    simp [gain,deckC,vb 0 zeroI,vb 1 oneI]; omega
  have vc (x) (hx : x ∈ I) : (available c x).card = (if x=0 ∨ x=1 then 3 else 5)*q := by
    change (available (.node C b) x).card = _
    rw [uc.2,gc,vb _ hx,deckC]
    by_cases h0 : x=0 <;> by_cases h1 : x=1 <;> simp [h0,h1]; omega
  have gd : gain c L = 3*q := by simpa [gain,deckL] using vc 0 zeroI
  have vd (x) (hx : x ∈ I) : (available d x).card = multiplier x*q := by
    change (available (.node L c) x).card = _
    rw [ud.2,gd,vc _ hx,deckL]
    by_cases h0 : x=0 <;> by_cases h1 : x=1 <;> simp [multiplier,h0,h1] <;> omega
  constructor
  · change (outside (.node L c)).card = _
    have v₁ : (outside a).card = (outside t).card + q := ua.1
    have v₂ : (outside b).card = (outside a).card + q := by simpa [b,gb] using ub.1
    have v₃ : (outside c).card = (outside b).card + 3*q := by simpa [c,gc] using uc.1
    rw [ud.1,gd,v₃,v₂,v₁]
    change _ = _ + 8*q
    omega
  · change (∑ x ∈ I,(available d x).card) = 65*q
    rw [sum_congr rfl vd, ← sum_mul]
    have hc65 : (∑ x ∈ I, multiplier x) = 65 := by decide +kernel
    rw [hc65]

/-- After the two initial periods, every seed follows the same exact affine recurrence. -/
theorem pump (t : Tree) (k : ℕ) :
    let u := period (period t)
    gain (period^[k] u) G = 65^k * gain u G ∧
      8*(outside (period^[k] u)).card + gain u G =
        8*(outside u).card + 65^k * gain u G := by
  let u := period (period t)
  change gain (period^[k] u) G = 65^k * gain u G ∧ _
  have sat (i : ℕ) : Saturated (period^[i] u) := by
    induction i with
    | zero => exact twice_saturated t
    | succ i ih => simpa [Function.iterate_succ_apply'] using period_saturated ih
  induction k with
  | zero => simp
  | succ k ih =>
    have step := period_step (sat k)
    rw [Function.iterate_succ_apply',step.1,step.2,ih.1,pow_succ]
    constructor <;> nlinarith only [ih.2]

private theorem cardinal {t : Tree} (h : Saturated t) :
    (deck t).card = (outside t).card + 9 := by
  have hi : I.card = 9 := by decide
  have c := card_sdiff_add_card_eq_card h.1
  simpa [outside,hi] using c.symm

/-- The leading coefficient for a repeatedly pumped finite seed is explicitly rational. -/
theorem root_period_limit (t : Tree) :
    let u := period (period t)
    Filter.Tendsto (fun k : ℕ => ((deck (period^[k] u)).card : ℝ)/(65:ℝ)^(k+2))
      Filter.atTop (nhds ((gain u G : ℝ) / (8*65^2))) := by
  let u := period (period t)
  let A : ℝ := (8 * (deck u).card : ℝ) - gain u G
  have hu : Saturated u := twice_saturated t
  have hs (k : ℕ) : Saturated (period^[k] u) := by
    induction k with
    | zero => exact hu
    | succ k ih => simpa [Function.iterate_succ_apply'] using period_saturated ih
  have ident (k : ℕ) : ((deck (period^[k] u)).card : ℝ)/(65:ℝ)^(k+2) =
      (gain u G : ℝ)/(8*65^2) + (A/(8*65^2))*(65⁻¹:ℝ)^k := by
    obtain ⟨_,h⟩ := pump t k
    have e : (8 * (outside (period^[k] u)).card : ℝ) + gain u G =
        8*(outside u).card + (65:ℝ)^k*gain u G := by exact_mod_cast h
    rw [cardinal (hs k)]
    dsimp [A]
    rw [cardinal hu]
    push_cast
    rw [pow_add,inv_pow]
    field_simp
    linarith
  have vanish := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 65⁻¹) (by norm_num : (65⁻¹:ℝ)<1)).const_mul (A/(8*65^2))
  have lim := Filter.Tendsto.const_add ((gain u G : ℝ)/(8*65^2)) vanish
  change Filter.Tendsto (fun k : ℕ => ((deck (period^[k] u)).card : ℝ)/(65:ℝ)^(k+2)) _ _
  simp_rw [ident]
  simpa using lim

private theorem period_size (t : Tree) : leaves (period t) = 10+leaves t := by
  change 1+(2+(1+(6+leaves t)))=10+leaves t
  omega

private theorem iterate_size (t : Tree) (k : ℕ) :
    leaves (period^[k] t) = 10*k+leaves t := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply',period_size,ih]; omega

private theorem below_max (t : Tree) (hn : 10≤leaves t) :
    ((deck t).card : ℝ) ≤ extremal (leaves t) := by
  apply le_csSup (a:=((deck t).card : ℝ)) (s:={y : ℝ | ∃ u, leaves u=leaves t ∧ y=(deck u).card})
  · refine ⟨p^(leaves t),?_⟩
    rintro _ ⟨u,size,rfl⟩
    have cap := count_of_valid (all_valid base_valid u (size ▸ hn) firstRow first_mem)
    rw [size] at cap
    linarith [pow_nonneg p_pos.le (leaves t)]
  · exact ⟨t,rfl,rfl⟩

/-- A finite seed supplies an exact lower certificate for any extremal residue limit. -/
theorem lower_residue (t : Tree) (b j : ℕ) (size : leaves t=10*b+j)
    (c : ℝ) (h : Filter.Tendsto (fun k : ℕ => extremal (10*k+j)/(65:ℝ)^k)
      Filter.atTop (nhds c)) :
    (gain (period (period t)) G : ℝ)/(8*65^2)/(65:ℝ)^b ≤ c := by
  let u := period (period t)
  have hl := (root_period_limit t).div_const ((65:ℝ)^b)
  have hr := (Filter.tendsto_add_atTop_iff_nat (2+b)).mpr h
  apply le_of_tendsto_of_tendsto' hl hr
  intro k
  change ((deck (period^[k] u)).card : ℝ)/(65:ℝ)^(k+2)/(65:ℝ)^b ≤
    extremal (10*(k+(2+b))+j)/(65:ℝ)^(k+(2+b))
  have sz : leaves (period^[k] u)=10*(k+(2+b))+j := by
    rw [iterate_size]; dsimp [u]; rw [period_size,period_size,size]; omega
  have w := below_max (period^[k] u) (by rw [sz]; omega)
  rw [sz] at w
  rw [div_div, ← pow_add, Nat.add_assoc]
  exact div_le_div_of_nonneg_right w (by positivity)

end LeafGrowth.ResidueConstants
