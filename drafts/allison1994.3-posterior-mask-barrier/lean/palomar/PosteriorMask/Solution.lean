import Mathlib

noncomputable section
open Finset
namespace PosteriorMaskChallenge

/-- The instruction word is left-only, paired, then right-only. -/
inductive Step where
  | left | pair | right
  deriving DecidableEq

def history (n m : ℕ) : List Step :=
  List.replicate (n-m) Step.left ++ List.replicate m Step.pair ++
    List.replicate (n-m) Step.right

def phaseWeight (r t p a : ℝ) (l m d : ℕ) : ℝ :=
  (1-r) * (r*p)^l * (1-t) * (t*a)^m * (1-r) * (r*p)^d

def pathWeight (r t p a : ℝ) (n m : ℕ) : ℝ :=
  phaseWeight r t p a (n-m) m (n-m)

def commonWeight (r t p : ℝ) (n : ℕ) : ℝ :=
  (1-r)^2 * (1-t) * (r*p)^(2*n)

def posterior (n : ℕ) (w : ℕ → ℝ) (S : Finset ℕ) : ℝ :=
  (∑ m ∈ S, w m) / (∑ m ∈ range (n+1), w m)

/-- M-state DP cells at the ends of paired emission steps. -/
def matchCells (n m : ℕ) : Finset (ℕ × ℕ) :=
  (range m).image (fun j => (n-m+j+1, j+1))

def matchUnion (n : ℕ) (S : Finset ℕ) : Finset (ℕ × ℕ) :=
  S.biUnion (matchCells n)

/-- Other state layers are left unrestricted, which only helps a mask. -/
def retained (n : ℕ) (W : Finset (ℕ × ℕ)) : Finset ℕ :=
  (range (n+1)).filter (fun m => matchCells n m ⊆ W)

def triangular (q : ℕ) : ℕ := ∑ m ∈ range q, m

def geometricSum (ρ : ℝ) (q : ℕ) : ℝ := ∑ m ∈ range q, ρ^m

/-- The two groups in the half-L1 distance from uniform to conditioning on q states. -/
def conditionedTV (N q : ℝ) : ℝ :=
  (q * |1/q-1/N| + (N-q)*|1/N|) / 2



/-- Equal observed lengths characterize the phase lengths, including zero blocks. -/
theorem phase_lengths (n l m d : ℕ) :
    l+m=n ∧ m+d=n ↔ m≤n ∧ l=n-m ∧ d=n-m := by omega

/-- Counting pair instructions also proves that the displayed histories are distinct. -/
theorem history_pair_count (n m : ℕ) :
    (history n m).count Step.pair = m := by
  simp [history, List.count_replicate, beq_iff_eq]

theorem history_injective (n : ℕ) : Function.Injective (history n) := by
  intro a b h
  have h' := congrArg (List.count Step.pair) h
  simpa only [history_pair_count] using h'

/-- Direct multiplication of raw transition/emission factors, not an assumed posterior. -/
theorem calibrated_weight (r t p a : ℝ) (n m : ℕ)
    (hm : m≤n) (hc : t*a=(r*p)^2) :
    pathWeight r t p a n m = commonWeight r t p n := by
  unfold pathWeight phaseWeight commonWeight
  rw [hc, ← pow_mul]
  have he : (n-m) + 2*m + (n-m) = 2*n := by omega
  calc
    (1-r)*(r*p)^(n-m)*(1-t)*(r*p)^(2*m)*(1-r)*(r*p)^(n-m)
        = (1-r)^2*(1-t)*((r*p)^(n-m)*(r*p)^(2*m)*(r*p)^(n-m)) := by ring
    _ = (1-r)^2*(1-t)*(r*p)^((n-m)+2*m+(n-m)) := by
      rw [← pow_add, ← pow_add]
    _ = (1-r)^2*(1-t)*(r*p)^(2*n) := by rw [he]

/-- The entire geometric departure from calibration, from raw phase factors. -/
theorem geometric_weight (r t p a ρ : ℝ) (n m : ℕ)
    (hm : m≤n) (hc : t*a=(r*p)^2*ρ) :
    pathWeight r t p a n m = commonWeight r t p n * ρ^m := by
  unfold pathWeight phaseWeight commonWeight
  rw [hc, mul_pow ((r*p)^2) ρ m, ← pow_mul]
  have he : (n-m)+2*m+(n-m)=2*n := by omega
  calc
    (1-r)*(r*p)^(n-m)*(1-t)*((r*p)^(2*m)*ρ^m)*(1-r)*(r*p)^(n-m)
        = ((1-r)^2*(1-t)*((r*p)^(n-m)*(r*p)^(2*m)*(r*p)^(n-m)))*ρ^m := by ring
    _ = ((1-r)^2*(1-t)*(r*p)^((n-m)+2*m+(n-m)))*ρ^m := by
      rw [← pow_add, ← pow_add]
    _ = ((1-r)^2*(1-t)*(r*p)^(2*n))*ρ^m := by rw [he]

/-- Fixed probabilities: r=1/2; t=1/8; single A emission 1/4; paired AA emission 1/8. -/
theorem concrete_weight (n m : ℕ) (hm : m≤n) :
    pathWeight (1/2) (1/8) (1/4) (1/8) n m =
      (7/32 : ℝ) * (1/8 : ℝ)^(2*n) := by
  rw [calibrated_weight _ _ _ _ _ _ hm (by norm_num)]
  norm_num [commonWeight]

/-- The emission table has positive equal-pair and unequal-pair probabilities. -/
theorem emission_normalization :
    (4 : ℝ)*(1/8) + 12*(1/24) = 1 ∧
      (0:ℝ)<1/8 ∧ (0:ℝ)<1/24 ∧ (4:ℝ)*(1/4)=1 := by norm_num

theorem concrete_weight_positive (n : ℕ) :
    (0:ℝ) < (7/32 : ℝ)*(1/8 : ℝ)^(2*n) := by positivity

/-- A constant positive raw weight normalizes to the uniform finite posterior. -/
theorem constant_posterior (n : ℕ) (S : Finset ℕ) (c : ℝ) (hc : c≠0) :
    posterior n (fun _ => c) S = (S.card : ℝ)/(n+1) := by
  simp only [posterior, Finset.sum_const, nsmul_eq_mul, Finset.card_range]
  push_cast
  have hN : (n : ℝ)+1≠0 := by positivity
  field_simp [hc, hN]
  <;> ring

/-- The actual calibrated path probabilities give the stated retained mass. -/
theorem concrete_posterior (n : ℕ) (S : Finset ℕ)
    (hS : S ⊆ range (n+1)) :
    posterior n (pathWeight (1/2) (1/8) (1/4) (1/8) n) S =
      (S.card : ℝ)/(n+1) := by
  have hs : ∀ m∈S, pathWeight (1/2) (1/8) (1/4) (1/8) n m =
      (7/32 : ℝ)*(1/8 : ℝ)^(2*n) := by
    intro m hm
    exact concrete_weight n m (by have := mem_range.mp (hS hm); omega)
  have ht : ∀ m∈range (n+1), pathWeight (1/2) (1/8) (1/4) (1/8) n m =
      (7/32 : ℝ)*(1/8 : ℝ)^(2*n) := by
    intro m hm
    exact concrete_weight n m (by have := mem_range.mp hm; omega)
  unfold posterior
  rw [Finset.sum_congr rfl hs, Finset.sum_congr rfl ht]
  exact constant_posterior n S _ (ne_of_gt (concrete_weight_positive n))

theorem match_cells_card (n m : ℕ) : (matchCells n m).card=m := by
  have hi : Function.Injective (fun j : ℕ => (n-m+j+1,j+1)) := by
    intro j k h
    have := congrArg Prod.snd h
    simp only [Prod.snd] at this
    omega
  unfold matchCells
  rw [Finset.card_image_of_injective _ hi, Finset.card_range]

/-- Different histories have disjoint M-state cells, even though gap-state cells overlap. -/
theorem match_cells_disjoint (n m k : ℕ) (hm : m≤n) (hk : k≤n) (hne : m≠k) :
    Disjoint (matchCells n m) (matchCells n k) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨i, hi, hix⟩ := Finset.mem_image.mp hx
  obtain ⟨j, hj, hjx⟩ := Finset.mem_image.mp hy
  have he := hix.trans hjx.symm
  have h1 := congrArg Prod.fst he
  have h2 := congrArg Prod.snd he
  simp only [Prod.fst, Prod.snd] at h1 h2
  apply hne
  omega

theorem match_union_card (n : ℕ) (S : Finset ℕ) (hS : S ⊆ range (n+1)) :
    (matchUnion n S).card = ∑ m∈S, m := by
  unfold matchUnion
  rw [Finset.card_biUnion]
  · exact Finset.sum_congr rfl (fun m _ => match_cells_card n m)
  · intro m hm k hk hne
    exact match_cells_disjoint n m k
      (by have := mem_range.mp (hS hm); omega)
      (by have := mem_range.mp (hS hk); omega) hne

@[simp] theorem triangular_zero : triangular 0=0 := by simp [triangular]
@[simp] theorem triangular_succ (q : ℕ) : triangular (q+1)=triangular q+q := by
  simp [triangular, Finset.sum_range_succ]

/-- A subtraction-free expression for q(q-1)/2, also covering q=0. -/
theorem triangular_formula (q : ℕ) : 2*triangular q+q=q*q := by
  induction q with
  | zero => simp
  | succ q ih => rw [triangular_succ]; nlinarith

/-- Among q distinct nonnegative integers, the first q have the least sum. -/
theorem sum_ge_triangular (S : Finset ℕ) : triangular S.card ≤ ∑ m∈S, m := by
  suffices h : ∀ q : ℕ, ∀ T : Finset ℕ, T.card=q → triangular q≤∑m∈T,m from
    h S.card S rfl
  intro q
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro T hT
    by_cases hn : T.Nonempty
    · let M := T.max' hn
      have hM : M∈T := Finset.max'_mem T hn
      have he : (T.erase M).card+1=q := by
        have := Finset.card_erase_of_mem hM
        have := Finset.card_pos.mpr hn
        omega
      have hsmall : (T.erase M).card<q := by omega
      have hind := ih (T.erase M).card hsmall (T.erase M) rfl
      have hbound : q≤M+1 := by
        calc
          q=T.card := hT.symm
          _≤(range (M+1)).card := Finset.card_le_card (by
            intro k hk
            exact mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' T k hk)))
          _=M+1 := card_range _
      have hs := Finset.sum_erase_add (s:=T) (f:=fun m:ℕ=>m) hM
      rw [← he, triangular_succ]
      omega
    · have hz : T=∅ := Finset.not_nonempty_iff_eq_empty.mp hn
      subst T
      simp only [card_empty] at hT
      subst q
      simp

/-- This version also applies when gap layers suppress additional histories. -/
theorem retained_set_lower_bound (n : ℕ) (W : Finset (ℕ × ℕ)) (S : Finset ℕ)
    (hS : S ⊆ range (n+1)) (hkeep : ∀m∈S, matchCells n m ⊆ W) :
    triangular S.card ≤ W.card := by
  have hu : matchUnion n S ⊆ W := by
    intro x hx
    obtain ⟨m,hm,hxm⟩ := Finset.mem_biUnion.mp hx
    exact hkeep m hm hxm
  calc
    triangular S.card ≤ ∑m∈S,m := sum_ge_triangular S
    _ = (matchUnion n S).card := (match_union_card n S hS).symm
    _ ≤ W.card := Finset.card_le_card hu

/-- Exact arbitrary-mask lower bound in the actual M-state lattice. -/
theorem mask_lower_bound (n : ℕ) (W : Finset (ℕ × ℕ)) :
    triangular (retained n W).card ≤ W.card := by
  have hS : retained n W ⊆ range (n+1) := Finset.filter_subset _ _
  have hu : matchUnion n (retained n W) ⊆ W := by
    intro x hx
    obtain ⟨m, hm, hxm⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_filter.mp hm).2 hxm
  calc
    triangular (retained n W).card ≤ ∑m∈retained n W,m := sum_ge_triangular _
    _ = (matchUnion n (retained n W)).card := (match_union_card n _ hS).symm
    _ ≤ W.card := Finset.card_le_card hu

/-- For every 1≤q≤n+1, exactly q histories are retained by a smallest match mask. -/
theorem sharp_mask (n q : ℕ) (hq : 1≤q) (hqn : q≤n+1) :
    retained n (matchUnion n (range q)) = range q ∧
      (matchUnion n (range q)).card = triangular q := by
  have hS : range q ⊆ range (n+1) := Finset.range_mono hqn
  constructor
  · ext m
    constructor
    · intro hm
      obtain ⟨hmn, hsub⟩ := Finset.mem_filter.mp hm
      by_contra hmout
      have hmpos : 0 < m := by
        have := Nat.le_of_not_lt (fun h => hmout (mem_range.mpr h))
        omega
      have hc : (n-m+1,1) ∈ matchCells n m := by
        exact mem_image.mpr ⟨0,mem_range.mpr hmpos,by simp⟩
      have hu := hsub hc
      obtain ⟨k,hk,hcell⟩ := mem_biUnion.mp hu
      have hneq : m≠k := by
        intro he
        subst k
        exact hmout hk
      have hd := match_cells_disjoint n m k
        (by have := mem_range.mp hmn; omega)
        (by have := mem_range.mp (hS hk); omega) hneq
      exact (Finset.disjoint_left.mp hd) hc hcell
    · intro hm
      apply mem_filter.mpr
      refine ⟨hS hm, ?_⟩
      intro x hx
      exact mem_biUnion.mpr ⟨m,hm,hx⟩
  · rw [match_union_card n (range q) hS]
    rfl

/-- Posterior coverage and the exact quadratic cell constraint hold together. -/
theorem mass_and_cells (n : ℕ) (W : Finset (ℕ × ℕ)) :
    posterior n (pathWeight (1/2) (1/8) (1/4) (1/8) n) (retained n W) =
      ((retained n W).card : ℝ)/(n+1) ∧
    (retained n W).card * (retained n W).card ≤
      2*W.card+(retained n W).card := by
  constructor
  · exact concrete_posterior n _ (Finset.filter_subset _ _)
  · have hl := mask_lower_bound n W
    have ht := triangular_formula (retained n W).card
    omega

/-- Half-L1 truncation error is exactly the discarded posterior mass. -/
theorem conditioned_tv_exact (N q : ℝ) (hq : 0<q) (hqn : q≤N) :
    conditionedTV N q = 1-q/N := by
  have hN : 0<N := lt_of_lt_of_le hq hqn
  have hdiff : 0≤1/q-1/N := by
    have := one_div_le_one_div_of_le hq hqn
    linarith
  unfold conditionedTV
  rw [abs_of_nonneg hdiff, abs_of_pos (one_div_pos.mpr hN)]
  field_simp [ne_of_gt hq, ne_of_gt hN]
  <;> ring

/-- A likelihood perturbation with bounded positive weight ratio still forces many histories. -/
theorem robust_mass_count (n : ℕ) (S : Finset ℕ) (w : ℕ→ℝ)
    (L U p : ℝ) (hS : S ⊆ range (n+1)) (hp : 0≤p)
    (hlo : ∀m∈range (n+1), L≤w m)
    (hhi : ∀m∈range (n+1), w m≤U)
    (hcover : p*(∑m∈range (n+1),w m) ≤ ∑m∈S,w m) :
    p*L*(n+1) ≤ U*S.card := by
  have hlow := Finset.sum_le_sum hlo
  have hupp := Finset.sum_le_sum (fun m hm => hhi m (hS hm))
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_range] at hlow hupp
  push_cast at hlow
  have hm := mul_le_mul_of_nonneg_left hlow hp
  nlinarith

/-- Exact finite geometric normalizer; no convergence premise is needed. -/
theorem geometric_sum_identity (ρ : ℝ) (q : ℕ) :
    (1-ρ)*geometricSum ρ q = 1-ρ^q := by
  induction q with
  | zero => simp [geometricSum]
  | succ q ih =>
    simp only [geometricSum, Finset.sum_range_succ] at *
    rw [pow_succ]
    nlinarith

/-- An exact positive geometric normalizer contains its m=0 term. -/
theorem geometric_sum_positive (ρ : ℝ) (hρ : 0≤ρ) (n : ℕ) :
    0<geometricSum ρ (n+1) := by
  have h := Finset.single_le_sum (f:=fun m:ℕ => ρ^m)
    (fun m _ => pow_nonneg hρ m) (show 0 ∈ range (n+1) by simp)
  simp only [pow_zero] at h
  exact lt_of_lt_of_le zero_lt_one h


end PosteriorMaskChallenge
