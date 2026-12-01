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


theorem phase_lengths (n l m d : ℕ) :
    l+m=n ∧ m+d=n ↔ m≤n ∧ l=n-m ∧ d=n-m := by
  sorry

theorem history_pair_count (n m : ℕ) :
    (history n m).count Step.pair = m := by
  sorry

theorem history_injective (n : ℕ) : Function.Injective (history n) := by
  sorry

theorem calibrated_weight (r t p a : ℝ) (n m : ℕ)
    (hm : m≤n) (hc : t*a=(r*p)^2) :
    pathWeight r t p a n m = commonWeight r t p n := by
  sorry

theorem geometric_weight (r t p a ρ : ℝ) (n m : ℕ)
    (hm : m≤n) (hc : t*a=(r*p)^2*ρ) :
    pathWeight r t p a n m = commonWeight r t p n * ρ^m := by
  sorry

theorem concrete_weight (n m : ℕ) (hm : m≤n) :
    pathWeight (1/2) (1/8) (1/4) (1/8) n m =
      (7/32 : ℝ) * (1/8 : ℝ)^(2*n) := by
  sorry

theorem emission_normalization :
    (4 : ℝ)*(1/8) + 12*(1/24) = 1 ∧
      (0:ℝ)<1/8 ∧ (0:ℝ)<1/24 ∧ (4:ℝ)*(1/4)=1 := by
  sorry

theorem concrete_weight_positive (n : ℕ) :
    (0:ℝ) < (7/32 : ℝ)*(1/8 : ℝ)^(2*n) := by
  sorry

theorem constant_posterior (n : ℕ) (S : Finset ℕ) (c : ℝ) (hc : c≠0) :
    posterior n (fun _ => c) S = (S.card : ℝ)/(n+1) := by
  sorry

theorem concrete_posterior (n : ℕ) (S : Finset ℕ)
    (hS : S ⊆ range (n+1)) :
    posterior n (pathWeight (1/2) (1/8) (1/4) (1/8) n) S =
      (S.card : ℝ)/(n+1) := by
  sorry

theorem match_cells_card (n m : ℕ) : (matchCells n m).card=m := by
  sorry

theorem match_cells_disjoint (n m k : ℕ) (hm : m≤n) (hk : k≤n) (hne : m≠k) :
    Disjoint (matchCells n m) (matchCells n k) := by
  sorry

theorem match_union_card (n : ℕ) (S : Finset ℕ) (hS : S ⊆ range (n+1)) :
    (matchUnion n S).card = ∑ m∈S, m := by
  sorry

@[simp] theorem triangular_zero : triangular 0=0 := by
  sorry

@[simp] theorem triangular_succ (q : ℕ) : triangular (q+1)=triangular q+q := by
  sorry

theorem triangular_formula (q : ℕ) : 2*triangular q+q=q*q := by
  sorry

theorem sum_ge_triangular (S : Finset ℕ) : triangular S.card ≤ ∑ m∈S, m := by
  sorry

theorem retained_set_lower_bound (n : ℕ) (W : Finset (ℕ × ℕ)) (S : Finset ℕ)
    (hS : S ⊆ range (n+1)) (hkeep : ∀m∈S, matchCells n m ⊆ W) :
    triangular S.card ≤ W.card := by
  sorry

theorem mask_lower_bound (n : ℕ) (W : Finset (ℕ × ℕ)) :
    triangular (retained n W).card ≤ W.card := by
  sorry

theorem sharp_mask (n q : ℕ) (hq : 1≤q) (hqn : q≤n+1) :
    retained n (matchUnion n (range q)) = range q ∧
      (matchUnion n (range q)).card = triangular q := by
  sorry

theorem mass_and_cells (n : ℕ) (W : Finset (ℕ × ℕ)) :
    posterior n (pathWeight (1/2) (1/8) (1/4) (1/8) n) (retained n W) =
      ((retained n W).card : ℝ)/(n+1) ∧
    (retained n W).card * (retained n W).card ≤
      2*W.card+(retained n W).card := by
  sorry

theorem conditioned_tv_exact (N q : ℝ) (hq : 0<q) (hqn : q≤N) :
    conditionedTV N q = 1-q/N := by
  sorry

theorem robust_mass_count (n : ℕ) (S : Finset ℕ) (w : ℕ→ℝ)
    (L U p : ℝ) (hS : S ⊆ range (n+1)) (hp : 0≤p)
    (hlo : ∀m∈range (n+1), L≤w m)
    (hhi : ∀m∈range (n+1), w m≤U)
    (hcover : p*(∑m∈range (n+1),w m) ≤ ∑m∈S,w m) :
    p*L*(n+1) ≤ U*S.card := by
  sorry

theorem geometric_sum_identity (ρ : ℝ) (q : ℕ) :
    (1-ρ)*geometricSum ρ q = 1-ρ^q := by
  sorry

theorem geometric_sum_positive (ρ : ℝ) (hρ : 0≤ρ) (n : ℕ) :
    0<geometricSum ρ (n+1) := by
  sorry

end PosteriorMaskChallenge
