module
public import NeighborGradient
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Hyperboloid

@[expose] public noncomputable section
namespace NeighborGradient
open DecoderFibres.NJ

abbrev Curve := ℝ → Table ℝ
def TableDeriv (d : Curve) (v : Table ℝ) (x : ℝ) :=
  ∀ i j, HasDerivAt (fun t=>d t i j) (v i j) x

private theorem sum_list {I : Type*} (l : List I) (f : I→ℝ→ℝ) (v : I→ℝ) (x : ℝ)
    (h : ∀ i,HasDerivAt (f i) (v i) x) :
    HasDerivAt (fun t=>(l.map fun i=>f i t).sum) (l.map v).sum x := by
  induction l with
  | nil => simpa using hasDerivAt_const x (0:ℝ)
  | cons a l ih => simpa using (h a).fun_add ih

theorem total_deriv {d : Curve} {v : Table ℝ} {x} (hd : TableDeriv d v x) (live i) :
    HasDerivAt (fun t=>total live (d t) i) (total live v i) x := sum_list _ _ _ _ (hd i)

theorem score_deriv {d : Curve} {v : Table ℝ} {x} (hd : TableDeriv d v x) (live p) :
    HasDerivAt (fun t=>score live (d t) p) (score live v p) x := by
  simp only [score,Rat.smul_def]
  exact (((hd _ _).const_mul _).sub (total_deriv hd _ _)).sub (total_deriv hd _ _)

theorem reduce_deriv {d : Curve} {v : Table ℝ} {x} (hd : TableDeriv d v x) (p u) :
    TableDeriv (fun t=>reduce (d t) p u) (reduce v p u) x := by
  intro i j
  simp only [reduce,Rat.smul_def]
  split_ifs <;> first | exact hasDerivAt_const _ _ | exact (hd _ _) |
    exact (((hd _ _).add (hd _ _)).sub (hd _ _)).const_mul _

theorem limb_deriv {d : Curve} {v : Table ℝ} {x} (hd : TableDeriv d v x) (live a b) :
    HasDerivAt (fun t=>limb live (d t) a b) (limb live v a b) x := by
  simp only [limb,Rat.smul_def]
  exact ((hd _ _).add (((total_deriv hd _ _).sub (total_deriv hd _ _)).const_mul _)).const_mul _

theorem last_deriv {d : Curve} {v : Table ℝ} {x} (hd : TableDeriv d v x) (a b c) :
    HasDerivAt (fun t=>lastLimb (d t) a b c) (lastLimb v a b c) x := by
  simp only [lastLimb,Rat.smul_def]
  exact (((hd _ _).add (hd _ _)).sub (hd _ _)).const_mul _

/-- Scalar output of a history. The history is chronological, so branch
likelihoods can use the same trace and limb list as ordinary NJ. -/
def walk (β : ℝ) (reward : List Pair→ℝ) : ℕ→List Pair→List ℕ→ℕ→Table ℝ→ℝ
  | 0,rev,_,_,_ => reward rev.reverse
  | k+1,rev,live,u,d =>
    let s := (pairs live).toFinset
    if s.Nonempty then mix s β (score live d)
      (fun p=>walk β reward k (p::rev) (next live p u) (u+1) (reduce d p u))
    else reward rev.reverse

def walkTangent (β : ℝ) (reward derivReward : List Pair→ℝ) :
    ℕ→List Pair→List ℕ→ℕ→Table ℝ→Table ℝ→ℝ
  | 0,rev,_,_,_,_ => derivReward rev.reverse
  | k+1,rev,live,u,d,v =>
    let s := (pairs live).toFinset
    if s.Nonempty then tangent s β (score live d)
      (fun p=>walk β reward k (p::rev) (next live p u) (u+1) (reduce d p u))
      (score live v)
      (fun p=>walkTangent β reward derivReward k (p::rev) (next live p u) (u+1)
        (reduce d p u) (reduce v p u))
    else derivReward rev.reverse

/-- The directional derivative follows all cherry choices with their actual
NJ reduced distance matrices, including changes in trace probabilities. -/
theorem walk_deriv (β : ℝ) (reward : List Pair→ℝ→ℝ) (vReward : List Pair→ℝ) (x : ℝ)
    (hr : ∀ trace,HasDerivAt (reward trace) (vReward trace) x) (k rev live u)
    (d : Curve) (v : Table ℝ) (hd : TableDeriv d v x) :
    HasDerivAt (fun t=>walk β (fun trace=>reward trace t) k rev live u (d t))
      (walkTangent β (fun trace=>reward trace x) vReward k rev live u (d x) v) x := by
  induction k generalizing rev live u d v with
  | zero => exact hr _
  | succ k ih =>
    simp only [walk,walkTangent]
    split_ifs with h
    · exact hasDerivAt_mix _ h β x _ _ _ _ (fun _ _=>score_deriv hd _ _)
        (fun p _=>ih _ _ _ _ _ (reduce_deriv hd p u))
    · exact hr _

theorem hyperbolic_distance_deriv {g : ℝ→ℝ} {w x : ℝ} (h : HasDerivAt g w x) (distinct : 1<g x) :
    HasDerivAt (fun t=>Real.arcosh (g t)) (w/Real.sqrt ((g x)^2-1)) x := by
  exact ((Real.hasDerivAt_arcosh distinct).comp x h).congr_deriv (by rw [div_eq_mul_inv,mul_comm])

/-- Hyperboloid coordinates use positive time and the form time product minus
the Euclidean spatial inner product (sectional curvature −1). -/
def gram {m : ℕ} (t : ℕ→ℝ) (z : ℕ→Fin m→ℝ) (i j : ℕ) :=
  t i*t j-∑ k,z i k*z j k

def distances {m : ℕ} (t : ℕ→ℝ) (z : ℕ→Fin m→ℝ) : Table ℝ := fun i j =>
  if i=j then 0 else Real.arcosh (gram t z i j)

def gramTangent {m : ℕ} (t dt : ℕ→ℝ) (z dz : ℕ→Fin m→ℝ) (i j : ℕ) :=
  dt i*t j+t i*dt j-∑ k,(dz i k*z j k+z i k*dz j k)

def distanceTangent {m : ℕ} (t dt : ℕ→ℝ) (z dz : ℕ→Fin m→ℝ) : Table ℝ := fun i j =>
  if i=j then 0 else gramTangent t dt z dz i j / Real.sqrt ((gram t z i j)^2-1)

theorem embedding_deriv {m : ℕ} (x : ℝ) (t : ℝ→ℕ→ℝ) (z : ℝ→ℕ→Fin m→ℝ)
    (dt : ℕ→ℝ) (dz : ℕ→Fin m→ℝ) (ht : ∀ i,HasDerivAt (fun s=>t s i) (dt i) x)
    (hz : ∀ i k,HasDerivAt (fun s=>z s i k) (dz i k) x)
    (separated : ∀ i j,i≠j→1<gram (t x) (z x) i j) :
    TableDeriv (fun s=>distances (t s) (z s)) (distanceTangent (t x) dt (z x) dz) x := by
  intro i j
  simp only [distances,distanceTangent]
  split_ifs with h
  · exact hasDerivAt_const _ _
  · apply hyperbolic_distance_deriv (g:=fun s=>gram (t s) (z s) i j) _ (separated i j h)
    exact ((ht i).mul (ht j)).sub (HasDerivAt.fun_sum (fun k _=>(hz i k).mul (hz j k)))

end NeighborGradient
