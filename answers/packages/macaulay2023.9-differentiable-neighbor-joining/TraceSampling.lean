module
public import NJTraceGradient

@[expose] public noncomputable section
namespace NeighborGradient
open Finset DecoderFibres.NJ
variable {ι : Type*}

theorem mix_add (s : Finset ι) (β : ℝ) (q a b : ι→ℝ) :
    mix s β q (fun i=>a i+b i) = mix s β q a+mix s β q b := by
  simp only [mix_eq,mul_add,sum_add_distrib]

theorem mix_scale (s : Finset ι) (β : ℝ) (q a : ι→ℝ) (c : ℝ) :
    mix s β q (fun i=>c*a i) = c*mix s β q a := by
  simp only [mix_eq,mul_sum]; exact sum_congr rfl (fun _ _=>by ring)

theorem mix_const (s : Finset ι) (h : s.Nonempty) (β c : ℝ) (q : ι→ℝ) :
    mix s β q (fun _=>c) = c := by rw [mix_eq,←sum_mul,prob_sum s h,one_mul]

theorem expectation_one (β : ℝ) (k rev live u d) : walk β (fun _=>1) k rev live u d=1 := by
  induction k generalizing rev live u d with
  | zero => rfl
  | succ k ih =>
    simp only [walk,ih]
    split_ifs with h
    · exact mix_const _ h _ _ _
    · rfl

private theorem centered_mix (s : Finset ι) (β a : ℝ) (q v dq dv : ι→ℝ) :
    mix s β q (fun i=>dv i+(a-β*(dq i-mix s β q dq))*v i) =
      tangent s β q v dq dv + a*mix s β q v := by
  let e := mix s β q dq
  have eq : (fun i=>dv i+(a-β*(dq i-e))*v i)=
      (fun i=>(dv i-β*dq i*v i)+(β*e+a)*v i) := funext fun _=>by ring
  change mix s β q (fun i=>dv i+(a-β*(dq i-e))*v i) = _
  rw [eq,mix_add,mix_scale]
  unfold tangent
  dsimp only [e]
  ring

/-- Expectation of a statistic computed along one random, unaltered NJ history.
The running quantity a is the sum of the conditional log-probability derivatives. -/
def sampleGradient (β : ℝ) (reward vr : List Pair→ℝ) :
    ℕ→List Pair→List ℕ→ℕ→Table ℝ→Table ℝ→ℝ→ℝ
  | 0,rev,_,_,_,_,a => vr rev.reverse+a*reward rev.reverse
  | k+1,rev,live,u,d,v,a =>
    let s := (pairs live).toFinset
    let q := score live d
    let dq := score live v
    if s.Nonempty then mix s β q (fun p=>sampleGradient β reward vr k (p::rev) (next live p u) (u+1)
      (reduce d p u) (reduce v p u) (a-β*(dq p-mix s β q dq)))
    else vr rev.reverse+a*reward rev.reverse

theorem sampleGradient_eq (β : ℝ) (reward vr : List Pair→ℝ) (k rev live u d v a) :
    sampleGradient β reward vr k rev live u d v a =
      walkTangent β reward vr k rev live u d v + a*walk β reward k rev live u d := by
  induction k generalizing rev live u d v a with
  | zero => rfl
  | succ k ih =>
    simp only [sampleGradient,walkTangent,walk]
    split_ifs
    · simp only [ih]
      exact centered_mix _ _ _ _ _ _ _
    · rfl

theorem sample_unbiased (β : ℝ) (reward : List Pair→ℝ→ℝ) (vr : List Pair→ℝ) (x : ℝ)
    (hr : ∀ t,HasDerivAt (reward t) (vr t) x) (k rev live u) (d : Curve) (v : Table ℝ)
    (hd : TableDeriv d v x) :
    HasDerivAt (fun s=>walk β (fun t=>reward t s) k rev live u (d s))
      (sampleGradient β (fun t=>reward t x) vr k rev live u (d x) v 0) x := by
  rw [sampleGradient_eq,zero_mul,add_zero]
  exact walk_deriv _ _ _ _ hr _ _ _ _ _ _ hd

end NeighborGradient
