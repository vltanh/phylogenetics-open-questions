import FourLeaf.Smoothing

namespace FourLeaf
open scoped BigOperators

/-- The upper triangle counts each unordered pair exactly once. -/
theorem branchPairs_identity {n : ℕ} (x : Fin n → ℝ) :
    2*branchPairs x = moment x 1^2-moment x 2 := by
  classical
  have hp : ∀ i j : Fin n, x i*x j =
      (if i< j then x i*x j else 0) + (if j< i then x i*x j else 0) +
      (if i=j then x i^2 else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h,not_lt_of_ge h.le,ne_of_lt h]
    · subst j; simp [pow_two]
    · simp [h,not_lt_of_ge h.le,ne_of_gt h]
  have hswap : (∑ i : Fin n, ∑ j : Fin n, if j< i then x i*x j else 0) = branchPairs x := by
    rw [Finset.sum_comm]
    unfold branchPairs
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : i< j <;> simp [h,mul_comm]
  have htotal : (∑ i : Fin n, ∑ j : Fin n, x i*x j) = moment x 1^2 := by
    simp [moment,pow_two,Finset.sum_mul_sum]
  have hdiag : (∑ i : Fin n, ∑ j : Fin n, if i=j then x i^2 else 0) = moment x 2 := by
    simp [moment]
  have hsum := congrArg (fun f : Fin n → Fin n → ℝ => ∑ i, ∑ j, f i j) (funext fun i => funext (hp i))
  simp only [Finset.sum_add_distrib] at hsum
  rw [htotal,hswap,hdiag] at hsum
  change moment x 1^2 = branchPairs x+branchPairs x+moment x 2 at hsum
  linarith

private lemma moment_zeroed {n : ℕ} (x : Fin n → ℝ) (i : Fin n) {q : ℕ} (hq : 0< q) :
    moment (fun j => if j=i then 0 else x j) q = moment x q-x i^q := by
  classical
  have hp : ∀ j, (if j=i then (0:ℝ) else x j)^q = x j^q-(if j=i then x i^q else 0) := by
    intro j; by_cases h : j=i <;> simp [h,ne_of_gt hq]
  simp only [moment,hp,Finset.sum_sub_distrib]
  simp

/-- The binomial factor in the primitive allocation count is exact. -/
theorem choose_two_cast (n : ℕ) :
    2*(n.choose 2 : ℝ) = (n:ℝ)^2-(n:ℝ) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.choose_succ_succ]
    simp only [Nat.choose_one_right,Nat.cast_add,Nat.cast_one]
    push_cast
    nlinarith

/-- Moment formula for the actual primitive (2,1,1) allocation count. -/
theorem rootAlloc_eq_cross {n : ℕ} (a : Fin n → ℕ) :
    rootAlloc a = cross (fun i => (a i : ℝ)) := by
  classical
  let x : Fin n → ℝ := fun i => (a i : ℝ)
  let s := moment x 1
  let p := moment x 2
  have hp : ∀ i, 2*branchPairs (fun j => if j=i then 0 else x j) =
      (s-x i)^2-(p-x i^2) := by
    intro i
    rw [branchPairs_identity,moment_zeroed x i (by norm_num),moment_zeroed x i (by norm_num)]
    simp only [pow_one]
    rfl
  have heach : ∀ i,
      4*((a i).choose 2 : ℝ)*branchPairs (fun j => if j=i then 0 else x j) =
      s^2*x i^2-2*s*x i^3+2*x i^4-p*x i^2-s^2*x i+2*s*x i^2-2*x i^3+p*x i := by
    intro i
    calc 4*((a i).choose 2 : ℝ)*branchPairs (fun j => if j=i then 0 else x j) =
        (2*((a i).choose 2 : ℝ))*(2*branchPairs (fun j => if j=i then 0 else x j)) := by ring
      _ = (x i^2-x i)*((s-x i)^2-(p-x i^2)) := by rw [choose_two_cast,hp]
      _ = _ := by ring
  have hsum : 4*rootAlloc a =
      s^2*moment x 2-2*s*moment x 3+2*moment x 4-p*moment x 2-
      s^2*moment x 1+2*s*moment x 2-2*moment x 3+p*moment x 1 := by
    unfold rootAlloc
    rw [Finset.mul_sum]
    simp_rw [← mul_assoc]
    rw [show (∑ i, 4*((a i).choose 2 : ℝ)*branchPairs (fun j => if j=i then 0 else (a j : ℝ))) =
        ∑ i, (s^2*x i^2-2*s*x i^3+2*x i^4-p*x i^2-s^2*x i+2*s*x i^2-2*x i^3+p*x i) by
      exact Finset.sum_congr rfl (fun i _ => heach i)]
    simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
    simp only [moment,pow_one]
  change rootAlloc a = cross x
  unfold cross
  dsimp [s,p] at hsum
  nlinarith [hsum]

private lemma square_sum {α : Type*} (s : Finset α) (x : α → ℝ)
    (hx : ∀i∈s,0≤ x i) : ∑ i ∈ s, x i^2 ≤ (∑ i ∈ s, x i)^2 := by
  classical
  revert hx
  induction s using Finset.induction_on with
  | empty => intro hx; simp
  | @insert a s ha ih =>
    intro hx
    have hxa := hx a (Finset.mem_insert_self _ _)
    have hxs : ∀i∈s,0≤ x i := fun i hi => hx i (Finset.mem_insert_of_mem hi)
    have hsum : 0≤∑ i ∈ s,x i := Finset.sum_nonneg hxs
    have hih := ih hxs
    simp only [Finset.sum_insert ha]
    nlinarith [mul_nonneg hxa hsum]

/-- The cubic root correction is six times a nonnegative elementary symmetric sum. -/
theorem cubic_nonnegative {n : ℕ} (x : Fin n → ℝ) (hx : ∀i,0≤ x i) :
    0≤ moment x 1^3-3*moment x 1*moment x 2+2*moment x 3 := by
  have general : ∀ s : Finset (Fin n),
      0≤(∑i ∈ s,x i)^3-3*(∑i ∈ s,x i)*(∑i ∈ s,x i^2)+2*(∑i ∈ s,x i^3) := by
    intro s
    induction s using Finset.induction_on with
    | empty => norm_num
    | @insert a s ha ih =>
      have hsq := square_sum s x (fun i _ => hx i)
      have hmul := mul_nonneg (hx a) (sub_nonneg.mpr hsq)
      simp only [Finset.sum_insert ha]
      nlinarith
  simpa [moment,pow_one] using general Finset.univ

/-- Root allocations satisfy the sharp quartic potential inequality. -/
theorem rootAlloc_bound {n : ℕ} (a : Fin n → ℕ) (c : ℝ)
    (hform : 0≤ form c (fun i => (a i : ℝ))) :
    24*rootAlloc a ≤ c*((∑ i,(a i : ℝ))^4-∑ i,(a i : ℝ)^4) := by
  rw [rootAlloc_eq_cross]
  have hcube := cubic_nonnegative (fun i => (a i : ℝ)) (fun i => Nat.cast_nonneg _)
  simp only [form,cross,moment,pow_one] at *
  nlinarith

/-- Exact additive accounting of the finite bound's deficit. -/
theorem deficit_node (c : ℝ) (n : ℕ) (child : Fin n → Tree) :
    deficit c (.node n child) = (∑i,deficit c (child i)) +
      form c (fun i => (leaves (child i) : ℝ)) +
      6*(moment (fun i => (leaves (child i) : ℝ)) 1^3-
        3*moment (fun i => (leaves (child i) : ℝ)) 1*
          moment (fun i => (leaves (child i) : ℝ)) 2+
        2*moment (fun i => (leaves (child i) : ℝ)) 3) := by
  simp only [deficit,copies,leaves,Nat.cast_sum,rootAlloc_eq_cross,form,cross,moment,pow_one]
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.mul_sum]
  ring

/-- Proper trees have a nonempty leaf set. -/
theorem leaves_pos {d : ℕ} (T : Tree) (hT : Valid d T) : 0< leaves T := by
  induction T with
  | leaf => simp
  | node k child ih =>
    obtain ⟨hk,_,hc⟩ := hT
    have h0 : 0< k := by omega
    let i : Fin k := ⟨0,h0⟩
    have hi := ih i (hc i)
    have hsum : leaves (child i)≤∑j,leaves (child j) :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (leaves (child j))) (Finset.mem_univ i)
    exact hi.trans_le hsum

/-- A root inequality telescopes over the entire finite tree. -/
theorem finite_bound_of_root {d : ℕ} {c : ℝ} (hc : 0≤ c)
    (hroot : ∀ n : ℕ, n≤ d → ∀a : Fin n → ℕ,
      0≤ form c (fun i => (a i : ℝ))) (T : Tree) (hT : Valid d T) :
    24*copies T ≤ c*((leaves T : ℝ)^4-(leaves T : ℝ)) := by
  induction T with
  | leaf => simp [copies]
  | node k child ih =>
    obtain ⟨_,hkd,hchildren⟩ := hT
    have hc₁ : (∑i,24*copies (child i)) ≤
        ∑i,c*((leaves (child i) : ℝ)^4-(leaves (child i) : ℝ)) :=
      Finset.sum_le_sum (fun i _ => ih i (hchildren i))
    have hc₂ := rootAlloc_bound (fun i => leaves (child i)) c (hroot k hkd _)
    simp only [copies,leaves,Nat.cast_sum]
    simp only [Finset.sum_sub_distrib,← Finset.mul_sum] at hc₁
    nlinarith

/-- Uniform finite-n upper bound for every topological tree, with arbitrary branching. -/
theorem finite_universal_bound (d : ℕ) (T : Tree) (hT : Valid d T) :
    24*copies T ≤ (18/31:ℝ)*((leaves T : ℝ)^4-(leaves T : ℝ)) := by
  apply finite_bound_of_root (by norm_num) ?_ T hT
  intro n _ a
  exact universal_quartic _ (fun i => Nat.cast_nonneg _)

/-- Sharper finite-n bound when the maximum outdegree is four. -/
theorem finite_four_bound (T : Tree) (hT : Valid 4 T) :
    24*copies T ≤ (4/7:ℝ)*((leaves T : ℝ)^4-(leaves T : ℝ)) := by
  apply finite_bound_of_root (by norm_num) ?_ T hT
  intro n hn a
  exact four_quartic hn _ (fun i => Nat.cast_nonneg _)

end FourLeaf
