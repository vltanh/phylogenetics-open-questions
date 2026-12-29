import Mathlib.Tactic

namespace SackinProbabilities.Arrangements
open Real

noncomputable def levelCost (c : ℕ) (xs : List ℕ) : ℝ :=
  (xs.map (fun (x : ℕ)=>Real.log ((c:ℝ)+x))).sum

private noncomputable def phi (c x : ℕ) := Real.log ((c:ℝ)+x) - Real.log c
private noncomputable def normalizedCost (c : ℕ) (xs : List ℕ) := (xs.map (phi c)).sum
private noncomputable def packCost (c L n : ℕ) :=
  ((n/L:ℕ):ℝ)*phi c L + phi c (n%L)

private theorem normalize (c : ℕ) (xs : List ℕ) :
    levelCost c xs=normalizedCost c xs+xs.length*Real.log c := by
  induction xs with
  | nil => simp [levelCost,normalizedCost]
  | cons x xs ih =>
    change Real.log ((c:ℝ)+x)+levelCost c xs=phi c x+normalizedCost c xs+(xs.length+1:ℕ)*_
    rw [ih,phi]; push_cast;ring

private theorem merge_small {c x y : ℕ} (hc : 0<c) : phi c (x+y) ≤ phi c x + phi c y := by
  have cp : (0:ℝ)<c := by exact_mod_cast hc
  have le : (c:ℝ)*((c:ℝ)+x+y)≤(c+x)*(c+y) := by nlinarith [show 0≤(x:ℝ)*y by positivity]
  have lg := Real.log_le_log (by positivity) le
  rw [Real.log_mul cp.ne' (by positivity),Real.log_mul (by positivity) (by positivity)] at lg
  simp only [phi,Nat.cast_add]
  rw [←add_assoc (c:ℝ)]; linarith

private theorem merge_large {c L x y : ℕ} (hc : 0<c) (hx:x≤L) (hy:y≤L) (h:L≤x+y) :
    phi c L + phi c (x+y-L) ≤ phi c x+phi c y := by
  have cp : (0:ℝ)<c := by exact_mod_cast hc
  have sx : (0:ℝ)≤(L:ℝ)-x := by exact_mod_cast (show (x:ℤ)≤L by exact_mod_cast hx) |> sub_nonneg.mpr
  have sy : (0:ℝ)≤(L:ℝ)-y := sub_nonneg.mpr (by exact_mod_cast hy)
  have eq : ((x+y-L:ℕ):ℝ)=x+y-L := by rw [Nat.cast_sub h,Nat.cast_add]
  have le : ((c:ℝ)+L)*(c+((x+y-L:ℕ):ℝ))≤(c+x)*(c+y) := by rw [eq]; nlinarith [mul_nonneg sx sy]
  have lg := Real.log_le_log (by positivity) le
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity)] at lg
  unfold phi
  linarith

private theorem pack_subadd (c L x y : ℕ) (hc : 0<c) (hl : 0<L) :
    packCost c L (x+y)≤packCost c L x+packCost c L y := by
  unfold packCost
  rw [Nat.add_div hl,Nat.add_mod_eq_sub]
  by_cases big : L≤x%L+y%L
  · simp only [if_pos big,if_neg (not_lt.mpr big),Nat.cast_add,Nat.cast_one]
    linarith [merge_large hc (Nat.mod_lt x hl).le (Nat.mod_lt y hl).le big]
  · simp only [if_neg big,if_pos (lt_of_not_ge big),Nat.sub_zero,Nat.add_zero,Nat.cast_add]
    linarith [merge_small (x:=x%L) (y:=y%L) hc]

private theorem pack_add_exact {c L x y : ℕ} (hl : 0<L) (zero : x%L=0 ∨ y%L=0) :
    packCost c L (x+y)=packCost c L x+packCost c L y := by
  unfold packCost
  rw [Nat.add_mod_eq_sub,Nat.add_div hl]
  have z : phi c 0=0 := by simp [phi]
  rcases zero with h|h
  · simp [h,Nat.mod_lt y hl,not_le.mpr (Nat.mod_lt y hl),z,add_mul]; ring
  · simp [h,Nat.mod_lt x hl,not_le.mpr (Nat.mod_lt x hl),z,add_mul]; ring

private theorem pack_single {c L x : ℕ} (hl : 0<L) (hx:x≤L) : packCost c L x=phi c x := by
  rcases hx.eq_or_lt with rfl|lt
  · simp [packCost,hl.ne',phi]
  · simp [packCost,Nat.div_eq_of_lt lt,Nat.mod_eq_of_lt lt]

def partialCount (L : ℕ) (xs : List ℕ) := xs.countP (fun x=>decide (x≠0 ∧ x≠L))

private theorem divisible {L : ℕ} (xs : List ℕ) (h : partialCount L xs=0) : L∣xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases zero:x=0 <;> by_cases full:x=L <;> simp_all [partialCount,List.countP_cons]

private theorem pack_bounds {c L : ℕ} (hc : 0<c) (hl : 0<L) (xs : List ℕ) (hx : ∀ x∈xs,x≤L) :
    packCost c L xs.sum≤normalizedCost c xs ∧
    (partialCount L xs≤1 → packCost c L xs.sum=normalizedCost c xs) := by
  induction xs with
  | nil => simp [packCost,phi,normalizedCost]
  | cons x xs ih =>
    have hhead := hx x (by simp)
    obtain ⟨bound,eq⟩ := ih (fun a h=>hx a (by simp [h]))
    change packCost c L (x+xs.sum)≤phi c x+normalizedCost c xs ∧ _
    constructor
    · exact (pack_subadd c L x xs.sum hc hl).trans (by rw [pack_single hl hhead]; linarith)
    · intro few
      change packCost c L (x+xs.sum)=phi c x+normalizedCost c xs
      have consEq : partialCount L (x::xs)=partialCount L xs+(if x≠0 ∧ x≠L then 1 else 0) := by
        by_cases h:x≠0 ∧ x≠L <;> simp [partialCount,List.countP_cons,h]
      rw [consEq] at few
      have tail : partialCount L xs≤1 := by omega
      have either : x%L=0 ∨ xs.sum%L=0 := by
        by_cases fix:x=0 ∨ x=L
        · rcases fix with rfl|rfl <;> simp
        · right
          have both : x≠0 ∧ x≠L := by tauto
          rw [if_pos both] at few
          exact Nat.mod_eq_zero_of_dvd (divisible xs (by omega))
      rw [pack_add_exact hl either,pack_single hl hhead,eq tail]

/-- Concentrating the expanded slots minimizes the product of denominators
on any given level. -/
theorem concentrated_row {c L : ℕ} (hc : 0<c) (hl : 0<L) (p xs : List ℕ)
    (hp : ∀ x∈p,x≤L) (hx : ∀ x∈xs,x≤L) (few : partialCount L p≤1)
    (len : p.length=xs.length) (sz : p.sum=xs.sum) : levelCost c p ≤ levelCost c xs := by
  rw [normalize,normalize,←(pack_bounds hc hl p hp).2 few,sz,len]
  exact add_le_add_right (pack_bounds hc hl xs hx).1 _


private noncomputable def logDen (c x : ℕ) := Real.log ((c:ℝ)+x)
private noncomputable def slope (c x : ℕ) := logDen c (x+1)-logDen c x

private theorem slope_anti {c : ℕ} (hc : 0<c) : Antitone (slope c) := by
  intro x y le
  have cp : (0:ℝ)<c := by exact_mod_cast hc
  have eq (z) : slope c z=Real.log (((c:ℝ)+z+1)/(c+z)) := by
    unfold slope logDen; rw [Real.log_div (by positivity) (by positivity)]; push_cast; rw [add_assoc]
  rw [eq,eq]
  apply Real.log_le_log (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h : (x:ℝ)≤y := by exact_mod_cast le
  nlinarith

private theorem support {c : ℕ} (hc : 0<c) (d x : ℕ) :
    logDen c x ≤ logDen c d+((x:ℝ)-d)*slope c d := by
  have up (m : ℕ) : logDen c (d+m)≤logDen c d+(m:ℝ)*slope c d := by
    induction m with
    | zero => simp
    | succ m ih =>
      have s := slope_anti hc (show d≤d+m by omega)
      change logDen c (d+m+1)-logDen c (d+m)≤slope c d at s
      rw [←Nat.add_assoc]; push_cast; linarith
  have down (m : ℕ) : logDen c (x+m)-logDen c x≥(m:ℝ)*slope c (x+m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have s := slope_anti hc (show x+m≤x+m+1 by omega)
      have mul := mul_le_mul_of_nonneg_left s (by positivity : 0≤(m:ℝ))
      have e : logDen c (x+m+1)-logDen c (x+m)=slope c (x+m) := rfl
      rw [←Nat.add_assoc]; push_cast; linarith
  by_cases ge : d≤x
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le ge
    simpa using up m
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (by omega : x≤d)
    have v := down m; push_cast; linarith

private noncomputable def supportingSum (c d : ℕ) (xs : List ℕ) :=
  (xs.length:ℝ)*logDen c d+((xs.sum:ℝ)-xs.length*d)*slope c d

private theorem support_bounds {c : ℕ} (hc : 0<c) (d : ℕ) (xs : List ℕ) :
    levelCost c xs≤supportingSum c d xs ∧
    ((∀ x∈xs,x=d ∨ x=d+1) → levelCost c xs=supportingSum c d xs) := by
  induction xs with
  | nil => simp [levelCost,supportingSum]
  | cons x xs ih =>
    have pos := support hc d x
    have rec : supportingSum c d (x::xs)=
        (logDen c d+((x:ℝ)-d)*slope c d)+supportingSum c d xs := by
      unfold supportingSum; simp; ring
    rw [rec]
    change logDen c x+levelCost c xs≤_ ∧ _
    constructor
    · exact add_le_add pos ih.1
    · intro all
      have tail := ih.2 (fun a h=>all a (List.mem_cons_of_mem _ h))
      have hd := all x (by simp)
      change logDen c x+levelCost c xs=_
      rw [tail]
      rcases hd with rfl|rfl <;> simp [slope]

/-- The two consecutive integer block counts maximize the denominator for a
fixed expansion budget. -/
theorem spread_row {c : ℕ} (hc : 0<c) (d : ℕ) (p xs : List ℕ)
    (level : ∀ x∈p,x=d ∨ x=d+1) (len:p.length=xs.length) (sz:p.sum=xs.sum) :
    levelCost c xs≤levelCost c p := by
  rw [(support_bounds hc d p).2 level]
  simpa [supportingSum,len,sz] using (support_bounds hc d xs).1


private theorem merge_small_strict {c x y : ℕ} (hc:0<c) (hx:0<x) (hy:0<y) :
    phi c (x+y)<phi c x+phi c y := by
  have cp : (0:ℝ)<c := by exact_mod_cast hc
  have xp : (0:ℝ)<x := by exact_mod_cast hx
  have yp : (0:ℝ)<y := by exact_mod_cast hy
  have le : (c:ℝ)*((c:ℝ)+x+y)<(c+x)*(c+y) := by nlinarith [mul_pos xp yp]
  have lg := Real.log_lt_log (by positivity) le
  rw [Real.log_mul cp.ne' (by positivity),Real.log_mul (by positivity) (by positivity)] at lg
  simp only [phi,Nat.cast_add];rw [←add_assoc (c:ℝ)];linarith

private theorem merge_large_strict {c L x y : ℕ} (hc:0<c) (hx:x<L) (hy:y<L) (h:L≤x+y) :
    phi c L+phi c (x+y-L)<phi c x+phi c y := by
  have cp : (0:ℝ)<c := by exact_mod_cast hc
  have sx : (0:ℝ)<(L:ℝ)-x := sub_pos.mpr (by exact_mod_cast hx)
  have sy : (0:ℝ)<(L:ℝ)-y := sub_pos.mpr (by exact_mod_cast hy)
  have eq : ((x+y-L:ℕ):ℝ)=x+y-L := by rw [Nat.cast_sub h,Nat.cast_add]
  have le : ((c:ℝ)+L)*(c+((x+y-L:ℕ):ℝ))<(c+x)*(c+y) := by rw [eq];nlinarith [mul_pos sx sy]
  have lg := Real.log_lt_log (by positivity) le
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity)] at lg
  unfold phi;linarith

private theorem pack_strict {c L x y : ℕ} (hc:0<c) (hl:0<L) (hx:0<x%L) (hy:0<y%L) :
    packCost c L (x+y)<packCost c L x+packCost c L y := by
  unfold packCost
  rw [Nat.add_div hl,Nat.add_mod_eq_sub]
  by_cases big : L≤x%L+y%L
  · simp only [if_pos big,if_neg (not_lt.mpr big),Nat.cast_add,Nat.cast_one]
    linarith [merge_large_strict hc (Nat.mod_lt x hl) (Nat.mod_lt y hl) big]
  · simp only [if_neg big,if_pos (lt_of_not_ge big),Nat.sub_zero,Nat.add_zero,Nat.cast_add]
    linarith [merge_small_strict hc hx hy]

private theorem count_cons (L x : ℕ) (xs : List ℕ) :
    partialCount L (x::xs)=partialCount L xs+(if x≠0 ∧ x≠L then 1 else 0) := by
  by_cases h:x≠0 ∧ x≠L <;> simp [partialCount,List.countP_cons,h]

private theorem one_residue {L : ℕ} (xs : List ℕ) (h : partialCount L xs=1)
    (bound:∀ x∈xs,x≤L) : 0<xs.sum%L := by
  induction xs with
  | nil => simp [partialCount] at h
  | cons x xs ih =>
    rw [count_cons] at h
    have next (a) (m:a∈xs) := bound a (List.mem_cons_of_mem _ m)
    change 0<(x+xs.sum)%L
    by_cases part:x≠0 ∧ x≠L
    · rw [if_pos part] at h
      have empty := Nat.mod_eq_zero_of_dvd (divisible xs (by omega : partialCount L xs=0))
      have bx := bound x (by simp)
      rw [Nat.add_mod,empty,add_zero,Nat.mod_mod,Nat.mod_eq_of_lt (lt_of_le_of_ne bx part.2)]
      omega
    · rw [if_neg part,add_zero] at h
      have hr := ih h next
      have e : x=0 ∨ x=L := by tauto
      rcases e with rfl|rfl <;> simpa using hr

private theorem packed_iff {c L : ℕ} (hc:0<c) (hl:0<L) (xs : List ℕ) (hx:∀ x∈xs,x≤L) :
    packCost c L xs.sum=normalizedCost c xs ↔ partialCount L xs≤1 := by
  refine ⟨?_,(pack_bounds hc hl xs hx).2⟩
  induction xs with
  | nil => simp [partialCount]
  | cons x xs ih =>
    have bx := hx x (by simp)
    have tail (a) (m:a∈xs) := hx a (List.mem_cons_of_mem _ m)
    have b := (pack_bounds hc hl xs tail).1
    have both := pack_subadd c L x xs.sum hc hl
    rw [pack_single hl bx] at both
    intro eq
    change packCost c L (x+xs.sum)=phi c x+normalizedCost c xs at eq
    have tailEq : packCost c L xs.sum=normalizedCost c xs := by linarith
    have atMost := ih tail tailEq
    rw [count_cons]
    by_cases part:x≠0 ∧ x≠L
    · rw [if_pos part]
      by_contra bad
      have one : partialCount L xs=1 := by omega
      have xr : 0<x%L := by rw [Nat.mod_eq_of_lt (lt_of_le_of_ne bx part.2)];omega
      have strict := pack_strict (c:=c) hc hl xr (one_residue xs one tail)
      rw [pack_single hl bx] at strict
      linarith
    · simp [part,atMost]

theorem concentrated_eq_iff {c L : ℕ} (hc:0<c) (hl:0<L) (p xs : List ℕ)
    (hp:∀ x∈p,x≤L) (hx:∀ x∈xs,x≤L) (few:partialCount L p≤1)
    (len:p.length=xs.length) (sz:p.sum=xs.sum) :
    levelCost c p=levelCost c xs ↔ partialCount L xs≤1 := by
  rw [normalize,normalize,←(packed_iff hc hl p hp).mpr few,sz,len,add_left_inj]
  exact packed_iff hc hl xs hx

private theorem slope_strict {c : ℕ} (hc:0<c) : StrictAnti (slope c) := by
  intro x y le
  have cp : (0:ℝ)<c := by exact_mod_cast hc
  have eq (z) : slope c z=Real.log (((c:ℝ)+z+1)/(c+z)) := by
    unfold slope logDen;rw [Real.log_div (by positivity) (by positivity)];push_cast;rw [add_assoc]
  rw [eq,eq];apply Real.log_lt_log (by positivity)
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have h : (x:ℝ)<y := by exact_mod_cast le
  nlinarith

private theorem support_eq {c : ℕ} (hc:0<c) (d x : ℕ) :
    logDen c x=logDen c d+((x:ℝ)-d)*slope c d ↔ x=d ∨ x=d+1 := by
  constructor
  · intro eq
    by_contra! non
    by_cases low:x<d
    · have le := support hc d (x+1)
      have sl := slope_strict hc low
      change slope c d<logDen c (x+1)-logDen c x at sl
      push_cast at le; linarith
    · obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x≠0)
      have sl := slope_strict hc (by omega : d<n)
      change logDen c (n+1)-logDen c n<slope c d at sl
      have le := support hc d n;push_cast at eq;linarith
  · rintro (rfl|rfl) <;> simp [slope]

private theorem spread_iff {c : ℕ} (hc:0<c) (d : ℕ) (xs : List ℕ) :
    levelCost c xs=supportingSum c d xs ↔ (∀ x∈xs,x=d ∨ x=d+1) := by
  refine ⟨?_,(support_bounds hc d xs).2⟩
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have rec : supportingSum c d (x::xs)=
        (logDen c d+((x:ℝ)-d)*slope c d)+supportingSum c d xs := by unfold supportingSum;simp;ring
    rw [rec]
    intro eq
    change logDen c x+levelCost c xs=_ at eq
    have a := support hc d x
    have b := (support_bounds hc d xs).1
    have head := (support_eq hc d x).mp (by linarith)
    have tl := ih (by linarith)
    intro z mem;rcases List.mem_cons.mp mem with rfl|m
    · exact head
    · exact tl z m

theorem spread_eq_iff {c : ℕ} (hc:0<c) (d : ℕ) (p xs : List ℕ)
    (level:∀ x∈p,x=d ∨ x=d+1) (len:p.length=xs.length) (sz:p.sum=xs.sum) :
    levelCost c xs=levelCost c p ↔ (∀ x∈xs,x=d ∨ x=d+1) := by
  rw [(spread_iff hc d p).mpr level]
  simpa [supportingSum,len,sz] using spread_iff hc d xs

end SackinProbabilities.Arrangements
