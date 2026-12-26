import SharpBounds

namespace DepthDiscounts
open Fitch.Safety

variable {α : Type} [DecidableEq α]

private def edge (i : ℕ) (a b : α) : List ℕ := if a=b then [] else [i]

/-- The multiset of changed-edge depths, recorded in traversal order. -/
def changeDepths : History α → ℕ → List ℕ
  | .leaf _, _ => []
  | .fork a l r, i =>
    edge (i+1) a (color l) ++ edge (i+1) a (color r) ++
      changeDepths l (i+1) ++ changeDepths r (i+1)

theorem cost_from_depths (w : ℕ → ℝ) (t : History α) (i : ℕ) :
    depthCost w t i = ((changeDepths t i).map w).sum := by
  induction t generalizing i with
  | leaf a => simp [depthCost,changeDepths]
  | fork a l r hl hr =>
    have single (x y : α) : ((edge (i+1) x y).map w).sum = w (i+1)*change x y := by
      by_cases h : x=y <;> simp [edge,change,h]
    simp only [depthCost,changeDepths,List.map_append,List.sum_append,hl,hr,single]
    ring

theorem geometric_cost (q : ℝ) (t : History α) (i : ℕ) :
    depthCost (fun d => q^d) t i = q^i * budget q t := by
  induction t generalizing i with
  | leaf a => simp [depthCost,budget]
  | fork a l r hl hr => simp [depthCost,budget,hl,hr,pow_succ]; ring

/-- The geometric question at the exact absolute-depth cost convention of this paper. -/
theorem geometric_threshold {q : ℝ} (low : 0≤q) (high : q≤1) :
    (∃ b : ℝ, 0 < b ∧ ∀ t : History Bool, depthCost (fun d => q^d) t 0 < b →
      rootSet t = {color t}) ↔ golden ≤ q := by
  simpa only [geometric_cost,pow_zero,one_mul] using sharp_threshold low high

/-- All changed edges in the subtree are at absolute depth D. -/
def confined (D i : ℕ) (t : History α) := ∀ j ∈ changeDepths t i, j=D

private theorem one_sum (l : List ℕ) : (l.map (fun _ => (1:ℝ))).sum = (l.length:ℝ) := by
  induction l <;> simp_all; ring

private theorem base_counts (t : History α) (i : ℕ) :
    (rootSet t ≠ {color t} → 1 ≤ (changeDepths t i).length) ∧
    (color t ∉ rootSet t → 2 ≤ (changeDepths t i).length) := by
  have eq := geometric_cost (1:ℝ) t i
  simp only [one_pow,one_mul,cost_from_depths,one_sum] at eq
  constructor
  · intro bad
    have h : (1:ℝ) ≤ budget 1 t := le_of_not_gt (fun low => bad
      (unique_of_budget_lt (q:=1) (by norm_num) (by norm_num) (by norm_num) t low))
    exact_mod_cast eq.symm ▸ h
  · intro bad
    have h := exclusion_cost (q:=1) (by norm_num) (by norm_num) (by norm_num) t bad
    rw [← eq] at h
    norm_num at h
    exact_mod_cast h

private theorem asingle (a : α) (B : Finset α) (h : a∈B) : combine {a} B = {a} := by
  have e : ({a} : Finset α) ∩ B = {a} := by ext x; simp; aesop
  simp [combine,e]

private theorem contains_single (a : α) (B : Finset α) : a∈combine {a} B := by
  by_cases h : a∈B
  · simp [asingle a B h]
  · simp [combine,h]

private theorem swap_messages (A B : Finset α) : combine A B = combine B A := by
  simp [combine,Finset.inter_comm A B,Finset.union_comm A B]

private theorem join_counts (a : α) (L R : Finset α) (u e x y : ℕ) (le : e ≤ u+u)
    (lb : L ≠ {a} → u≤x) (rb : R ≠ {a} → u≤y)
    (lx : a ∉ L → e≤x) (rx : a ∉ R → e≤y) :
    (combine L R ≠ {a} → e≤x+y) ∧ (a∉combine L R → u+e≤x+y) := by
  constructor
  · intro bad
    by_cases hl : a∈L
    · by_cases hr : a∈R
      · have p := lb (fun eq => bad (eq ▸ asingle a R hr))
        have q := rb (fun eq => bad (eq ▸ (swap_messages L {a}).trans (asingle a L hl)))
        omega
      · have := rx hr; omega
    · have := lx hl; omega
  · intro bad
    have l := lb (fun eq => bad (eq ▸ contains_single a R))
    have r := rb (fun eq => bad (eq ▸ (swap_messages L {a}) ▸ contains_single a L))
    by_cases hl : a∈L
    · have nr : a∉R := by
        intro hr
        have both : a∈L∩R := Finset.mem_inter.mpr ⟨hl,hr⟩
        have ne : (L ∩ R).Nonempty := ⟨a,both⟩
        exact bad (by simpa [combine,ne] using both)
      have := rx nr; omega
    · have := lx hl; omega

/-- At an arbitrary offset, every history confined to one generation needs the stated
Fibonacci numbers of changes for ambiguity and exclusion, over every alphabet. -/
theorem single_layer_lower (n : ℕ) (t : History α) (i : ℕ)
    (hs : confined (i+n+1) i t) :
    (rootSet t ≠ {color t} → Nat.fib (n+2) ≤ (changeDepths t i).length) ∧
    (color t ∉ rootSet t → Nat.fib (n+3) ≤ (changeDepths t i).length) := by
  induction n generalizing t i with
  | zero => simpa [Nat.fib_add_two] using base_counts t i
  | succ n ih =>
    cases t with
    | leaf a => simp [color,rootSet]
    | fork a l r =>
      have hl : a=color l := by
        by_contra ne
        have := hs (i+1) (by simp [changeDepths,edge,ne])
        omega
      have hr : a=color r := by
        by_contra ne
        have := hs (i+1) (by simp [changeDepths,edge,ne])
        omega
      have sub (t : History α) (h : t=l ∨ t=r) : confined (i+1+n+1) (i+1) t := by
        intro j hj
        have hm : j∈changeDepths (.fork a l r) i := by
          rcases h with rfl|rfl <;> simp [changeDepths,edge,hl,hr,hj]
        have := hs j hm
        omega
      obtain ⟨lu,le⟩ := ih l (i+1) (sub l (.inl rfl))
      obtain ⟨ru,re⟩ := ih r (i+1) (sub r (.inr rfl))
      rw [←hl] at lu le
      rw [←hr] at ru re
      have fib_le : Nat.fib (n+3) ≤ Nat.fib (n+2) + Nat.fib (n+2) := by
        rw [Nat.fib_add_two (n:=n+1)]
        exact Nat.add_le_add_right (Nat.fib_le_fib_succ (n:=n+1)) _
      have result := join_counts a _ _ _ _ _ _ fib_le lu ru le re
      have len : (changeDepths (.fork a l r) i).length =
          (changeDepths l (i+1)).length + (changeDepths r (i+1)).length := by
        simp only [changeDepths,edge,if_pos hl,if_pos hr,List.nil_append,List.length_append]
      rw [len]
      change (combine _ _ ≠ {a} → Nat.fib (n+3) ≤ _) ∧ (a∉combine _ _ → Nat.fib (n+4) ≤ _)
      rw [Nat.fib_add_two (n:=n+2)]
      exact result

theorem cost_on_layer (w : ℕ → ℝ) (D i : ℕ) (t : History α) (h : confined D i t) :
    depthCost w t i = (changeDepths t i).length * w D := by
  rw [cost_from_depths]
  have aux (s : List ℕ) (all : ∀ j∈s, j=D) : (s.map w).sum = s.length * w D := by
    induction s with
    | nil => simp
    | cons j s ih =>
      have eq := all j (by simp)
      have tail := ih (fun x hx => all x (by simp [hx]))
      simp [eq,tail]
      ring
  exact aux _ h

private theorem member_cost (w : ℕ → ℝ) (hw : ∀ i, 0≤w i) (t : History α) (i j : ℕ)
    (h : j∈changeDepths t i) : w j ≤ depthCost w t i := by
  rw [cost_from_depths]
  apply List.single_le_sum _ _ (List.mem_map.mpr ⟨j,h,rfl⟩)
  rintro x hx
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hx
  exact hw k

/-- The displayed Fibonacci witnesses literally have all substitutions at the
prescribed level and attain the two lower bounds for every n. -/
theorem witness_layers (n : ℕ) :
    confined (n+1) 0 (witnesses n).1 ∧ confined (n+1) 0 (witnesses n).2 ∧
    (changeDepths (witnesses n).1 0).length = Nat.fib (n+2) ∧
    (changeDepths (witnesses n).2 0).length = Nat.fib (n+3) := by
  let w (d : ℕ) : ℝ := if d=n+1 then 0 else 1
  have hw (d) : 0≤w d := by dsimp [w]; split <;> norm_num
  have no (t : History Bool) (h : depthCost w t 0 = 0) : confined (n+1) 0 t := by
    intro j hj
    by_contra ne
    have := member_cost w hw t 0 j hj
    norm_num [w,ne,h] at this
  have c := witness_costs w n 0
  simp [w] at c
  have hc := witness_costs (fun _ => (1:ℝ)) n 0
  simp only [cost_from_depths,one_sum,mul_one] at hc
  exact ⟨no _ c.1,no _ c.2,by exact_mod_cast hc.1,by exact_mod_cast hc.2⟩

theorem envelope_one (w : ℕ → ℝ) (hw : ∀ d, 0≤w d)
    (dom : ∀ d, 1≤d → golden^d ≤ w d) (D : ℕ) (positive : 1≤D) (touch : w D = golden^D) :
    envelope w = 1 := by
  apply le_antisymm
  · have h := envelope_lower w hw D positive
    rw [touch] at h
    exact (le_of_mul_le_mul_right (by simpa using h : envelope w*golden^D ≤ 1*golden^D)
      (pow_pos golden_properties.1 D))
  · apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨n,rfl⟩
    exact (le_div_iff₀ (pow_pos golden_properties.1 _)).mpr (by simpa using dom (n+1) (by omega))

/-- Both lower constants occur on the geometric schedule. -/
theorem geometric_attainment :
    envelope (fun d => golden^d) = 1 ∧
    radius (fun d => golden^d) ambiguousRoot = golden ∧
    radius (fun d => golden^d) excludesRoot = 1 := by
  let w (d : ℕ) := golden^d
  have hw (d) : 0≤w d := pow_nonneg golden_properties.1.le d
  have env := envelope_one w hw (fun _ _ => le_rfl) 1 (by decide) rfl
  have bounds := sharp_comparisons w hw
  rw [env,mul_one] at bounds
  obtain ⟨⟨t,ht,ct⟩,⟨s,hs,cs⟩⟩ := radii_attained golden
  have ut := radius_le w hw ambiguousRoot t ht
  have es := radius_le w hw excludesRoot s hs
  change radius w ambiguousRoot ≤ depthCost (fun d => golden^d) t 0 at ut
  change radius w excludesRoot ≤ depthCost (fun d => golden^d) s 0 at es
  rw [geometric_cost,pow_zero,one_mul,ct] at ut
  rw [geometric_cost,pow_zero,one_mul,cs,golden_properties.2.2] at es
  exact ⟨env,ut.antisymm bounds.1,es.antisymm bounds.2.2.1⟩

noncomputable def cheap (D d : ℕ) : ℝ := if d=D then golden^D else 2

theorem cheap_nonneg (D d : ℕ) : 0 ≤ cheap D d := by
  dsimp [cheap]; split <;> first | positivity | exact pow_nonneg golden_properties.1.le _

theorem cheap_envelope (D : ℕ) (h : 1 ≤ D) : envelope (cheap D) = 1 := by
  apply envelope_one _ (cheap_nonneg D) _ D h (by simp [cheap])
  intro d _
  by_cases e : d=D
  · simp [cheap,e]
  · have := pow_le_one₀ golden_properties.1.le golden_properties.2.1.le (n:=d)
    simp [cheap,e]; linarith

theorem cheap_lower (n : ℕ) (t : History α) :
    (rootSet t ≠ {color t} → min 2 ((Nat.fib (n+2):ℝ)*golden^(n+1)) ≤ depthCost (cheap (n+1)) t 0) ∧
    (color t ∉ rootSet t → min 2 ((Nat.fib (n+3):ℝ)*golden^(n+1)) ≤ depthCost (cheap (n+1)) t 0) := by
  by_cases h : confined (n+1) 0 t
  · have lo := single_layer_lower n t 0 (by simpa using h)
    rw [cost_on_layer _ _ _ _ h]
    simp only [cheap,if_true]
    constructor
    · intro bad
      exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast lo.1 bad)
        (pow_nonneg golden_properties.1.le _))
    · intro bad
      exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast lo.2 bad)
        (pow_nonneg golden_properties.1.le _))
  · unfold confined at h
    push_neg at h
    obtain ⟨j,hj,ne⟩ := h
    have high : 2 ≤ depthCost (cheap (n+1)) t 0 := by
      simpa [cheap,ne] using member_cost (cheap (n+1)) (cheap_nonneg _) t 0 j hj
    exact ⟨fun _ => (min_le_left _ _).trans high,fun _ => (min_le_left _ _).trans high⟩

/-- The single cheap second level realizes the ambiguity upper constant, and the
single cheap first level realizes the exclusion upper constant. Both envelopes equal one. -/
theorem upper_attainment :
    envelope (cheap 2) = 1 ∧ radius (cheap 2) ambiguousRoot = 2*golden^2 ∧
    envelope (cheap 1) = 1 ∧ radius (cheap 1) excludesRoot = 2*golden := by
  have ec1 := cheap_envelope 1 (by decide)
  have ec2 := cheap_envelope 2 (by decide)
  have gsmall := golden_properties.2.1.le
  have g2 := pow_le_one₀ golden_properties.1.le gsmall (n:=2)
  have b1 := sharp_comparisons (cheap 1) (cheap_nonneg _)
  have b2 := sharp_comparisons (cheap 2) (cheap_nonneg _)
  rw [ec1,mul_one] at b1
  rw [ec2,mul_one] at b2
  refine ⟨ec2,le_antisymm (by simpa using b2.2.1) ?_,ec1,le_antisymm (by simpa using b1.2.2.2) ?_⟩
  · apply le_csInf (s:=failureCosts _ _) ⟨_,(witnesses 0).1,ambiguity 0,rfl⟩
    rintro _ ⟨t,bad,rfl⟩
    have h := (cheap_lower 1 t).1 bad
    norm_num [Nat.fib_add_two] at h
    rcases h with h|h <;> linarith
  · apply le_csInf (s:=failureCosts _ _) ⟨_,(witnesses 0).2,exclusion 0,rfl⟩
    rintro _ ⟨t,bad,rfl⟩
    have h := (cheap_lower 0 t).2 bad
    norm_num [Nat.fib_add_two] at h
    rcases h with h|h <;> linarith

end DepthDiscounts
