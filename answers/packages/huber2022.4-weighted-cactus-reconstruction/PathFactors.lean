module
public import Mathlib
@[expose] public section
namespace WeightedSunlet
namespace Factors

abbrev Polynomial := AddMonoidAlgebra ℤ ℝ
noncomputable def mono (x : ℝ) : Polynomial := AddMonoidAlgebra.single x 1
noncomputable def binom (x : ℝ) : Polynomial := 1+mono x
noncomputable def histogram (L : List ℝ) : Polynomial := (L.map mono).sum

/-- Sums obtained by choosing at least one long arc; multiplicities are kept. -/
def nonemptySums : List ℝ → List ℝ
  | [] => []
  | a::xs => a :: (nonemptySums xs ++ (nonemptySums xs).map (a+·))

noncomputable def generating (xs : List ℝ) : Polynomial := 1+histogram (nonemptySums xs)

theorem coefficient (xs : List ℝ) (t : ℝ) : (histogram xs).coeff t = (xs.count t : ℤ) := by
  induction xs with
  | nil => simp [histogram]
  | cons a xs ih =>
    change (mono a+histogram xs).coeff t = _
    rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,ih]
    by_cases eq:a=t
    · subst a;simp [mono,add_comm]
    · simp [mono,eq]

theorem mono_mul (a b : ℝ) : mono a*mono b=mono (a+b) := by
  simp [mono,AddMonoidAlgebra.single_mul_single]

theorem shift (a : ℝ) (xs : List ℝ) : histogram (xs.map (a+·))=mono a*histogram xs := by
  induction xs with
  | nil => simp [histogram]
  | cons b xs ih =>
    change mono (a+b)+histogram (xs.map (a+·)) = mono a*(mono b+histogram xs)
    rw [ih,mul_add,mono_mul]

theorem generating_cons (a : ℝ) (xs : List ℝ) : generating (a::xs)=binom a*generating xs := by
  have append (x y : List ℝ) : histogram (x++y)=histogram x+histogram y := by simp [histogram]
  change 1+(mono a+histogram (nonemptySums xs ++ (nonemptySums xs).map (a+·))) =
    (1+mono a)*(1+histogram (nonemptySums xs))
  rw [append,shift];ring

theorem binom_nonzero (a : ℝ) : binom a≠0 := by
  intro eq
  have h := congrArg (fun p : Polynomial => p.coeff 0) eq
  by_cases z:a=0 <;> simp [binom,mono,AddMonoidAlgebra.one_def,z] at h

theorem same_sums {xs ys : List ℝ} (h : generating xs = generating ys) (x : ℝ) :
    x∈nonemptySums xs ↔ x∈nonemptySums ys := by
  have terms : histogram (nonemptySums xs)=histogram (nonemptySums ys) := add_left_cancel h
  have eq := congrArg (fun p : Polynomial => p.coeff x) terms
  simp only [coefficient] at eq
  rw [←List.count_pos_iff,←List.count_pos_iff]
  exact_mod_cast (show 0 < ((nonemptySums xs).count x : ℤ) ↔ 0 < ((nonemptySums ys).count x : ℤ) by rw [eq])

theorem bound_sums {a : ℝ} (positive : 0≤a) (xs : List ℝ) (sm : ∀ x∈xs, a≤x) :
    ∀ x∈nonemptySums xs, a≤x := by
  induction xs with
  | nil => simp [nonemptySums]
  | cons b xs ih =>
    have ab := sm b (by simp)
    have tail := ih (fun x hx => sm x (by simp [hx]))
    intro x hx
    rcases List.mem_cons.mp hx with eq|rest
    · simpa [eq] using ab
    · rcases List.mem_append.mp rest with h|h
      · exact tail _ h
      · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
        have := tail z hz;linarith

/-- The distribution of all subset sums (including coincident and zero
summands) uniquely identifies a sorted list of nonnegative arc differences. -/
theorem unique_factors (xs ys : List ℝ) (sx : xs.Pairwise (·≤·)) (sy : ys.Pairwise (·≤·))
    (px : ∀ x∈xs, 0≤x) (py : ∀ x∈ys, 0≤x) (eq : generating xs=generating ys) : xs=ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons b ys =>
      have v := (same_sums eq b).mpr (by simp [nonemptySums])
      simp [nonemptySums] at v
  | cons a xs ih =>
    cases ys with
    | nil =>
      have v := (same_sums eq a).mp (by simp [nonemptySums])
      simp [nonemptySums] at v
    | cons b ys =>
      have hxa := (List.pairwise_cons.mp sx).1
      have hyb := (List.pairwise_cons.mp sy).1
      have ba := bound_sums (py b (by simp)) (b::ys)
        (fun x hx => by rcases List.mem_cons.mp hx with rfl|h; exact le_rfl;exact hyb x h) a
        ((same_sums eq a).mp (by simp [nonemptySums]))
      have ab := bound_sums (px a (by simp)) (a::xs)
        (fun x hx => by rcases List.mem_cons.mp hx with rfl|h; exact le_rfl;exact hxa x h) b
        ((same_sums eq b).mpr (by simp [nonemptySums]))
      obtain rfl := le_antisymm ab ba
      rw [generating_cons,generating_cons] at eq
      congr 1
      exact ih ys (List.pairwise_cons.mp sx).2 (List.pairwise_cons.mp sy).2
        (fun x hx=>px x (by simp [hx])) (fun x hx=>py x (by simp [hx]))
        (mul_left_cancel₀ (binom_nonzero a) eq)

/-- A common exterior profile is the meet of three or more rows when their
extra singleton entries are not all identical. Repeats inside the profile are allowed. -/
theorem intersection_exterior {I : Type*} {B : Multiset ℝ} (val : I → ℝ)
    {i j : I} (different : val i≠val j) (m : Multiset ℝ) :
    (∀ k, m ≤ B+{val k}) ↔ m≤B := by
  classical
  constructor
  · intro le
    apply Multiset.le_iff_count.mpr
    intro x
    have h (k : I) (distinct : x ≠ val k) : m.count x ≤ B.count x := by
      have q := Multiset.le_iff_count.mp (le k) x
      simpa [distinct] using q
    by_cases e : x=val i
    · exact h j (e ▸ different)
    · exact h i e
  · intro le k;exact le.trans (Multiset.le_add_right _ _)

theorem port_contrasts_not_constant (C x y z : ℝ) (xy : x≠y) (yz : y≠z) (xz : x≠z) :
    ¬ (|C-2*x|=|C-2*y| ∧ |C-2*y|=|C-2*z|) := by
  rintro ⟨a,b⟩
  rcases abs_eq_abs.mp a with a|a <;> rcases abs_eq_abs.mp b with b|b <;>
    first | exact xy (by linarith) | exact yz (by linarith) | exact xz (by linarith)

end Factors
end WeightedSunlet
