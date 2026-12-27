module
public import GridSampling.Anchor

/-! Gap runs and score additivity at matched markers. -/
@[expose] public noncomputable section
namespace GridSampling
open Letter

def reward (m : Bool) : Col → ℕ := if m then pamPair else «matches»
def raw (m : Bool) (z : Alignment) := (z.map (reward m)).sum
def credit (m : Bool) : Letter → ℕ
  | C => if m then 20 else 1
  | D => if m then 18 else 1
  | _ => 0
def base (m : Bool) (w : List Letter) := (w.map (credit m)).sum
def Guard (w : List Letter) := ∀ c ∈ w, c = C ∨ c = D
def skipGap (c : Col) := decide (kind c ≠ .aligned)
def trim (z : Alignment) (a b : Bool) : Alignment :=
  let w := if a then z.dropWhile skipGap else z
  if b then (w.reverse.dropWhile skipGap).reverse else w
def net (m : Bool) (x y : ℝ) (z : Alignment) (a b : Bool) : ℝ :=
  raw m z - gapScore x y .aligned (trim z a b)
@[simp] theorem raw_app (m : Bool) (z w : Alignment) :
    raw m (z++w) = raw m z + raw m w := by simp [raw]
@[simp] theorem raw_cons (m : Bool) (c : Col) (z : Alignment) :
    raw m (c::z) = reward m c + raw m z := by simp [raw]
@[simp] theorem base_app (m : Bool) (u v : List Letter) :
    base m (u++v) = base m u + base m v := by simp [base]
@[simp] theorem base_cons (m : Bool) (a : Letter) (u : List Letter) :
    base m (a::u) = credit m a + base m u := by simp [base]
@[simp] theorem raw_mark (m : Bool) : reward m mark = credit m D := by cases m <;> rfl

theorem trim_cut (z w : Alignment) (a b : Bool) :
    trim (z++mark::w) a b = trim z a false ++ mark::trim w false b := by
  have drop : ∀ p q : Alignment, (p++mark::q).dropWhile skipGap =
      p.dropWhile skipGap ++ mark::q := by
    intro p q
    rw [List.dropWhile_append]
    cases p.dropWhile skipGap <;> simp [skipGap,kind,mark]
  have rev : ∀ p q : Alignment, (p++mark::q).reverse = q.reverse++mark::p.reverse := by
    intros; simp
  cases a <;> cases b <;> simp only [trim, Bool.false_eq_true, ite_false, ite_true, drop,rev,
    List.reverse_reverse]

theorem gap_cut (x y : ℝ) (g : Gap) (z w : Alignment) :
    gapScore x y g (z++mark::w) = gapScore x y g z + gapScore x y .aligned w := by
  induction z generalizing g with
  | nil => simp [gapScore,kind,mark]
  | cons c z ih => simp only [List.cons_append,gapScore,ih,add_assoc]

theorem net_cut (m : Bool) (x y : ℝ) (z w : Alignment) (a b : Bool) :
    net m x y (z++mark::w) a b =
      net m x y z a false + credit m D + net m x y w false b := by
  simp only [net,trim_cut,gap_cut,raw_app,raw_cons,raw_mark,Nat.cast_add]
  ring

theorem gap_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (g : Gap) (z : Alignment) :
    0 ≤ gapScore x y g z := by
  induction z generalizing g with
  | nil => simp [gapScore]
  | cons c z ih =>
    rw [gapScore]
    apply add_nonneg _ (ih _)
    split_ifs <;> linarith

theorem net_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (m : Bool) (z : Alignment) (a b : Bool) :
    net m x y z a b ≤ raw m z := sub_le_self _ (gap_nonneg hx hy _ _)

def runs (g : Gap) : Alignment → ℕ
  | [] => 0
  | c::z => (if g = kind c ∨ kind c = .aligned then 0 else 1) + runs (kind c) z

theorem has_run (z : Alignment) (g : Gap) :
    (if (Ls z).length < z.length ∧ g ≠ .left then 1 else 0) +
    (if (Rs z).length < z.length ∧ g ≠ .right then 1 else 0) ≤ runs g z ∨
    (none,none) ∈ z := by
  induction z generalizing g with
  | nil => simp
  | cons c z ih =>
    specialize ih (kind c)
    rcases ih with ih | bad
    · rw [runs]
      rcases c with ⟨_ | a, _ | b⟩
      · exact .inr (by simp)
      all_goals
        left
        cases g <;> simp [Ls,Rs,List.filterMap_cons,kind] at ih ⊢ <;> split_ifs at * <;> first | omega | (simp_all only [not_false_eq_true,and_true]; omega)
    exact .inr (by simp [bad])

theorem gap_formula (z : Alignment) (g : Gap) (x y : ℝ) (h : (none,none) ∉ z) :
    gapScore x y g z = ((z.length:ℝ)-(Ls z).length + ((z.length:ℝ)-(Rs z).length))*x +
      (runs g z:ℝ)*y := by
  induction z generalizing g with
  | nil => simp [gapScore,Ls,Rs,runs]
  | cons c z ih =>
    simp only [List.mem_cons, not_or] at h
    simp only [gapScore,runs,ih _ h.2]
    rcases c with ⟨_ | a, _ | b⟩ <;> cases g <;>
      simp [Ls,Rs,kind] at * <;> ring

theorem fee_lower (z : Alignment) (x y : ℝ) (hy : 0 ≤ y)
    (h : (none,none) ∉ z) (same : (Ls z).length = (Rs z).length)
    (pos : (Ls z).length < z.length) :
    2*((z.length - (Ls z).length:ℕ):ℝ)*x + 2*y ≤ gapScore x y .aligned z := by
  have hr : 2 ≤ runs .aligned z := by
    simpa [pos,←same] using (has_run z .aligned).resolve_right h
  have hcy : (2:ℝ)*y ≤ (runs .aligned z:ℝ)*y :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hr) hy
  rw [gap_formula z _ _ _ h,Nat.cast_sub pos.le,←same]
  linarith
end GridSampling
