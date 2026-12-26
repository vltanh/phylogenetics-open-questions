module
public import CladeTriplets.Sort
@[expose] public noncomputable section
namespace CladeTriplets
open scoped Classical
open Finset
variable {n : ℕ} {T S : Tree n} {U V A B H : Clade n} {a b c : Fin n}

abbrev Rule (n : ℕ) := Fin n → Fin n → Fin n → Prop

def flag (p : Prop) : ℚ := if p then 1 else 0

def score (w : Fin n → ℚ) (P : Rule n) : Score n :=
  fun a b c => if Distinct a b c ∧ P a b c then w a * w b * w c else 0

def hits (P : Rule n) (a b c : Fin n) :=
  flag (P a b c) + flag (P a c b) + flag (P b a c) +
  flag (P b c a) + flag (P c a b) + flag (P c b a)

theorem score_volume (T S : Tree n) (w : Fin n → ℚ) (P : Rule n)
    (test : ℕ → ℕ → Prop) (m : ℚ)
    (h : ∀ a b c, hits P a b c = m * flag (test (shape T a b c) (shape S a b c))) :
    volume (score w P) = m * tripleWeight T S w test := by
  rw [volume_sort _ (by intro a b c t;simp [score,t])]
  simp only [volume,tripleWeight,mul_sum]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro c _
  rw [ordered]
  split
  next i =>
    have t : sym (score w P) a b c = (w a * w b * w c) * hits P a b c := by
      have u := i.1.ne
      have v := i.2.ne
      have r := (i.1.trans i.2).ne
      simp only [sym,score,Distinct,hits,flag,ne_eq,u,v,r,u.symm,v.symm,r.symm,not_false_eq_true,
        true_and,mul_add,mul_ite,mul_one,mul_zero]
      simp only [mul_comm,mul_left_comm]
    rw [t,h]
    simp only [flag,i,true_and]
    split <;> ring
  next k => rw [ite_eq_right (by tauto),mul_zero]

def agree (T S : Tree n) : Rule n := fun a b c => shows T a b c ∧ shows S a b c
def conflict (T S : Tree n) : Rule n := fun a b c => shows T a b c ∧ shows S a c b

theorem agree_count (T S : Tree n) (w : Fin n → ℚ) :
    volume (score w (agree T S)) =
      2 * tripleWeight T S w (fun i j => i ≠ 0 ∧ i = j) := by
  apply score_volume
  intro a b c
  simp only [hits,agree,shows_swap (a:=b) (b:=a) (c:=c),shows_swap (a:=c) (b:=a) (c:=b),
    shows_swap (a:=c) (b:=b) (c:=a),← shape_first (a:=a) (b:=b) (c:=c),← shape_second (a:=a) (b:=b) (c:=c),
    ← shape_third (a:=a) (b:=b) (c:=c)]
  rcases shape_cases T a b c with i|i|i|i <;>
    rcases shape_cases S a b c with j|j|j|j <;> norm_num [flag,i,j]

theorem conflict_count (T S : Tree n) (w : Fin n → ℚ) :
    volume (score w (conflict T S)) =
      tripleWeight T S w (fun i j => i ≠ 0 ∧ j ≠ 0 ∧ i ≠ j) := by
  rw [← one_mul (tripleWeight ..)]
  apply score_volume
  intro a b c
  simp only [hits,conflict,shows_swap (a:=b) (b:=a) (c:=c),shows_swap (a:=c) (b:=a) (c:=b),
    shows_swap (a:=c) (b:=b) (c:=a),← shape_first (a:=a) (b:=b) (c:=c),← shape_second (a:=a) (b:=b) (c:=c),
    ← shape_third (a:=a) (b:=b) (c:=c)]
  rcases shape_cases T a b c with i|i|i|i <;>
    rcases shape_cases S a b c with j|j|j|j <;> norm_num [flag,i,j]

theorem resolved_count (T S : Tree n) (w : Fin n → ℚ) :
    volume (score w (shows T)) =
      2 * tripleWeight T S w (fun i _ => i ≠ 0) := by
  apply score_volume
  intro a b c
  simp only [hits,shows_swap (a:=b) (b:=a) (c:=c),shows_swap (a:=c) (b:=a) (c:=b),
    shows_swap (a:=c) (b:=b) (c:=a),← shape_first (a:=a) (b:=b) (c:=c),← shape_second (a:=a) (b:=b) (c:=c),
    ← shape_third (a:=a) (b:=b) (c:=c)]
  rcases shape_cases T a b c with i|i|i|i <;> norm_num [flag,i]

end CladeTriplets
