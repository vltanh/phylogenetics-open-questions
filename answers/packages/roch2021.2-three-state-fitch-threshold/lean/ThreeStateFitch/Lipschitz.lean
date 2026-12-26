import ThreeStateFitch.Neutral

namespace ThreeStateFitch
noncomputable section

abbrev Term := ℝ × Fin 5 × Fin 5

def terms (θ : ℝ) : Fin 5 → List Term
  | 0 => [(1,0,0),(4,0,1),(2,0,2),(2,1,1),
      (2*θ^2/9,3,3),(4*θ^2/9,3,4),(-2*θ^2/9,4,4)]
  | 1 => [(2,0,0),(1,1,1),(2,1,2),(2*θ^2/9,4,4),(-2*θ^2/9,3,3)]
  | 2 => [(6,0,1),(1,2,2),(-4*θ^2/3,3,4)]
  | 3 => [(2*θ,0,3),(4*θ,1,3),(2*θ,2,3),(2*θ,0,4),(2*θ,1,4),
      (θ^2/3,3,3),(2*θ^2/3,3,4),(2*θ^2/3,4,4)]
  | 4 => [(2*θ,0,3),(2*θ,1,4),(2*θ,2,4),(-2*θ^2/3,3,3),(-θ^2/3,4,4)]

def termSum : List Term → Message → ℝ
  | [], _ => 0
  | (c,i,j)::ts, m => c*m i*m j+termSum ts m

def termMass : List Term → ℝ
  | [] => 0
  | (c,_,_)::ts => |c|+termMass ts

lemma next_as_terms (θ : ℝ) (m : Message) (i : Fin 5) :
    next θ m i=termSum (terms θ i) m := by
  fin_cases i <;> simp [terms,termSum,next,x,y,z,d,e] <;> ring

lemma termMass_nonneg (ts : List Term) : 0 ≤ termMass ts := by
  induction ts with
  | nil => exact le_rfl
  | cons t ts ih => rcases t with ⟨c,i,j⟩; simp only [termMass]; positivity

lemma termMass_bound {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (i : Fin 5) :
    termMass (terms θ i) ≤ 16 := by
  have hθsq : θ^2 ≤ 1 := by nlinarith [sq_nonneg θ,mul_nonneg hθ (sub_nonneg.mpr hθ')]
  fin_cases i <;> simp [terms,termMass,abs_mul,abs_div,abs_pow,abs_of_nonneg hθ]
  all_goals nlinarith [sq_nonneg θ]

lemma product_close {a b c d ε : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hc : 0 ≤ c) (hc' : c ≤ 1) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hε : 0 ≤ ε) (hac : |a-c| ≤ ε) (hbd : |b-d| ≤ ε) :
    |a*b-c*d| ≤ 2*ε := by
  have hid : a*b-c*d=(a-c)*b+c*(b-d) := by ring
  rw [hid]
  calc
    _ ≤ |a-c| * b+c*|b-d| := by
      simpa [abs_mul,abs_of_nonneg hb,abs_of_nonneg hc] using
        abs_add_le ((a-c)*b) (c*(b-d))
    _ ≤ ε*b+c*ε := add_le_add
      (mul_le_mul_of_nonneg_right hac hb) (mul_le_mul_of_nonneg_left hbd hc)
    _ ≤ 2*ε := by nlinarith [mul_le_mul_of_nonneg_left hb' hε,mul_le_mul_of_nonneg_right hc' hε]

lemma termSum_close {ε : ℝ} {m n : Message}
    (hε : 0 ≤ ε) (hm : ∀ i, 0 ≤ m i ∧ m i ≤ 1)
    (hn : ∀ i, 0 ≤ n i ∧ n i ≤ 1) (hclose : close ε m n) (ts : List Term) :
    |termSum ts m-termSum ts n| ≤ 2*ε*termMass ts := by
  induction ts with
  | nil => simp [termSum,termMass]
  | cons t ts ih =>
    rcases t with ⟨c,i,j⟩
    have hp := product_close (hm i).1 (hm i).2 (hm j).1 (hm j).2
      (hn i).1 (hn i).2 (hn j).1 (hn j).2 hε (hclose i) (hclose j)
    have hid : termSum ((c,i,j)::ts) m-termSum ((c,i,j)::ts) n =
        c*(m i*m j-n i*n j)+(termSum ts m-termSum ts n) := by simp [termSum]; ring
    rw [hid]
    calc
      _ ≤ |c| * |m i*m j-n i*n j|+|termSum ts m-termSum ts n| := by
        simpa [abs_mul] using abs_add_le (c*(m i*m j-n i*n j)) (termSum ts m-termSum ts n)
      _ ≤ |c| * (2*ε)+2*ε*termMass ts :=
        add_le_add (mul_le_mul_of_nonneg_left hp (abs_nonneg c)) ih
      _ = 2*ε*termMass ((c,i,j)::ts) := by simp [termMass]; ring

lemma good_box {m : Message} (hm : good m) : ∀ i, 0 ≤ m i ∧ m i ≤ 1 := by
  have hp := physical_bounds hm.1
  have hn := hm.1.2.2.2.2.2
  have he := hm.2.1
  have hed := hm.2.2.1
  have hd : 0 ≤ d m := le_trans he hed
  rcases hp with ⟨hx,hy,hz,hU,hdx,hey⟩
  intro i
  fin_cases i <;> change 0 ≤ _ ∧ _ ≤ 1
  all_goals constructor <;> dsimp [x,y,z,d,e] at * <;> linarith

/-- A deliberately coarse global finite-step continuity bound. -/
lemma next_close {θ ε : ℝ} {m n : Message}
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (hε : 0 ≤ ε)
    (hm : good m) (hn : good n) (hclose : close ε m n) :
    close (32*ε) (next θ m) (next θ n) := by
  intro i
  rw [next_as_terms,next_as_terms]
  have h1 := termSum_close hε (good_box hm) (good_box hn) hclose (terms θ i)
  have h2 := termMass_bound hθ hθ' i
  nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2*ε)]

lemma iterate_close {θ ε : ℝ} {m n : Message}
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (hε : 0 ≤ ε)
    (hm : good m) (hn : good n) (hclose : close ε m n) (k : ℕ) :
    close ((32:ℝ)^k*ε) (iterate θ k m) (iterate θ k n) := by
  induction k with
  | zero => simpa [iterate] using hclose
  | succ k ih =>
    have h := next_close hθ hθ' (by positivity) (iterate_good hθ hθ' hm k)
      (iterate_good hθ hθ' hn k) ih
    convert h using 1 <;> simp [iterate,pow_succ] <;> ring

lemma blind_close {w : ℝ} {m : Message} (hw : 0 ≤ w) (hm : good m) :
    close (signal w m) m (blind m) := by
  have he := hm.2.1
  have hed := hm.2.2.1
  have hd : 0 ≤ d m := le_trans he hed
  have hwe : 0 ≤ w*e m := mul_nonneg hw he
  simp only [d,e] at hd he hed hwe
  intro i
  fin_cases i <;> simp [blind,x,y,z,d,e,signal,abs_of_nonneg hd,abs_of_nonneg he]
  all_goals linarith

lemma baseDistance_close {r ε : ℝ} {m n : Message} (hclose : close ε m n) :
    baseDistance r m ≤ baseDistance r n+ε := by
  have hx : |x m-x (equilibrium r)| ≤ |x n-x (equilibrium r)|+ε := by
    have h : |x m-x n| ≤ ε := hclose 0
    calc
      _ = |(x m-x n)+(x n-x (equilibrium r))| := by congr 1; ring
      _ ≤ |x m-x n|+|x n-x (equilibrium r)| := abs_add_le _ _
      _ ≤ |x n-x (equilibrium r)|+ε := by linarith
  have hy : |y m-y (equilibrium r)| ≤ |y n-y (equilibrium r)|+ε := by
    have h : |y m-y n| ≤ ε := hclose 1
    calc
      _ = |(y m-y n)+(y n-y (equilibrium r))| := by congr 1; ring
      _ ≤ |y m-y n|+|y n-y (equilibrium r)| := abs_add_le _ _
      _ ≤ |y n-y (equilibrium r)|+ε := by linarith
  have hz : |z m-z (equilibrium r)| ≤ |z n-z (equilibrium r)|+ε := by
    have h : |z m-z n| ≤ ε := hclose 2
    calc
      _ = |(z m-z n)+(z n-z (equilibrium r))| := by congr 1; ring
      _ ≤ |z m-z n|+|z n-z (equilibrium r)| := abs_add_le _ _
      _ ≤ |z n-z (equilibrium r)|+ε := by linarith
  have hxn : |x n-x (equilibrium r)| ≤ baseDistance r n := le_max_left _ _
  have hyn : |y n-y (equilibrium r)| ≤ baseDistance r n :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hzn : |z n-z (equilibrium r)| ≤ baseDistance r n :=
    (le_max_right _ _).trans (le_max_right _ _)
  unfold baseDistance at hxn hyn hzn ⊢
  apply max_le
  · linarith
  · apply max_le <;> linarith

end
end ThreeStateFitch
