module
public import Spine
@[expose] public section
noncomputable section
open LeafGrowth Filter Topology
namespace FiveLeaf

def double : ℕ → Tree → Tree
  | 0,t => t
  | h+1,t => .node (double h t) (double h t)

@[simp] theorem mass_double (h : ℕ) (t : Tree) : mass (double h t)=(2:ℝ)^h*mass t := by
  induction h with
  | zero => simp [double]
  | succ h ih => simp only [double,mass_node,ih,pow_succ];ring

def expand (h : ℕ) : Plan → Tree
  | .block t => double h t
  | .fork a b => .node (expand h a) (expand h b)

@[simp] theorem mass_expand (h : ℕ) (p : Plan) : mass (expand h p)=(2:ℝ)^h*size p := by
  induction p <;> simp [expand, *];ring

theorem base_scale (N x s : ℝ) : base (s*N) (s*x)=s^5*base N x := by unfold base;ring

theorem balance_remainder (N : ℝ) (h : ℕ) (t : Tree) :
    raw N (double h t)-base N (mass (double h t)) =
      (2:ℝ)^h*(raw N t-base N (mass t)) := by
  induction h with
  | zero => simp [double]
  | succ h ih =>
    let x := mass (double h t)
    have id := gain_identity N x x
    simp only [gain,sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
      mul_zero,zero_mul,zero_div,add_zero] at id
    simp only [double,raw,mass_node,pow_succ]
    change (N-(x+x))*x^2*x^2 + _ + _ - base N (x+x) = _
    change raw N (double h t)-base N x=_ at ih
    linarith

theorem expansion_error (N : ℝ) (p : Plan) (fits : size p≤N) (h : ℕ) :
    |raw ((2:ℝ)^h*N) (expand h p) - (2:ℝ)^(5*h)*value N p| ≤
        (2:ℝ)^(2*h)*N*(size p)^4 := by
  let s := (2:ℝ)^h
  have sp : 0<s := by positivity
  have so : 1≤s := one_le_pow₀ (by norm_num : (1:ℝ)≤2)
  change |raw (s*N) (expand h p)- (2:ℝ)^(5*h)*value N p| ≤ _
  rw [Nat.mul_comm 5 h,Nat.mul_comm 2 h,pow_mul,pow_mul]
  change |raw (s*N) (expand h p)-s^5*value N p| ≤ s^2*N*(size p)^4
  induction p with
  | block t =>
    change |raw (s*N) (double h t)-s^5*base N (mass t)| ≤ s^2*N*(mass t)^4
    have big : mass t ≤ s*N := by
      have nn := (mass_pos t).le
      change mass t≤N at fits
      nlinarith [mul_nonneg (sub_nonneg.mpr so) (show 0≤N by linarith)]
    have rb := raw_bounds (s*N) t big
    have bb := base_bounds (mass_pos t).le big
    have err : |raw (s*N) t-base (s*N) (mass t)| ≤ (s*N)*(mass t)^4 := by
      rw [abs_le];constructor <;> linarith
    have rem := balance_remainder (s*N) h t
    rw [mass_double,base_scale] at rem
    change raw (s*N) (double h t)-s^5*base N (mass t) = s*_ at rem
    rw [rem,abs_mul,abs_of_pos sp]
    calc
      _ ≤ s*((s*N)*(mass t)^4) := mul_le_mul_of_nonneg_left err sp.le
      _ = _ := by ring
  | fork a b ha hb =>
    have pa := (size_pos a).le
    have pb := (size_pos b).le
    rw [size_fork] at fits ⊢
    have posN : 0≤N := by linarith
    have aa := ha (by linarith)
    have bb := hb (by linarith)
    let ea := raw (s*N) (expand h a)-s^5*value N a
    let eb := raw (s*N) (expand h b)-s^5*value N b
    have decomp : raw (s*N) (expand h (.fork a b))-s^5*value N (.fork a b) = ea+eb := by
      simp only [ea,eb,expand,value,raw,mass_expand]; change
        (s*N-(s*size a+s*size b))*(s*size a)^2*(s*size b)^2 + _ + _ -
        s^5*((N-(size a+size b))*(size a)^2*(size b)^2 + _ + _)=_; ring
    rw [decomp]
    have sumfour : (size a)^4+(size b)^4≤(size a+size b)^4 := by
      nlinarith only [show 0 ≤ 4*(size a)^3*size b+6*(size a)^2*(size b)^2+4*size a*(size b)^3 by positivity]
    have bound := mul_le_mul_of_nonneg_left sumfour (show 0≤s^2*N by positivity)
    calc
      _ ≤ |ea|+|eb| := abs_add_le ..
      _ ≤ s^2*N*(size a)^4+s^2*N*(size b)^4 := add_le_add aa bb
      _ ≤ _ := by linarith only [bound]

def score (p : Plan) := 30*value (size p) p/(size p)^5
def normalized (t : Tree) := 120*count t .a5/(mass t)^5

theorem exact_root (t : Tree) : exact (mass t) t=4*count t .a5 := by simp [exact]

theorem normalized_error (p : Plan) (h : ℕ) :
    |normalized (expand h p)-score p| ≤ 10/((2:ℝ)^h*size p)+30/((2:ℝ)^h)^3 := by
  let N := size p
  let s := (2:ℝ)^h
  let T := expand h p
  have np : 0<N := size_pos p
  have sp : 0<s := by positivity
  have massT : mass T=s*N := mass_expand h p
  have cnt := counts_sandwich (mass T) T le_rfl
  rw [exact_root,massT] at cnt
  have err := expansion_error N p le_rfl h
  rw [Nat.mul_comm 5 h,Nat.mul_comm 2 h,pow_mul,pow_mul] at err
  change |raw (s*N) T-s^5*value N p|≤s^2*N*N^4 at err
  have overall : |4*count T .a5-s^5*value N p|≤ (s*N)^4/3+s^2*N*N^4 := by
    rw [abs_le] at err ⊢;constructor <;> nlinarith only [cnt.1,cnt.2,err.1,err.2]
  have form : normalized T-score p=30/(s*N)^5*(4*count T .a5-s^5*value N p) := by
    simp only [normalized,score,massT];change 120*_/(s*N)^5-30*value N p/N^5=_
    field_simp;ring
  rw [show expand h p=T by rfl,form,abs_mul,abs_of_pos (show 0<30/(s*N)^5 by positivity)]
  calc
    _ ≤ 30/(s*N)^5*((s*N)^4/3+s^2*N*N^4) := mul_le_mul_of_nonneg_left overall (by positivity)
    _ = 10/(s*N)+30/s^3 := by field_simp;ring

end FiveLeaf
