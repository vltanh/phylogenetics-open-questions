import DigitSum

namespace CollessCounts

private theorem dyadic_total (d : ℕ) : 2*digitTotal (2^d)=d*2^d := by
  induction d with
  | zero => norm_num [digitTotal_succ]
  | succ d ih => rw [pow_succ',digitTotal_even]; nlinarith only [ih]

/-- Translation by a leading binary digit. -/
theorem digitTotal_translate (d x : ℕ) (cap : x≤2^d) :
    digitTotal (2^d+x) = digitTotal (2^d)+x+digitTotal x := by
  induction d generalizing x with
  | zero =>
    have : x≤1 := by simpa using cap
    interval_cases x <;> norm_num [digitTotal_succ,show ones 1=1 by simpa using ones_odd 0]
  | succ d ih =>
    rw [pow_succ'] at cap ⊢
    let u := x/2
    have fit : u≤2^d := by dsimp [u]; omega
    by_cases even : x%2=0
    · rw [show x=2*u by dsimp [u]; omega,←Nat.mul_add,digitTotal_even,ih _ fit,digitTotal_even,digitTotal_even]
      omega
    · have next : u+1≤2^d := by dsimp [u]; omega
      rw [show x=2*u+1 by dsimp [u]; omega,show 2*2^d+(2*u+1)=2*(2^d+u)+1 by ring,
        digitTotal_odd,ih _ fit,show 2^d+u+1=2^d+(u+1) by omega,ih _ next,digitTotal_even,digitTotal_odd]
      omega

/-- Reflection inside a full binary block. -/
theorem digitTotal_mirror (d x : ℕ) (cap : x≤2^d) :
    digitTotal (2^d-x)+d*x = digitTotal (2^d)+digitTotal x := by
  induction d generalizing x with
  | zero =>
    have : x≤1 := by simpa using cap
    interval_cases x <;> norm_num [digitTotal_succ]
  | succ d ih =>
    rw [pow_succ'] at cap ⊢
    let u := x/2
    have fit : u≤2^d := by dsimp [u]; omega
    have base := ih u fit
    by_cases even : x%2=0
    · rw [show x=2*u by dsimp [u]; omega,show 2*2^d-2*u=2*(2^d-u) by omega,
        digitTotal_even,digitTotal_even,digitTotal_even]
      have h : 2^d-u+u=2^d := by omega
      nlinarith only [base,h]
    · have fit' : u+1≤2^d := by dsimp [u]; omega
      have next := ih (u+1) fit'
      rw [show x=2*u+1 by dsimp [u]; omega,show 2*2^d-(2*u+1)=2*(2^d-(u+1))+1 by omega,
        digitTotal_odd,show 2^d-(u+1)+1=2^d-u by omega,digitTotal_even,digitTotal_odd]
      have h : 2^d-(u+1)+u+1=2^d := by omega
      nlinarith only [base,next,h]

def ProperSplit (s a : ℕ) : Prop :=
  0<a ∧ 2*a≤s ∧ digitTotal a+digitTotal (s-a)+a=digitTotal s

/-- All proper splits of N+x, N a power of two, arise by translating x
plus the proper smaller sides (including zero) of the reflected size N−x. -/
theorem reflected_splits (d x a : ℕ) (pos : 0<x) (cap : x≤2^d) :
    ProperSplit (2^d+x) a ↔ a=x ∨ ∃ b, ProperSplit (2^d-x) b ∧ a=x+b := by
  let N := 2^d
  have tr := digitTotal_translate d x cap
  have hx := digitTotal_mirror d x cap
  have center := dyadic_total d
  change ProperSplit (N+x) a ↔ a=x ∨ ∃ b, ProperSplit (N-x) b ∧ a=x+b
  change digitTotal (N+x)=digitTotal N+x+digitTotal x at tr
  change digitTotal (N-x)+d*x=digitTotal N+digitTotal x at hx
  change 2*digitTotal N=d*N at center
  change x≤N at cap
  have eqn (b : ℕ) (hb : 2*b≤N-x) :
      digitTotal (x+b)+digitTotal (N+x-(x+b))+(x+b)=digitTotal (N+x) ↔
      digitTotal b+digitTotal ((N-x)-b)+b=digitTotal (N-x) := by
    let z := N-x-b
    have bz : b+z+x=N := by dsimp [z]; omega
    have lm := digitTotal_mirror d z (by change z≤N; omega)
    have rm := digitTotal_mirror d b (by change b≤N; omega)
    change digitTotal (N-z)+d*z=digitTotal N+digitTotal z at lm
    change digitTotal (N-b)+d*b=digitTotal N+digitTotal b at rm
    rw [show N-z=x+b by omega] at lm
    have sum : d*b+d*z+d*x=d*N := by rw [←Nat.mul_add,←Nat.mul_add,bz]
    change _ ↔ digitTotal b+digitTotal z+b=digitTotal (N-x)
    rw [show N+x-(x+b)=N-b by omega]
    omega
  constructor
  · rintro ⟨pa, top,score⟩
    have low : x≤a := by
      by_contra! below
      let r := x-a
      have rx : a+r=x := by dsimp [r]; omega
      have shift := digitTotal_translate d r (by change r≤N; omega)
      change digitTotal (N+r)=digitTotal N+r+digitTotal r at shift
      rw [show N+x-a=N+r by omega,shift,tr] at score
      have ub := merge_bound a r
      rw [rx] at ub
      dsimp [r] at *; omega
    by_cases e : a=x
    · exact Or.inl e
    · let b := a-x
      have ab : a=x+b := by dsimp [b]; omega
      have hb : 2*b≤N-x := by omega
      exact Or.inr ⟨b,⟨by omega,hb,(eqn b hb).1 (ab ▸ score)⟩,ab⟩
  · rintro (rfl|⟨b,⟨_,hb,hscore⟩,rfl⟩)
    · exact ⟨pos,by omega,by rw [Nat.add_sub_cancel,tr]; omega⟩
    · exact ⟨by omega,by omega,(eqn _ hb).2 hscore⟩

/-- A height-d table stores just the proper smaller sides, without trial divisions. -/
def splitList : ℕ → ℕ → List ℕ
  | 0,_ => []
  | d+1,s =>
    if s≤2^d then splitList d s
    else let x := s-2^d
         x :: (splitList d (2^d-x)).map (x+·)

theorem splitList_spec (d s a : ℕ) (cap : s≤2^d) :
    a ∈ splitList d s ↔ ProperSplit s a := by
  induction d generalizing s a with
  | zero =>
    have : s≤1 := by simpa using cap
    simp only [splitList,List.not_mem_nil,false_iff,ProperSplit]
    omega
  | succ d ih =>
    rw [pow_succ'] at cap
    rw [splitList]
    split
    · exact ih _ _ (by assumption)
    · rename_i above
      let x := s-2^d
      have sum : s=2^d+x := by dsimp [x]; omega
      rw [show ProperSplit s a ↔ _ from sum ▸ reflected_splits d x a (by dsimp [x]; omega) (by dsimp [x]; omega)]
      change a ∈ x :: (splitList d (2^d-x)).map (x+·) ↔ _
      simp only [List.mem_cons,List.mem_map,ih _ _ (Nat.sub_le _ _),eq_comm (a:=a)]

theorem splitList_length (d s : ℕ) : (splitList d s).length ≤ d := by
  induction d generalizing s with
  | zero => simp [splitList]
  | succ d ih =>
    rw [splitList]; split
    · exact (ih _).trans (Nat.le_succ _)
    · simp only [List.length_cons,List.length_map]; exact Nat.succ_le_succ (ih _)

theorem splitList_nodup (d s : ℕ) (cap : s≤2^d) : (splitList d s).Nodup := by
  induction d generalizing s with
  | zero => simp [splitList]
  | succ d ih =>
    rw [splitList]
    split
    · exact ih _ (by assumption)
    · simp only [List.nodup_cons,List.mem_map]
      refine ⟨?_,List.Nodup.map (fun _ _ eq => Nat.add_left_cancel eq) (ih _ (Nat.sub_le _ _))⟩
      rintro ⟨a,ha,eq⟩
      have pos := ((splitList_spec d _ a (Nat.sub_le _ _)).1 ha).1
      omega

/-- Across s−1 height transitions for all offsets through s, at most s²d
proper root terms enter when s fits in d binary digits of capacity. -/
theorem sparse_terms_bound (d s : ℕ) :
    (s-1)*(∑ t ∈ Finset.range s, (splitList d (t+1)).length) ≤ s^2*d := by
  have rows := Finset.sum_le_sum (s:=Finset.range s) (fun i _ => splitList_length d (i+1))
  simp only [Finset.sum_const,Finset.card_range,smul_eq_mul] at rows
  simpa only [pow_two,mul_assoc] using Nat.mul_le_mul (Nat.sub_le s 1) rows

end CollessCounts
