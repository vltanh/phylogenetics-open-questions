module
public import QuartetMaximum.Formula

@[expose] public section
namespace QuartetMaximum

theorem leaves_pos (t : Tree) : 0<leaves t := by
  induction t with
  | leaf => decide
  | fork l r il ir => simp only [leaves]; omega

theorem twice_choose (n : ℕ) : 2*(n.choose 2 : ℤ) = (n:ℤ)*((n:ℤ)-1) := by
  have even : n*(n-1)%2=0 := by
    rcases (show n%2=0 ∨ n%2=1 by omega) with e|o
    · rw [Nat.mul_mod,e];simp
    · have e : (n-1)%2=0 := by omega
      rw [Nat.mul_mod,e];simp
  have mul := Nat.div_add_mod (n*(n-1)) 2
  rw [even,add_zero,←Nat.choose_two_right] at mul
  rcases n with _|n
  · simp
  · have z := congrArg (fun k : ℕ => (k:ℤ)) mul
    push_cast at z
    simpa [Nat.add_one_sub_one] using z

theorem toll_choose (a b : ℕ) :
    toll a b = 4*((a.choose 2 : ℤ)*(b.choose 2 : ℤ)) := by
  unfold toll
  calc
    _ = ((a:ℤ)*(a-1))*((b:ℤ)*(b-1)) := by ring
    _ = _ := by rw [←twice_choose,←twice_choose];ring

theorem branching (a b : ℕ) (pa : 0<a) (pb : 0<b) :
    value a+value b+toll a b≤value (a+b) ∧
    (value a+value b+toll a b=value (a+b) ↔ a≤b+1 ∧ b≤a+1) := by
  rcases le_total a b with ab|ba
  · obtain ⟨bound,eq⟩ := value_ordered (a+b) a b rfl ab
    exact ⟨bound,by rw [eq];omega⟩
  · obtain ⟨bound,eq⟩ := value_ordered (a+b) b a (by omega) ba
    rw [add_comm (value b),toll_swap b a] at bound eq
    exact ⟨bound,by rw [eq];omega⟩

theorem score_bound (t : Tree) :
    4*(quartets t : ℤ)≤value (leaves t) ∧
    (4*(quartets t : ℤ)=value (leaves t) ↔ evenlySplit t) := by
  induction t with
  | leaf => simp [quartets,leaves,evenlySplit,value]
  | fork l r il ir =>
    have z := branching (leaves l) (leaves r) (leaves_pos l) (leaves_pos r)
    refine ⟨?_,?_⟩
    · simp only [quartets,leaves,Nat.cast_add,Nat.cast_mul]
      rw [toll_choose] at z
      omega
    · simp only [evenlySplit,quartets,leaves,Nat.cast_add,Nat.cast_mul]
      rw [←il.2,←ir.2,←z.2,toll_choose]
      rw [toll_choose] at z
      omega

/-- The ordered representative of the recursively even tree on n leaves. -/
def canonical (n : ℕ) : Tree :=
  if _h : n<2 then .leaf else .fork (canonical (n/2)) (canonical ((n+1)/2))
termination_by n
decreasing_by all_goals omega

theorem canonical_spec (n : ℕ) (pos : 0<n) :
    leaves (canonical n)=n ∧ evenlySplit (canonical n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases small : n<2
    · have eq : n=1 := by omega
      subst n; simp [canonical,leaves,evenlySplit]
    · rw [canonical]
      simp only [small,↓reduceDIte,leaves,evenlySplit]
      obtain ⟨al,ae⟩ := ih (n/2) (by omega) (by omega)
      obtain ⟨bl,be⟩ := ih ((n+1)/2) (by omega) (by omega)
      simp only [al,bl,ae,be,true_and]
      omega

inductive SameShape : Tree → Tree → Prop
  | leaf : SameShape .leaf .leaf
  | fork {a b c d} : SameShape a c → SameShape b d → SameShape (.fork a b) (.fork c d)
  | swap {a b c d} : SameShape a d → SameShape b c → SameShape (.fork a b) (.fork c d)

theorem canon_shape (t : Tree) (good : evenlySplit t) : SameShape t (canonical (leaves t)) := by
  induction t with
  | leaf => simpa [leaves,canonical] using SameShape.leaf
  | fork l r il ir =>
    obtain ⟨gl,gr,lr,rl⟩ := good
    have les := leaves_pos l
    have res := leaves_pos r
    rw [leaves,canonical]
    simp only [show ¬ leaves l+leaves r<2 by omega,↓reduceDIte]
    rcases le_total (leaves l) (leaves r) with h|h
    · obtain ⟨a,b⟩ := split_of_close rfl h rl
      rw [←a,←b]
      exact SameShape.fork (il gl) (ir gr)
    · obtain ⟨a,b⟩ := split_of_close (a:=leaves r) (b:=leaves l)
        (n:=leaves l+leaves r) (by omega) h lr
      rw [←a,←b]
      exact SameShape.swap (il gl) (ir gr)

theorem maximum (t : Tree) :
    168*(quartets t : ℤ)≤numerator (leaves t) ∧
    (168*(quartets t : ℤ)=numerator (leaves t) ↔ evenlySplit t) := by
  rw [←closed_formula]
  obtain ⟨bound,eq⟩ := score_bound t
  constructor
  · omega
  · rw [←eq];omega

theorem attained (n : ℕ) (pos : 0<n) :
    ∃ t, leaves t=n ∧ 168*(quartets t : ℤ)=numerator n := by
  obtain ⟨size,bal⟩ := canonical_spec n pos
  refine ⟨canonical n,size,?_⟩
  simpa only [size] using (maximum (canonical n)).2.mpr bal

end QuartetMaximum
