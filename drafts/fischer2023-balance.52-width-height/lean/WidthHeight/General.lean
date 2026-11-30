module

public import WidthHeight.Extrema
public import MaximumWidth.Recurrence
public import MaximumWidth.Shape

@[expose] public section
namespace WidthHeight
open MaximumWidth

-- BEGIN SHARED DEFINITIONS
/-- The actual largest depth occupied by a vertex. The type parameter h
is only an ambient height bound and is not used as the denominator. -/
def generalHeight (h : ℕ) (t : Rooted h) : ℕ :=
  (Finset.range (h+1)).sup fun d => if 0<generalWidth h t d then d else 0

def generalRatio (h : ℕ) (t : Rooted h) : ℚ :=
  (generalPeak h t : ℚ)/(generalHeight h t : ℚ)

def profileHeight (row : List ℕ) : ℕ :=
  (Finset.range row.length).sup fun d => if 0<row.getD d 0 then d else 0

def profileRatio (row : List ℕ) : ℚ :=
  (profilePeak row : ℚ)/(profileHeight row : ℚ)

def ratioState (h : ℕ) (t : Rooted h) : ℚ × ℕ :=
  (generalRatio h t,encodeProfile (profile h t))

def joinRatioStates (children : Multiset (ℚ × ℕ)) : ℚ × ℕ :=
  let row := 1 :: sumProfiles (children.map fun s => decodeProfile s.2)
  (profileRatio row,encodeProfile row)
-- END SHARED DEFINITIONS

theorem occupied_le_generalHeight (h : ℕ) (t : Rooted h) (d : ℕ)
    (occupied : 0<generalWidth h t d) : d≤generalHeight h t := by
  have fits : d≤h := by
    by_contra! above
    rw [general_width_above h t d above] at occupied
    omega
  have levelBound := Finset.le_sup
    (f:=fun i => if 0<generalWidth h t i then i else 0)
    (Finset.mem_range.mpr (by omega : d<h+1))
  simpa only [generalHeight, if_pos occupied] using levelBound

theorem above_generalHeight (h : ℕ) (t : Rooted h) (d : ℕ)
    (above : generalHeight h t<d) : generalWidth h t d=0 := by
  by_contra! pos
  have bound := occupied_le_generalHeight h t d (by omega)
  omega

private theorem generalWidth_first_level (h : ℕ)
    (c : {ms : Multiset (Rooted h) // 2 ≤ ms.card}) :
    generalWidth (h + 1) (.inr c) 1 = c.val.card := by
  change (c.val.map (fun x => generalWidth h x 0)).sum = c.val.card
  simp only [generalWidth, sum_constants, Nat.mul_one]

theorem generalHeight_pos (h : ℕ) (t : Rooted h) (many : 2≤leafCount h t) :
    0<generalHeight h t := by
  cases h with
  | zero => simp [leafCount] at many
  | succ h =>
    cases t with
    | inl u => simp [leafCount] at many
    | inr c =>
      have level := generalWidth_first_level h c
      have occupied : 0<generalWidth (h+1) (.inr c) 1 := by
        rw [level]
        have := c.property
        omega
      exact occupied_le_generalHeight (h+1) (.inr c) 1 occupied

theorem equidepth_width_above (h : ℕ) (t : Rooted h) (d e : ℕ)
    (same : EqualDepth h t d) (above : d<e) : generalWidth h t e=0 := by
  induction h generalizing d e with
  | zero =>
    have zero : d=0 := same
    cases e with
    | zero => omega
    | succ e => rfl
  | succ h ih =>
    cases t with
    | inl u =>
      have zero : d=0 := same
      cases e with
      | zero => omega
      | succ e => rfl
    | inr c =>
      cases d with
      | zero => exact False.elim same
      | succ d =>
        cases e with
        | zero => omega
        | succ e =>
          change (c.val.map (fun x => generalWidth h x e)).sum=0
          have zero : c.val.map (fun x => generalWidth h x e)=c.val.map (fun _ => 0) := by
            apply Multiset.map_congr rfl
            intro x hx
            exact ih x d e (same x hx) (by omega)
          rw [zero,sum_constants,Nat.mul_zero]

theorem equidepth_height (h : ℕ) (t : Rooted h) (d : ℕ)
    (same : EqualDepth h t d) : generalHeight h t=d := by
  have wd : generalWidth h t d=leafCount h t := (general_level h t d).2.mpr same
  have occupied : 0<generalWidth h t d := by rw [wd]; exact general_leaves_pos h t
  have lower := occupied_le_generalHeight h t d occupied
  apply le_antisymm ?_ lower
  apply Finset.sup_le
  intro e _
  by_cases pos : 0<generalWidth h t e
  · rw [if_pos pos]
    by_contra! above
    rw [equidepth_width_above h t d e same above] at pos
    omega
  · rw [if_neg pos]
    exact Nat.zero_le _

theorem level_one_zero_iff_leaf (h : ℕ) (t : Rooted h) :
    generalWidth h t 1=0 ↔ EqualDepth h t 0 := by
  cases h with
  | zero => simp [generalWidth,EqualDepth]
  | succ h =>
    cases t with
    | inl u => simp [generalWidth,EqualDepth]
    | inr c =>
      rw [generalWidth_first_level h c]
      change c.val.card = 0 ↔ False
      exact iff_false_intro (ne_of_gt (lt_of_lt_of_le (by decide : 0 < 2) c.property))

/-- An actual height of one means a single root with only leaf children:
precisely the star shape, independent of the ambient type bound. -/
theorem height_one_iff_star (h : ℕ) (t : Rooted h) (many : 2≤leafCount h t) :
    generalHeight h t=1 ↔ EqualDepth h t 1 := by
  constructor
  · intro heightOne
    cases h with
    | zero => simp [leafCount] at many
    | succ h =>
      cases t with
      | inl u => simp [leafCount] at many
      | inr c =>
        have zero : (c.val.map fun x => generalWidth h x 1).sum=0 := by
          exact above_generalHeight (h+1) (.inr c) 2 (by omega)
        have each := (multiset_additivity c.val (fun _=>0)
          (fun x=>generalWidth h x 1) (fun _ _=>Nat.zero_le _)).2
        have sum0 : (c.val.map (fun _ : Rooted h => 0)).sum=0 := by
          rw [sum_constants,Nat.mul_zero]
        have entries := each.mp (sum0.trans zero.symm)
        intro x hx
        exact (level_one_zero_iff_leaf h x).mp (entries x hx).symm
  · exact equidepth_height h t 1

theorem general_ratio_bound (h : ℕ) (t : Rooted h) (many : 2≤leafCount h t) :
    generalRatio h t≤(leafCount h t : ℚ) ∧
      (generalRatio h t=(leafCount h t : ℚ) ↔ EqualDepth h t 1) := by
  have heightPositive := generalHeight_pos h t many
  have ht : (0:ℚ)<(generalHeight h t : ℚ) := by exact_mod_cast heightPositive
  have hOne : (1:ℚ)≤(generalHeight h t : ℚ) := by exact_mod_cast heightPositive
  have leavesPositive : (0:ℚ)<(leafCount h t : ℚ) := by
    exact_mod_cast general_leaves_pos h t
  have peakBound : (generalPeak h t : ℚ)≤(leafCount h t : ℚ) := by
    exact_mod_cast (general_peak h t).1
  refine ⟨?_,?_⟩
  · unfold generalRatio
    apply (div_le_iff₀ ht).mpr
    nlinarith
  · constructor
    · intro eq
      have cross := (div_eq_iff (ne_of_gt ht)).mp eq
      have hq : (generalHeight h t : ℚ)=1 := by nlinarith
      have hn : generalHeight h t=1 := by exact_mod_cast hq
      exact (height_one_iff_star h t many).mp hn
    · intro star
      have hh := equidepth_height h t 1 star
      have peakEq := (general_peak h t).2.mpr
        ⟨1,(equal_depth_order h t 1 star).1,star⟩
      simp [generalRatio,hh,peakEq]

/-- All arbitrary-arity trees: maximum n, attained only by the star. -/
theorem arbitrary_ratio_maximum (n : ℕ) (many : 2≤n) :
    (∃ t : Rooted 1, leafCount 1 t=n ∧ generalRatio 1 t=(n : ℚ)) ∧
    ∀ (h : ℕ) (t : Rooted h), leafCount h t=n →
      generalRatio h t≤(n : ℚ) ∧
      (generalRatio h t=(n : ℚ) ↔ EqualDepth h t 1) := by
  let star : Rooted 1 := .inr ⟨Multiset.replicate n (), by
    change 2 ≤ (Multiset.replicate n (() : Unit)).card
    rw [Multiset.card_replicate]
    exact many⟩
  have sn : leafCount 1 star=n := by
    change ((Multiset.replicate n ()).map (fun _ => 1)).sum=n
    rw [sum_constants,Multiset.card_replicate,Nat.mul_one]
  have oneLevel : EqualDepth 1 star 1 := fun _ _ => rfl
  refine ⟨⟨star,sn,?_⟩,?_⟩
  · have r := (general_ratio_bound 1 star (by omega)).2.mpr oneLevel
    simpa [sn] using r
  · intro h t nt
    simpa [nt] using general_ratio_bound h t (by omega)

theorem list_getD_past (row : List ℕ) (d : ℕ) (past : row.length≤d) : row.getD d 0=0 := by
  induction row generalizing d with
  | nil => simp [List.getD]
  | cons x xs ih =>
    cases d with
    | zero => simp at past
    | succ d =>
      exact ih d (by simpa using past)

theorem profile_reports_height (h : ℕ) (t : Rooted h) :
    profileHeight (profile h t)=generalHeight h t := by
  apply le_antisymm
  · apply Finset.sup_le
    intro d _
    by_cases pos : 0<(profile h t).getD d 0
    · rw [if_pos pos]
      rw [profile_width] at pos
      exact occupied_le_generalHeight h t d pos
    · rw [if_neg pos]
      exact Nat.zero_le _
  · apply Finset.sup_le
    intro d _
    by_cases pos : 0<generalWidth h t d
    · rw [if_pos pos]
      have p : 0<(profile h t).getD d 0 := by rwa [profile_width]
      have fits : d<(profile h t).length := by
        by_contra! past
        rw [list_getD_past _ _ past] at p
        omega
      have levelBound := Finset.le_sup
        (f:=fun i => if 0<(profile h t).getD i 0 then i else 0)
        (Finset.mem_range.mpr fits)
      simpa only [profileHeight, if_pos p] using levelBound
    · rw [if_neg pos]
      exact Nat.zero_le _

theorem profile_reports_ratio (h : ℕ) (t : Rooted h) :
    profileRatio (profile h t)=generalRatio h t := by
  have widthEq : profilePeak (profile h t)=generalPeak h t := state_reports_width h t
  rw [profileRatio,widthEq,profile_reports_height,generalRatio]

/-- A two-coordinate recursive statistic, whose first coordinate is the
requested ratio and whose second coordinate stores the exact level profile. -/
theorem ratio_recursion (h : ℕ)
    (children : {ms : Multiset (Rooted h) // 2≤ms.card}) :
    ratioState (h+1) (.inr children)=joinRatioStates (children.val.map (ratioState h)) := by
  have same : (children.val.map (ratioState h)).map (fun s=>decodeProfile s.2)=
      children.val.map (profile h) := by
    rw [Multiset.map_map]
    apply Multiset.map_congr rfl
    intro x _
    exact profile_reversible (profile h x)
  unfold joinRatioStates
  rw [same]
  change (generalRatio (h+1) (.inr children),encodeProfile (profile (h+1) (.inr children)))=
    (profileRatio (profile (h+1) (.inr children)),encodeProfile (profile (h+1) (.inr children)))
  exact Prod.ext (profile_reports_ratio (h+1) (.inr children)).symm rfl

theorem ratio_leaf_state (h : ℕ) :
    ratioState (h+1) (.inl ())=(0,encodeProfile [1]) := by
  have r : generalRatio (h+1) (.inl ())=profileRatio [1] :=
    (profile_reports_ratio (h+1) (.inl ())).symm
  have z : profileRatio [1]=0 := by decide +kernel
  exact Prod.ext (r.trans z) rfl

theorem ratio_zero_state : ratioState 0 ()=(0,encodeProfile [1]) := by decide +kernel

/-- The eight-leaf alignment obstruction from question .48 also rules out
a scalar ratio update, even when n, height and peak of each daughter are given. -/
theorem no_summary_recursion :
    ¬ ∃ f : (ℕ×ℕ×ℕ) → (ℕ×ℕ×ℕ) → ℚ, ∀ a b : Binary,
      binaryRatio (.fork a b)=f (leaves a,height a,peak a) (leaves b,height b,peak b) := by
  rintro ⟨f,rule⟩
  let x := Binary.leaf
  let c := Binary.fork x x
  let b := Binary.fork x c
  let a := Binary.fork c b
  let a' := Binary.fork x (Binary.fork c c)
  have same : (leaves a,height a,peak a)=(leaves a',height a',peak a') := by decide +kernel
  have different : binaryRatio (.fork a b)≠binaryRatio (.fork a' b) := by decide +kernel
  apply different
  calc
    binaryRatio (.fork a b)=f (leaves a,height a,peak a) (leaves b,height b,peak b) := rule a b
    _=f (leaves a',height a',peak a') (leaves b,height b,peak b) := congrArg (fun p=>f p _) same
    _=binaryRatio (.fork a' b) := (rule a' b).symm

theorem height_shape_invariant {a b : Binary} (same : SameShape a b) : height a=height b := by
  induction same with
  | leaf => rfl
  | aligned _ _ ia ib => simp [height,ia,ib]
  | reversed _ _ ia ib => simp [height,ia,ib,Nat.max_comm]

theorem ratio_shape_invariant {a b : Binary} (same : SameShape a b) :
    binaryRatio a=binaryRatio b := by
  rw [binaryRatio,binaryRatio,peak_invariant same,height_shape_invariant same]

end WidthHeight
