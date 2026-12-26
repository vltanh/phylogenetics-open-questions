import RateBounds
import LevelBounds

namespace SackinProbabilities.Arrangements
open Finset Real

/-- One bit for every potential cherry on the bottom of the complete tree. -/
abbrev Pattern : ℕ→Type
  | 0 => Bool
  | k+1 => Pattern k × Pattern k

def budget : (k : ℕ) → Pattern k → ℕ
  | 0,p => if (p : Bool)=true then 1 else 0
  | k+1,p => budget k p.1 + budget k p.2

def realize : (k : ℕ) → Pattern k → Plane
  | 0,p => if (p : Bool)=true then Tree.node () .nil .nil else .nil
  | k+1,p => .node () (realize k p.1) (realize k p.2)

theorem size (k : ℕ) (p : Pattern k) : (realize k p).numNodes+1=2^k+budget k p := by
  induction k with
  | zero => cases p <;> decide
  | succ k ih =>
    have a := ih p.1; have b := ih p.2
    simp only [realize,Tree.numNodes,budget,pow_succ]; omega

theorem budget_le (k : ℕ) (p : Pattern k) : budget k p≤2^k := by
  induction k with
  | zero => cases p <;> decide
  | succ k ih => have a := ih p.1; have b := ih p.2; rw [budget,pow_succ]; omega

theorem represents (k t : ℕ) (z : Plane) :
    z∈layer k t ↔ ∃ p : Pattern k, realize k p=z ∧ budget k p=t := by
  induction k generalizing t z with
  | zero =>
    constructor
    · intro h
      by_cases e:t=0
      · simp [layer,e] at h; exact ⟨false,by simp [realize,h],by simp [budget,e]⟩
      · by_cases v:t=1
        · simp [layer,v] at h; exact ⟨true,by simp [realize,h],by simp [budget,v]⟩
        · simp [layer,e,v] at h
    · rintro ⟨p,rfl,rfl⟩; cases p <;> simp [layer,budget,realize]
  | succ k ih =>
    cases z with
    | nil => simp [layer,Tree.pairwiseNode,realize]
    | node u l r =>
      cases u
      constructor
      · intro h
        obtain ⟨a,b,eq,hl,hr⟩ : ∃ a b, a+b=t ∧ l∈layer k a ∧ r∈layer k b := by
          simpa [layer,Tree.pairwiseNode,Finset.mem_antidiagonal] using h
        obtain ⟨p,hp,vp⟩ := (ih _ _).mp hl
        obtain ⟨q,hq,vq⟩ := (ih _ _).mp hr
        exact ⟨(p,q),by simp [realize,hp,hq],by simp [budget,vp,vq,eq]⟩
      · rintro ⟨⟨p,q⟩,eq,vt⟩
        change Tree.node () (realize k p) (realize k q)=Tree.node () l r at eq
        cases eq
        simp only [budget] at vt
        have hl := (ih _ _).mpr ⟨p,rfl,rfl⟩
        have hr := (ih _ _).mpr ⟨q,rfl,rfl⟩
        simpa [layer,Tree.pairwiseNode,Finset.mem_antidiagonal] using
          (show ∃ a b, a+b=t ∧ realize k p∈layer k a ∧ realize k q∈layer k b from ⟨_,_,vt,hl,hr⟩)

/-- Budgets of all blocks at height r, in left-to-right order. -/
def row : (k : ℕ)→(r : ℕ)→Pattern k→List ℕ
  | 0,_,p => [budget 0 p]
  | k+1,r,p => if r=k+1 then [budget (k+1) p] else row k r p.1 ++ row k r p.2

private theorem row_root (k : ℕ) (p : Pattern k) : row k k p=[budget k p] := by
  cases k <;> simp [row]

theorem row_facts (k r : ℕ) (hr : r≤k) (p : Pattern k) :
    (row k r p).length=2^(k-r) ∧ (row k r p).sum=budget k p ∧ ∀ x∈row k r p,x≤2^r := by
  induction k generalizing r with
  | zero =>
    have e:r=0 := by omega
    subst r
    simp [row]; exact budget_le ..
  | succ k ih =>
    by_cases eq : r=k+1
    · subst r; simp [row,budget_le]
    · have lt : r≤k := by omega
      obtain ⟨ls,lv,lb⟩ := ih r lt p.1
      obtain ⟨rs,rv,rb⟩ := ih r lt p.2
      simp only [row,if_neg eq,List.length_append,List.sum_append,List.mem_append,budget]
      rw [ls,rs,lv,rv,show k+1-r=k-r+1 by omega,pow_succ]
      exact ⟨by omega,rfl,by rintro x (h|h); exact lb x h; exact rb x h⟩

theorem log_yule (k : ℕ) (p : Pattern k) : -Real.log (yule (realize k p):ℝ) =
    ∑ i∈range k, levelCost (2^(i+1)-1) (row k (i+1) p) := by
  have yt (z : Plane) : 0<yule z := by induction z with
    | nil => decide
    | node u l r hi hj => exact div_pos (mul_pos hi hj) (by positivity)
  induction k with
  | zero => cases p <;> norm_num [realize,yule,Tree.numNodes]
  | succ k ih =>
    rw [sum_range_succ,row_root]
    have rsum : (∑ i∈range k,levelCost (2^(i+1)-1) (row (k+1) (i+1) p)) =
      (∑ i∈range k,levelCost (2^(i+1)-1) (row k (i+1) p.1))+
      (∑ i∈range k,levelCost (2^(i+1)-1) (row k (i+1) p.2)) := by
      rw [←sum_add_distrib]
      apply sum_congr rfl
      intro i h
      have hi := mem_range.mp h
      rw [row,if_neg (by omega)]
      simp [levelCost]
    rw [rsum,←ih,←ih]
    have a := size k p.1; have b := size k p.2
    have pos : 0<2^(k+1) := by positivity
    have eq : (realize k p.1).numNodes+(realize k p.2).numNodes+1 =
        2^(k+1)-1 + budget (k+1) p := by rw [budget,pow_succ]; omega
    have eq' : ((realize k p.1).numNodes:ℝ)+(realize k p.2).numNodes+1 =
        ((2^(k+1)-1:ℕ):ℝ)+budget (k+1) p := by exact_mod_cast eq
    have yl : (0:ℝ)<(yule (realize k p.1):ℝ) := by exact_mod_cast yt _
    have yr : (0:ℝ)<(yule (realize k p.2):ℝ) := by exact_mod_cast yt _
    simp only [realize,yule,Rat.cast_div,Rat.cast_mul,Rat.cast_add,Rat.cast_natCast,Rat.cast_one,levelCost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    rw [Real.log_div (mul_ne_zero yl.ne' yr.ne') (by positivity),Real.log_mul yl.ne' yr.ne',eq']
    ring


/-- The concentrated and evenly distributed positions are attainable together
at every level. The right daughter receives the odd remainder for spreading. -/
def cluster : (k : ℕ)→ℕ→Pattern k
  | 0,t => decide (0<t)
  | k+1,t => (cluster k (min t (2^k)),cluster k (t-2^k))

def spread : (k : ℕ)→ℕ→Pattern k
  | 0,t => decide (0<t)
  | k+1,t => (spread k (t/2),spread k (t-t/2))

theorem canonical_budget (k t : ℕ) (ht : t≤2^k) :
    budget k (cluster k t)=t ∧ budget k (spread k t)=t := by
  induction k generalizing t with
  | zero => interval_cases t <;> decide
  | succ k ih =>
    rw [pow_succ] at ht
    simp only [cluster,spread,budget]
    rw [(ih _ (min_le_right ..)).1,(ih _ (by omega : t-2^k≤2^k)).1,
      (ih _ (by omega : t/2≤2^k)).2,(ih _ (by omega : t-t/2≤2^k)).2]
    omega

private theorem cluster_fixed (k r : ℕ) (hr : r≤k) :
    (∀ x∈row k r (cluster k 0),x=0) ∧ (∀ x∈row k r (cluster k (2^k)),x=2^r) := by
  induction k generalizing r with
  | zero => have e : r=0 := Nat.eq_zero_of_le_zero hr; subst r; decide
  | succ k ih =>
    by_cases e:r=k+1
    · subst r; simp [row,(canonical_budget (k+1) 0 (Nat.zero_le _)).1,(canonical_budget _ _ le_rfl).1]
    · have lt : r≤k := by omega
      obtain ⟨empty,full⟩ := ih r lt
      simp only [row,if_neg e,cluster,Nat.zero_min,Nat.zero_sub,pow_succ,Prod.fst,Prod.snd,List.mem_append]
      rw [min_eq_right (by omega),show 2^k*2-2^k=2^k by omega]
      constructor
      · rintro x (v|v) <;> exact empty x v
      · rintro x (v|v) <;> exact full x v

private theorem fixed_count {L t : ℕ} (xs : List ℕ) (h : ∀ x∈xs,x=t) (e : t=0 ∨ t=L) :
    partialCount L xs=0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have eq := h x (by simp)
    have tail := ih (fun a m=>h a (List.mem_cons_of_mem _ m))
    change List.countP _ (x::xs)=0
    unfold partialCount at tail
    rcases e with rfl|rfl <;> simp only [List.countP_cons,eq,ne_eq,not_true_eq_false,false_and,and_false,decide_false,Bool.false_eq_true,if_false,add_zero] <;> exact tail

theorem cluster_rows (k t r : ℕ) (ht : t≤2^k) (hr : r≤k) :
    partialCount (2^r) (row k r (cluster k t))≤1 := by
  induction k generalizing r t with
  | zero =>
    have e : r=0 := by omega
    subst r; simp [row,partialCount,List.countP_cons]; split <;> omega
  | succ k ih =>
    by_cases e:r=k+1
    · subst r; simp [row,partialCount,List.countP_cons]; split <;> omega
    · have lr : r≤k := by omega
      have h := ht; rw [pow_succ] at h
      simp only [row,if_neg e,cluster,Prod.fst,Prod.snd]
      change (row k r (cluster k (min t (2^k))) ++ row k r (cluster k (t-2^k))).countP _ ≤ 1
      rw [List.countP_append]
      by_cases left:t≤2^k
      · rw [min_eq_left left,Nat.sub_eq_zero_of_le left]
        have empty := fixed_count _ (cluster_fixed k r lr).1 (Or.inl rfl : 0=0 ∨ 0=2^r)
        change partialCount _ _+partialCount _ _≤1
        rw [empty,add_zero]
        exact ih _ _ left lr
      · rw [min_eq_right (by omega)]
        have full := fixed_count _ (cluster_fixed k r lr).2 (Or.inr rfl : 2^r=0 ∨ 2^r=2^r)
        change partialCount _ _+partialCount _ _≤1
        rw [full,zero_add]
        exact ih _ _ (by omega) lr

private theorem spread_interval (k t r : ℕ) (ht:t≤2^k) (hr:r≤k) (x : ℕ)
    (mem : x∈row k r (spread k t)) :
    2^(k-r)*x<t+2^(k-r) ∧ t<2^(k-r)*x+2^(k-r) := by
  induction k generalizing r t with
  | zero =>
    have e:r=0 := by omega
    subst r
    rw [row_root,List.mem_singleton.mp mem] at *
    simp [canonical_budget _ _ ht] at *
  | succ k ih =>
    by_cases e:r=k+1
    · subst r; rw [row_root,List.mem_singleton] at mem
      rw [mem,(canonical_budget _ _ ht).2]; simp
    · have lr:r≤k := by omega
      have cap := ht; rw [pow_succ] at cap
      simp only [row,if_neg e,spread,Prod.fst,Prod.snd,List.mem_append] at mem
      have rec : ∃ a, (a=t/2 ∨ a=t-t/2) ∧
          2^(k-r)*x<a+2^(k-r) ∧ a<2^(k-r)*x+2^(k-r) := by
        rcases mem with m|m
        · exact ⟨_,Or.inl rfl,ih _ _ (by omega) lr m⟩
        · exact ⟨_,Or.inr rfl,ih _ _ (by omega) lr m⟩
      obtain ⟨a,eq,l,u⟩ := rec
      rw [show k+1-r=k-r+1 by omega,pow_succ,Nat.mul_right_comm (2^(k-r)) 2 x]
      rcases eq with rfl|rfl <;> omega

theorem spread_rows (k t r : ℕ) (ht:t≤2^k) (hr:r≤k) (x : ℕ) (h:x∈row k r (spread k t)) :
    x=t/2^(k-r) ∨ x=t/2^(k-r)+1 := by
  let m := 2^(k-r)
  have p : 0<m := by dsimp [m]; positivity
  obtain ⟨l,u⟩ := spread_interval k t r ht hr x h
  change m*x<t+m at l
  change t<m*x+m at u
  have d := Nat.div_add_mod t m
  have rem := Nat.mod_lt t p
  have lower : t/m<x+1 := (Nat.div_lt_iff_lt_mul p).mpr (by simpa [Nat.add_mul,Nat.mul_comm] using u)
  by_contra! fail
  change x≠t/m ∧ x≠t/m+1 at fail
  have ub := Nat.mul_le_mul_left m (show t/m+2≤x by omega)
  rw [Nat.mul_add] at ub; omega

private theorem yule_pos (z : Plane) : 0<yule z := by
  induction z with
  | nil => decide
  | node _ l r hl hr => exact div_pos (mul_pos hl hr) (by positivity)

/-- Extremal configurations at any budget, comparing probabilities of actual
individual Yule trees. -/
theorem individual_extrema (k t : ℕ) (ht : t≤2^k) (z : Plane) (member : z∈layer k t) :
    yule (realize k (spread k t)) ≤ yule z ∧ yule z ≤ yule (realize k (cluster k t)) := by
  obtain ⟨p,rfl,bp⟩ := (represents _ _ _).mp member
  have bound (i : ℕ) (mem : i∈range k) :
      levelCost (2^(i+1)-1) (row k (i+1) (cluster k t))≤levelCost (2^(i+1)-1) (row k (i+1) p) ∧
      levelCost (2^(i+1)-1) (row k (i+1) p)≤levelCost (2^(i+1)-1) (row k (i+1) (spread k t)) := by
    have h : i+1≤k := mem_range.mp mem
    have cp : 0<2^(i+1)-1 := by
      have pp : 0<2^i := by positivity
      rw [pow_succ]; omega
    obtain ⟨lp,sp,xp⟩ := row_facts k (i+1) h p
    obtain ⟨lc,sc,xc⟩ := row_facts k (i+1) h (cluster k t)
    obtain ⟨le,se,_⟩ := row_facts k (i+1) h (spread k t)
    have sz := canonical_budget k t ht
    exact ⟨concentrated_row cp (by positivity) _ _ xc xp (cluster_rows _ _ _ ht h) (by omega) (by omega),
      spread_row cp _ _ _ (spread_rows k t _ ht h) (by omega) (by omega)⟩
  have l := sum_le_sum (fun i h=>(bound i h).1)
  have u := sum_le_sum (fun i h=>(bound i h).2)
  rw [←log_yule,←log_yule,neg_le_neg_iff] at l u
  have pos (s : Pattern k) : (0:ℝ)<(yule (realize k s):ℝ) := by exact_mod_cast yule_pos _
  exact ⟨by exact_mod_cast (Real.log_le_log_iff (pos _) (pos _)).mp u,
    by exact_mod_cast (Real.log_le_log_iff (pos _) (pos _)).mp l⟩


private theorem yule_eq_iff_cost (k : ℕ) (p q : Pattern k) :
    yule (realize k p)=yule (realize k q) ↔
      (∑ i∈range k,levelCost (2^(i+1)-1) (row k (i+1) p))=
      (∑ i∈range k,levelCost (2^(i+1)-1) (row k (i+1) q)) := by
  rw [←log_yule,←log_yule,neg_inj]
  have hp : (0:ℝ)<(yule (realize k p):ℝ) := by exact_mod_cast yule_pos _
  have hq : (0:ℝ)<(yule (realize k q):ℝ) := by exact_mod_cast yule_pos _
  constructor
  · intro e;rw [e]
  · intro e
    exact_mod_cast le_antisymm ((Real.log_le_log_iff hp hq).mp e.le) ((Real.log_le_log_iff hq hp).mp e.ge)

/-- Complete equality conditions. At every nontrivial level a maximum contains
at most one partially occupied block. A minimum uses the two nearest block
counts to the common average. -/
theorem individual_ties (k : ℕ) (p : Pattern k) :
    let t := budget k p
    (yule (realize k (cluster k t))=yule (realize k p) ↔
      ∀ i<k,partialCount (2^(i+1)) (row k (i+1) p)≤1) ∧
    (yule (realize k p)=yule (realize k (spread k t)) ↔
      ∀ i<k,∀ x∈row k (i+1) p,x=t/2^(k-(i+1)) ∨ x=t/2^(k-(i+1))+1) := by
  dsimp only
  let t := budget k p
  have cap := budget_le k p
  have cz := canonical_budget k t cap
  have costs (i : ℕ) (hi:i<k) :
      let c := 2^(i+1)-1
      let L := 2^(i+1)
      let d := t/2^(k-(i+1))
      let X := row k (i+1) p
      let P := row k (i+1) (cluster k t)
      let S := row k (i+1) (spread k t)
      (levelCost c P≤levelCost c X ∧ (levelCost c P=levelCost c X ↔ partialCount L X≤1)) ∧
      (levelCost c X≤levelCost c S ∧ (levelCost c X=levelCost c S ↔ ∀ x∈X,x=d ∨ x=d+1)) := by
    dsimp only
    have cp : 0<2^(i+1)-1 := by
      have pp : 0<2^i := by positivity
      rw [pow_succ];omega
    obtain ⟨lp,sp,xp⟩ := row_facts k (i+1) hi p
    obtain ⟨lc,sc,xc⟩ := row_facts k (i+1) hi (cluster k t)
    obtain ⟨le,se,_⟩ := row_facts k (i+1) hi (spread k t)
    have cl := cluster_rows k t (i+1) cap hi
    have ev := spread_rows k t (i+1) cap hi
    change (row k (i+1) p).sum=t at sp
    exact ⟨⟨concentrated_row cp (by positivity) _ _ xc xp cl (by omega) (by omega),
      concentrated_eq_iff cp (by positivity) _ _ xc xp cl (by omega) (by omega)⟩,
      ⟨spread_row cp _ _ _ ev (by omega) (by omega),spread_eq_iff cp _ _ _ ev (by omega) (by omega)⟩⟩
  rw [yule_eq_iff_cost,yule_eq_iff_cost,
    sum_eq_sum_iff_of_le (fun i h=>(costs i (mem_range.mp h)).1.1),
    sum_eq_sum_iff_of_le (fun i h=>(costs i (mem_range.mp h)).2.1)]
  simp only [mem_range]
  exact ⟨forall_congr' (fun i=>forall_congr' (fun hi=>(costs i hi).1.2)),
    forall_congr' (fun i=>forall_congr' (fun hi=>(costs i hi).2.2))⟩

end SackinProbabilities.Arrangements
