import LayerAttainment

namespace DepthDiscounts
open Fitch Fitch.Safety
open scoped ENNReal

variable {α : Type} [DecidableEq α]

def height : History α → ℕ
  | .leaf _ => 0
  | .fork _ l r => max (height l) (height r)+1

def segment (w : ℕ → NNReal) (i : ℕ) : ℕ → List NNReal
  | 0 => []
  | n+1 => w (i+1) :: segment w (i+1) n

@[simp] theorem segment_length (w : ℕ → NNReal) (i n : ℕ) : (segment w i n).length = n := by
  induction n generalizing i <;> simp_all [segment]

/-- Pad short leaves by monochromatic binary descendants on the prescribed complete shape. -/
def pad : (ws : List NNReal) → History α → Weighted.Coloring α (full ws)
  | [], t => .leaf (color t)
  | _::ws, .leaf a => .fork a (pad ws (.leaf a)) (pad ws (.leaf a))
  | _::ws, .fork a l r => .fork a (pad ws l) (pad ws r)

omit [DecidableEq α] in
@[simp] theorem pad_state (ws : List NNReal) (t : History α) : Weighted.state (pad ws t) = color t := by
  cases ws <;> cases t <;> rfl

theorem pad_message (ws : List NNReal) (t : History α) (bounded : height t ≤ ws.length) :
    Weighted.message (pad ws t) = rootSet t := by
  induction ws generalizing t with
  | nil =>
    cases t with
    | leaf _ => rfl
    | fork a l r => simp [height] at bounded
  | cons w ws ih =>
    cases t with
    | leaf a => simp [pad,Weighted.message,ih (.leaf a) (by simp [height]),rootSet,combine]
    | fork a l r =>
      have h := Nat.succ_le_succ_iff.mp bounded
      simp only [pad,Weighted.message,rootSet,ih l ((le_max_left ..).trans h),
        ih r ((le_max_right ..).trans h)]

private theorem toll_real (w : NNReal) (x y : α) :
    ENNReal.ofReal ((w:ℝ)*change x y) = Weighted.toll w x y := by
  by_cases h : x=y <;> simp [change,Weighted.toll,h]

private theorem join_cost (w : ℕ → NNReal) (i : ℕ) (a : α) (l r : History α) :
    ENNReal.ofReal (depthCost (fun j => (w j:ℝ)) (.fork a l r) i) =
      (Weighted.toll (w (i+1)) a (color l) + ENNReal.ofReal (depthCost (fun j => (w j:ℝ)) l (i+1))) +
      (Weighted.toll (w (i+1)) a (color r) + ENNReal.ofReal (depthCost (fun j => (w j:ℝ)) r (i+1))) := by
  have ch (x : α) : 0 ≤ (w (i+1):ℝ)*change a x := by unfold change; split <;> positivity
  have co (t : History α) := nonneg_depth (fun j => (w j:ℝ)) (fun j => (w j).property) t (i+1)
  change ENNReal.ofReal (_*(_+_) + _ + _) = _
  rw [mul_add]
  have e := add_nonneg (ch (color l)) (ch (color r))
  rw [ENNReal.ofReal_add (add_nonneg e (co l)) (co r),ENNReal.ofReal_add e (co l),
    ENNReal.ofReal_add (ch (color l)) (ch (color r))]
  simp only [toll_real]
  simp only [add_assoc]
  congr 1
  apply add_left_comm

theorem pad_cost (w : ℕ → NNReal) (i n : ℕ) (t : History α) (bounded : height t ≤ n) :
    Weighted.cost (pad (segment w i n) t) = ENNReal.ofReal (depthCost (fun j => (w j:ℝ)) t i) := by
  induction n generalizing i t with
  | zero =>
    cases t with
    | leaf a => simp [segment,pad,Weighted.cost,depthCost]
    | fork a l r => simp [height] at bounded
  | succ n ih =>
    cases t with
    | leaf a =>
      simp [segment,pad,Weighted.cost,pad_state,ih (i+1) (.leaf a) (by simp [height]),
        depthCost,color,Weighted.toll]
    | fork a l r =>
      have h := Nat.succ_le_succ_iff.mp bounded
      simp only [segment,pad,Weighted.cost,pad_state,join_cost,
        ih (i+1) l ((le_max_left ..).trans h),ih (i+1) r ((le_max_right ..).trans h)]

def erase : {s : Weighted.Shape} → Weighted.Coloring α s → History α
  | _, .leaf a => .leaf a
  | _, .fork a l r => .fork a (erase l) (erase r)

omit [DecidableEq α] in
@[simp] theorem erase_state {s : Weighted.Shape} (t : Weighted.Coloring α s) :
    color (erase t) = Weighted.state t := by cases t <;> rfl
@[simp] theorem erase_message {s : Weighted.Shape} (t : Weighted.Coloring α s) :
    rootSet (erase t) = Weighted.message t := by induction t <;> simp_all [erase,rootSet,Weighted.message]

omit [DecidableEq α] in
theorem erase_height (ws : List NNReal) (t : Weighted.Coloring α (full ws)) :
    height (erase t) = ws.length := by
  induction ws with
  | nil => cases t; rfl
  | cons w ws ih => cases t with | fork a l r => simp [erase,height,ih l,ih r]

omit [DecidableEq α] in
theorem pad_erase (ws : List NNReal) (t : Weighted.Coloring α (full ws)) :
    pad ws (erase t) = t := by
  induction ws with
  | nil => cases t; rfl
  | cons w ws ih => cases t with | fork a l r => simp [erase,pad,ih l,ih r]

/-- Lower bounds for all alphabets and binary witnesses of height exactly n. -/
theorem horizon_exact (w : ℕ → NNReal) (i n : ℕ) :
    (∀ t : History α, height t ≤ n →
      (rootSet t ≠ {color t} → (thresholds (segment w i n)).1 ≤ ENNReal.ofReal (depthCost (fun j => (w j:ℝ)) t i)) ∧
      (color t ∉ rootSet t → (thresholds (segment w i n)).2 ≤ ENNReal.ofReal (depthCost (fun j => (w j:ℝ)) t i))) ∧
    ((thresholds (segment w i n)).1 ≠ ⊤ → ∃ t : History Bool, height t = n ∧ ambiguousRoot t ∧
      ENNReal.ofReal (depthCost (fun j => (w j:ℝ)) t i) = (thresholds (segment w i n)).1) ∧
    ((thresholds (segment w i n)).2 ≠ ⊤ → ∃ t : History Bool, height t = n ∧ excludesRoot t ∧
      ENNReal.ofReal (depthCost (fun j => (w j:ℝ)) t i) = (thresholds (segment w i n)).2) := by
  let ws := segment w i n
  have len : ws.length=n := segment_length ..
  have eraseC (t : Weighted.Coloring Bool (full ws)) :
      ENNReal.ofReal (depthCost (fun j => (w j:ℝ)) (erase t) i) = Weighted.cost t := by
    have h : height (erase t) ≤ n := (erase_height ws t).trans_le len.le
    rw [← pad_cost w i n _ h]
    exact congrArg Weighted.cost (pad_erase ws t)
  refine ⟨?_,?_,?_⟩
  · intro t ht
    have v := Weighted.lower (pad ws t)
    rw [pad_message ws t (len ▸ ht),pad_state,full_radii] at v
    simpa only [ws,pad_cost w i n t ht] using v
  · intro finite
    obtain ⟨t,hs,hp,hc⟩ := (Weighted.exact_radii (full ws)).1 (by simpa only [full_radii] using finite)
    exact ⟨erase t,(erase_height ws t).trans len,by simpa [ambiguousRoot,hs] using hp,
      (eraseC t).trans (hc.trans (congrArg Prod.fst (full_radii ws)))⟩
  · intro finite
    obtain ⟨t,hs,hp,hc⟩ := (Weighted.exact_radii (full ws)).2 (by simpa only [full_radii] using finite)
    exact ⟨erase t,(erase_height ws t).trans len,by simpa [excludesRoot,hs] using hp,
      (eraseC t).trans (hc.trans (congrArg Prod.snd (full_radii ws)))⟩

inductive Failure where | ambiguity | exclusion

def Failure.bad (k : Failure) (t : History α) : Prop := match k with
  | .ambiguity => rootSet t ≠ {color t}
  | .exclusion => color t ∉ rootSet t

noncomputable def answer (w : ℕ → NNReal) (k : Failure) (n : ℕ) : ℝ≥0∞ := match k with
  | .ambiguity => (thresholds (segment w 0 n)).1
  | .exclusion => (thresholds (segment w 0 n)).2

private theorem answer_lower (w : ℕ → NNReal) (k : Failure) (t : History α) (n : ℕ)
    (h : height t ≤ n) (bad : k.bad t) :
    answer w k n ≤ ENNReal.ofReal (depthCost (fun j => (w j:ℝ)) t 0) := by
  have v := (horizon_exact w 0 n).1 t h
  cases k with
  | ambiguity => exact v.1 bad
  | exclusion => exact v.2 bad

private theorem answer_witness (w : ℕ → NNReal) (k : Failure) (n : ℕ) (fin : answer w k n ≠ ⊤) :
    ∃ t : History Bool, height t = n ∧ k.bad t ∧ ENNReal.ofReal (depthCost (fun j => (w j:ℝ)) t 0) = answer w k n := by
  cases k with
  | ambiguity => exact (horizon_exact (α:=Bool) w 0 n).2.1 fin
  | exclusion => exact (horizon_exact (α:=Bool) w 0 n).2.2 fin

theorem answer_antitone (w : ℕ → NNReal) (k : Failure) : Antitone (answer w k) := by
  intro n m nm
  by_cases fin : answer w k n = ⊤
  · simp [fin]
  obtain ⟨t,ht,bad,eq⟩ := answer_witness w k n fin
  exact (answer_lower w k t m (ht.trans_le nm) bad).trans_eq eq

/-- The decreasing finite answers converge to the literal infimum over all finite
two-state histories. This includes schedules whose infimum is never attained. -/
theorem horizon_limit (w : ℕ → NNReal) (k : Failure) :
    Filter.Tendsto (answer w k) Filter.atTop (nhds (ENNReal.ofReal (radius (fun j => (w j:ℝ)) k.bad))) := by
  have ne : ∃ t : History Bool, k.bad t := by
    cases k with
    | ambiguity => exact ⟨_,ambiguity 0⟩
    | exclusion => exact ⟨_,exclusion 0⟩
  letI : Nonempty {t : History Bool // k.bad t} := ⟨⟨ne.choose,ne.choose_spec⟩⟩
  have eq : radius (fun j => (w j:ℝ)) k.bad =
      ⨅ t : {t : History Bool // k.bad t}, depthCost (fun j => (w j:ℝ)) t.val 0 := by
    apply congrArg sInf
    ext x
    constructor
    · rintro ⟨t,hp,eq⟩
      exact ⟨⟨t,hp⟩,eq⟩
    · rintro ⟨⟨t,hp⟩,eq⟩
      exact ⟨t,hp,eq⟩
  rw [eq,ENNReal.ofReal_iInf]
  have total : (⨅ n, answer w k n) =
       ⨅ t : {t : History Bool // k.bad t}, ENNReal.ofReal (depthCost (fun j => (w j:ℝ)) t.val 0) := by
    apply le_antisymm
    · apply le_iInf
      rintro ⟨t,bad⟩
      exact (iInf_le _ (height t)).trans (answer_lower w k t (height t) le_rfl bad)
    · apply le_iInf
      intro n
      by_cases fin : answer w k n = ⊤
      · simp [fin]
      obtain ⟨t,_,bad,hc⟩ := answer_witness w k n fin
      exact (iInf_le _ (⟨t,bad⟩ : {t : History Bool // k.bad t})).trans_eq hc
  rw [←total]
  exact tendsto_atTop_iInf (answer_antitone w k)

variable {β : Type} [DecidableEq β]

def recolor (f : α ↪ β) : History α → History β
  | .leaf a => .leaf (f a)
  | .fork a l r => .fork (f a) (recolor f l) (recolor f r)

omit [DecidableEq α] [DecidableEq β] in
@[simp] theorem recolor_state (f : α ↪ β) (t : History α) : color (recolor f t) = f (color t) := by
  cases t <;> rfl

private theorem combine_map (f : α ↪ β) (A B : Finset α) :
    combine (A.map f) (B.map f) = (combine A B).map f := by
  by_cases h : (A∩B).Nonempty
  · simp [combine,←Finset.map_inter,h]
  · simp [combine,←Finset.map_inter,h,Finset.map_union]

@[simp] theorem recolor_message (f : α ↪ β) (t : History α) :
    rootSet (recolor f t) = (rootSet t).map f := by
  induction t <;> simp_all [recolor,rootSet,combine_map]

@[simp] theorem recolor_cost (w : ℕ → ℝ) (f : α ↪ β) (t : History α) (i : ℕ) :
    depthCost w (recolor f t) i = depthCost w t i := by
  induction t generalizing i <;> simp_all [recolor,depthCost,recolor_state,change]

@[simp] theorem recolor_bad (k : Failure) (f : α ↪ β) (t : History α) :
    k.bad (recolor f t) ↔ k.bad t := by
  cases k with
  | ambiguity =>
    simp only [Failure.bad,recolor_message,recolor_state,←Finset.map_singleton f (color t)]
    exact not_congr (Finset.map_injective f).eq_iff
  | exclusion => simp [Failure.bad]

/-- Binary witnesses dominate any actual failing history of any alphabet on its own horizon. -/
theorem binary_replacement (w : ℕ → NNReal) (k : Failure) (t : History α) (bad : k.bad t) :
    ∃ b : History Bool, height b = height t ∧ k.bad b ∧
       depthCost (fun j => (w j:ℝ)) b 0 ≤ depthCost (fun j => (w j:ℝ)) t 0 := by
  have lower := answer_lower w k t (height t) le_rfl bad
  obtain ⟨b,h,fail,c⟩ := answer_witness w k _ (ne_top_of_le_ne_top ENNReal.ofReal_ne_top lower)
  refine ⟨b,h,fail,(ENNReal.ofReal_le_ofReal_iff ?_).mp (c.trans_le lower)⟩
  exact nonneg_depth _ (fun j => (w j).property) _ _

/-- The unbounded failure radius on any alphabet containing two distinct states agrees
with the literal binary radius, for either failure criterion. -/
theorem radius_alphabet (w : ℕ → NNReal) (k : Failure) (f : Bool ↪ α) :
    sInf {x : ℝ | ∃ t : History α, k.bad t ∧ depthCost (fun j => (w j:ℝ)) t 0 = x} =
      radius (fun j => (w j:ℝ)) k.bad := by
  let v (j : ℕ) : ℝ := w j
  have hw (j) : 0≤v j := (w j).property
  obtain ⟨b,hb⟩ : ∃ b : History Bool, k.bad b := by
    cases k with
    | ambiguity => exact ⟨_,ambiguity 0⟩
    | exclusion => exact ⟨_,exclusion 0⟩
  let costs : Set ℝ := {x | ∃ t : History α, k.bad t ∧ depthCost v t 0 = x}
  have low : BddBelow costs := ⟨0,by rintro _ ⟨t,_,rfl⟩; exact nonneg_depth v hw t 0⟩
  have ne : costs.Nonempty := ⟨_,recolor f b,(recolor_bad k f b).2 hb,rfl⟩
  change sInf costs = sInf (failureCosts v k.bad)
  apply le_antisymm
  · apply le_csInf (s:=failureCosts v k.bad) ⟨_,b,hb,rfl⟩
    rintro _ ⟨t,ht,rfl⟩
    exact csInf_le low ⟨recolor f t,(recolor_bad k f t).2 ht,recolor_cost v f t 0⟩
  · apply le_csInf ne
    rintro _ ⟨t,ht,rfl⟩
    obtain ⟨s,_,bad,c⟩ := binary_replacement w k t ht
    exact (radius_le v hw k.bad s bad).trans c

end DepthDiscounts
