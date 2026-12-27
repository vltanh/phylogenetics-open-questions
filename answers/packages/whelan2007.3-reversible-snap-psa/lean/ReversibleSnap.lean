module

public import ReversibleSnap.Defs

@[expose] public section

open scoped BigOperators
namespace ReversibleSnap

noncomputable section

theorem six_leaf_caterpillar_no_center :
    ∀ i : Fin 4, ∃ j : Fin 4, 1 < (i.val - j.val) + (j.val - i.val) := by
  decide +kernel

theorem depth_legality {I P : Type*} (D : ℕ) (inner : I → ℕ)
    (boundary : P → I) :
    ((∀ i, inner i ≤ D) ∧ (∀ p, D < inner (boundary p) + 1)) ↔
    ((∀ i, inner i ≤ D) ∧ (∀ p, inner (boundary p) = D)) := by
  constructor
  · rintro ⟨hinner,hboundary⟩
    exact ⟨hinner, fun p => by have := hinner (boundary p); have := hboundary p; omega⟩
  · rintro ⟨hinner,hboundary⟩
    exact ⟨hinner, fun p => by rw [hboundary p]; omega⟩

theorem slot_base (a b : ℕ) :
    slotCount 0 a b =
      (if (a, b) = (1, 0) then 1 else 0) + (if (a, b) = (0, 1) then 1 else 0) := by
  simp only [slotCount,legalShapes,List.filter_cons,List.filter_nil,Slot.tips,Slot.ports,
    Bool.and_eq_true,Nat.beq_eq_true_eq,Prod.ext_iff]
  by_cases h : a = 1 ∧ b = 0 <;> by_cases h' : a = 0 ∧ b = 1 <;>
    simp [h,h',eq_comm]

private def countSlots (l : List Slot) (a b : ℕ) : ℕ :=
  (l.filter fun s => s.tips == a && s.ports == b).length

private theorem count_fixed_fork (r : List Slot) (l : Slot) (a b : ℕ) :
    countSlots (r.map (Slot.fork l)) a b =
      if l.tips ≤ a ∧ l.ports ≤ b then countSlots r (a-l.tips) (b-l.ports) else 0 := by
  unfold countSlots
  rw [List.filter_map,List.length_map]
  by_cases h : l.tips ≤ a ∧ l.ports ≤ b
  · rw [ite_eq_left h]
    have hf : (fun s => ((Slot.fork l s).tips == a) && ((Slot.fork l s).ports == b)) =
        (fun s => (s.tips == a-l.tips) && (s.ports == b-l.ports)) := by
      funext s
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true,Nat.beq_eq_true_eq,Slot.tips,Slot.ports]
      omega
    simp only [Function.comp_def, hf]
  · rw [ite_eq_right h]
    have hf (s : Slot) :
        (((Slot.fork l s).tips == a) && ((Slot.fork l s).ports == b)) = false := by
      apply Bool.eq_false_iff.mpr
      intro he
      have ht : (((l.tips + s.tips) == a) && ((l.ports + s.ports) == b)) = true := he
      simp only [Bool.and_eq_true,Nat.beq_eq_true_eq] at ht
      exact h ⟨by omega, by omega⟩
    simp [Function.comp_def, hf]

private theorem cons_count (s : Slot) (l : List Slot) (a b : ℕ) :
    countSlots (s::l) a b = countSlots l a b + if s.tips = a ∧ s.ports = b then 1 else 0 := by
  unfold countSlots
  simp only [List.filter_cons,Bool.and_eq_true,Nat.beq_eq_true_eq]
  split <;> simp_all

private theorem count_forks (l r : List Slot) (a b : ℕ) :
    countSlots (l.flatMap fun x => r.map (Slot.fork x)) a b =
      ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1),
        countSlots l i j * countSlots r (a-i) (b-j) := by
  induction l with
  | nil => simp [countSlots]
  | cons s l ih =>
    have splitAppend : countSlots ((r.map (Slot.fork s)) ++ (l.flatMap fun x => r.map (Slot.fork x))) a b =
        countSlots (r.map (Slot.fork s)) a b + countSlots (l.flatMap fun x => r.map (Slot.fork x)) a b := by
      simp [countSlots,List.filter_append]
    have pick (i j : ℕ) :
        (if s.tips = i ∧ s.ports = j then 1 else 0) * countSlots r (a-i) (b-j) =
        if s.tips = i then (if s.ports = j then countSlots r (a-i) (b-j) else 0) else 0 := by
      by_cases hi : s.tips = i <;> by_cases hj : s.ports = j <;> simp [hi,hj]
    have inner (i : ℕ) :
        (∑ j ∈ Finset.range (b + 1),
          (if s.tips = i then if s.ports = j then countSlots r (a-i) (b-j) else 0 else 0)) =
        (if s.tips = i then if s.ports ≤ b then countSlots r (a-i) (b-s.ports) else 0 else 0) := by
      by_cases hi : s.tips = i <;> simp [hi, Finset.sum_ite_eq]
    have outer :
        (∑ i ∈ Finset.range (a + 1),
          if s.tips = i then if s.ports ≤ b then countSlots r (a-i) (b-s.ports) else 0 else 0) =
        if s.tips ≤ a ∧ s.ports ≤ b then countSlots r (a-s.tips) (b-s.ports) else 0 := by
      rw [Finset.sum_ite_eq]
      by_cases ha : s.tips ≤ a <;> by_cases hb : s.ports ≤ b <;> simp [ha,hb]
    rw [List.flatMap_cons,splitAppend,count_fixed_fork,ih]
    simp_rw [cons_count, add_mul,Finset.sum_add_distrib,pick,inner,outer]
    exact add_comm _ _

theorem slot_convolution (h a b : ℕ) :
    slotCount (h + 1) a b =
      (if (a, b) = (1, 0) then 1 else 0) +
      ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1),
        slotCount h i j * slotCount h (a - i) (b - j) := by
  change countSlots (Slot.tip :: (legalShapes h).flatMap
    (fun l => (legalShapes h).map (Slot.fork l))) a b = _
  rw [cons_count,count_forks]
  change (∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1),
      slotCount h i j * slotCount h (a-i) (b-j)) +
      (if 1 = a ∧ 0 = b then 1 else 0) = _
  simp [Prod.ext_iff,add_comm,eq_comm]

/-- Each ordered slot has at most twice as many leaves for each additional internal level. -/
theorem slot_capacity (h : ℕ) :
    (∀ s ∈ legalShapes h, s.tips + s.ports ≤ 2^h) ∧
      ∃ s ∈ legalShapes h, s.tips + s.ports = 2^h := by
  induction h with
  | zero =>
    constructor
    · intro s hs
      simp [legalShapes] at hs
      rcases hs with rfl | rfl <;> simp [Slot.tips, Slot.ports]
    · exact ⟨Slot.tip,by simp [legalShapes],by simp [Slot.tips,Slot.ports]⟩
  | succ h ih =>
    obtain ⟨upper,s,hs,hsum⟩ := ih
    constructor
    · intro t ht
      rw [legalShapes,List.mem_cons] at ht
      rcases ht with rfl | ht
      · simp only [Slot.tips, Slot.ports, Nat.add_zero]
        exact Nat.one_le_pow _ _ (by decide)
      · obtain ⟨l,hl,hlt⟩ := List.mem_flatMap.mp ht
        obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hlt
        have h₁ := upper l hl
        have h₂ := upper r hr
        simp only [Slot.tips,Slot.ports,pow_succ]
        omega
    · refine ⟨Slot.fork s s,?_,?_⟩
      · exact List.mem_cons.mpr (Or.inr (List.mem_flatMap.mpr
          ⟨s,hs,List.mem_map.mpr ⟨s,hs,rfl⟩⟩))
      · simp only [Slot.tips,Slot.ports,pow_succ]
        omega

/-- The initial slot count multiplies the complete binary slot capacity. -/
theorem centered_slot_capacity (h ports : ℕ) :
    (∀ slots : Fin ports → Slot, (∀ i, slots i ∈ legalShapes h) →
      ∑ i, ((slots i).tips + (slots i).ports) ≤ ports * 2^h) ∧
      ∃ slots : Fin ports → Slot, (∀ i, slots i ∈ legalShapes h) ∧
        ∑ i, ((slots i).tips + (slots i).ports) = ports * 2^h := by
  obtain ⟨upper,s,hs,hsum⟩ := slot_capacity h
  constructor
  · intro slots legal
    calc
      _ ≤ ∑ _ : Fin ports, 2^h := Finset.sum_le_sum fun i _ => upper _ (legal i)
      _ = _ := by simp
  · exact ⟨fun _ => s,fun _ => hs,by simp [hsum]⟩

theorem snap_proposal_symmetry {T F : Type*} [Fintype T] [Fintype F]
    (count : F → T → ℝ) (centers : ℝ) (t u : T) :
    snapProposal count centers t u = snapProposal count centers u t := by
  unfold snapProposal
  apply Finset.sum_congr rfl
  intro f _
  rw [mul_comm (count f t) (count f u)]

theorem snap_normalization {T F : Type*} [Fintype T] [Fintype F]
    (count : F → T → ℝ) (centers : ℝ) (hc : 0 < centers)
    (hnonnegative : ∀ f t, 0 ≤ count f t)
    (htotal : ∀ t, ∑ f, count f t = centers) (t : T) :
    (∑ u, snapProposal count centers t u) = 1 := by
  classical
  unfold snapProposal
  rw [Finset.sum_comm]
  have hterm (f : F) : (∑ u, count f t * count f u / (centers * forestWeight count f)) =
      count f t / centers := by
    rw [← Finset.sum_div,← Finset.mul_sum]
    change count f t * forestWeight count f / (centers * forestWeight count f) = _
    by_cases hw : forestWeight count f = 0
    · have hle : count f t ≤ forestWeight count f :=
        Finset.single_le_sum (fun i _ => hnonnegative f i) (Finset.mem_univ t)
      have hz : count f t = 0 := le_antisymm (hw ▸ hle) (hnonnegative f t)
      simp [hz]
    · field_simp [hc.ne',hw]
  simp_rw [hterm,← Finset.sum_div,htotal,div_self hc.ne']

theorem balanced_ball_fraction (m : ℕ) (hm : 3 ≤ m) :
    ((m.factorial : ℚ) * (2 : ℚ)^(m - 2) * ((m - 2).factorial : ℚ)) /
      (6 * (2 : ℚ)^(m - 3) * ((2 * m - 4).factorial : ℚ)) =
    ((m : ℚ) * ((m - 1 : ℕ) : ℚ)) /
      (3 * ((2 * m - 4).choose (m - 2) : ℚ)) := by
  have hrep : m - 3 + 1 = m - 2 := by omega
  have hmid : 2 * m - 4 - (m - 2) = m - 2 := by omega
  have hch := Nat.choose_mul_factorial_mul_factorial (n := 2*m-4) (k := m-2) (by omega)
  rw [hmid] at hch
  have hchQ := congrArg (fun n : ℕ => (n : ℚ)) hch
  push_cast at hchQ
  have hmf : (m.factorial : ℚ) =
      (m : ℚ) * ((m-1 : ℕ) : ℚ) * ((m-2).factorial : ℚ) := by
    have hm1 : m - 1 + 1 = m := by omega
    have hm2 : m - 2 + 1 = m - 1 := by omega
    conv_lhs => rw [← hm1, Nat.factorial_succ, hm1, ← hm2, Nat.factorial_succ, hm2]
    push_cast
    ring
  rw [hmf,← hrep,pow_succ,← hchQ]
  have hcp : 0 < ((2*m-4).choose (m-3+1) : ℚ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hcp' : 0 < ((2*m-4).choose (m-2) : ℚ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hf : (((m-2).factorial : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hrep,hcp.ne',hcp'.ne',hf]
  rw [hrep]
  ring

theorem psa_trace_acceptance {T B A : Type*}
    (backbone : A → T → B) (h : A → B → B → ℝ)
    (pluck insert : T → A → ℝ) (w : T → ℝ)
    (a : A) (t u : T)
    (hs : h a (backbone a t) (backbone a u) = h a (backbone a u) (backbone a t))
    (hh : 0 < h a (backbone a t) (backbone a u))
    (hp : 0 < w t * pluck t a * insert u a) :
    acceptFlow (w t * tracedProposal backbone h pluck insert a t u)
      (w u * tracedProposal backbone h pluck insert a u t) =
      (w t * tracedProposal backbone h pluck insert a t u) *
      min 1 ((w u * pluck u a * insert t a) / (w t * pluck t a * insert u a)) := by
  unfold acceptFlow tracedProposal
  rw [← hs]
  have hratio :
      (w u * (pluck u a * h a (backbone a t) (backbone a u) * insert t a)) /
          (w t * (pluck t a * h a (backbone a t) (backbone a u) * insert u a)) =
        (w u * pluck u a * insert t a) / (w t * pluck t a * insert u a) := by
    have hn : (w t * pluck t a * insert u a) ≠ 0 := hp.ne'
    have he (v : T) (b : ℝ) : w v * (pluck v a * h a (backbone a t) (backbone a u) * b) =
        (w v * pluck v a * b) * h a (backbone a t) (backbone a u) := by ring
    rw [he u,he t,mul_div_mul_right _ _ hh.ne']
  rw [hratio]

theorem psa_trace_balance {A : Type*} [Fintype A]
    (forward reverse : A → ℝ)
    (hf : ∀ a, 0 ≤ forward a) (hr : ∀ a, 0 ≤ reverse a) :
    (∑ a, acceptFlow (forward a) (reverse a)) =
      ∑ a, acceptFlow (reverse a) (forward a) := by
  have hmin (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : acceptFlow x y = min x y := by
    by_cases hzero : x = 0
    · simp [acceptFlow,hzero,min_eq_left hy]
    have hp : 0 < x := lt_of_le_of_ne hx (Ne.symm hzero)
    unfold acceptFlow
    by_cases h : y ≤ x
    · rw [min_eq_right ((div_le_iff₀ hp).mpr (by simpa)), min_eq_right h]
      field_simp
    · have hxy := le_of_not_ge h
      rw [min_eq_left ((le_div_iff₀ hp).mpr (by simpa)), min_eq_left hxy, mul_one]
  apply Finset.sum_congr rfl
  intro a _
  rw [hmin _ _ (hf a) (hr a),hmin _ _ (hr a) (hf a),min_comm]

private theorem minCost_le_value {α : Type*} [Fintype α] [Nonempty α]
    (f : α → ℝ) (a : α) : minCost f ≤ f a :=
  Finset.inf'_le f (Finset.mem_univ a)

private theorem minCost_witness {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    ∃ a, minCost f = f a := by
  obtain ⟨a,_,ha⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
  exact ⟨a,ha⟩

theorem boundary_minimum {I P O : Type*} [Fintype I] [Fintype P] [Fintype O]
    [Nonempty I] [Nonempty O] [DecidableEq P] (core : I → ℝ) (outside : P → I → O → ℝ) :
    minCost (fun x : I × (P → O) => core x.1 + ∑ p, outside p x.1 (x.2 p)) =
      minCost (fun i => core i + ∑ p, minCost (outside p i)) := by
  classical
  let cost := fun i => core i + ∑ p, minCost (outside p i)
  have chosen (i : I) (p : P) : ∃ a, minCost (outside p i) = outside p i a :=
    minCost_witness (outside p i)
  choose atBoundary hBoundary using chosen
  apply le_antisymm
  · obtain ⟨i,hi⟩ := minCost_witness cost
    change minCost _ ≤ minCost cost
    rw [hi]
    have h := minCost_le_value
      (fun x : I × (P → O) => core x.1 + ∑ p, outside p x.1 (x.2 p)) (i, atBoundary i)
    simpa only [cost, hBoundary] using h
  · apply Finset.le_inf' Finset.univ_nonempty
    intro ⟨i,assign⟩ _
    exact (minCost_le_value cost i).trans
      (add_le_add_right (Finset.sum_le_sum (fun p _ => minCost_le_value (outside p i) (assign p))) _)

end

end ReversibleSnap
