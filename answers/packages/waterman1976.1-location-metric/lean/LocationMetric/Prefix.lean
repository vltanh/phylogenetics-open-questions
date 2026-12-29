module
public import LocationMetric.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LocationMetric
open scoped ENNReal NNReal
variable {α : Type} [DecidableEq α]

namespace PrefixDP

def diagonal (z : List α) : List (Column α) := z.map fun a => (some a, some a)

def Ready (x y : List α) (i j : ℕ) (cs : List (Column α)) : Prop :=
  IsAlignment (x.take i) (y.take j) cs ∧ (cs = [] ∨ EndsWithEdit cs)

def tail (x : List α) (i r : ℕ) := (x.take i).drop (i - r)

omit [DecidableEq α] in
lemma tail_length {x : List α} {i r : ℕ} (hi : i ≤ x.length) (hr : r ≤ i) :
    (tail x i r).length = r := by
  rw [tail, List.length_drop, List.length_take_of_le hi]
  omega

omit [DecidableEq α] in
lemma append_tail (x : List α) (i r : ℕ) :
    x.take (i - r) ++ tail x i r = x.take i := by
  simpa only [tail, List.take_take, min_eq_left (Nat.sub_le i r)] using
    List.take_append_drop (i - r) (x.take i)

omit [DecidableEq α] in
lemma peel_tail {x before z : List α} {i : ℕ} (hi : i ≤ x.length)
    (h : before ++ z = x.take i) :
    z.length ≤ i ∧ before = x.take (i - z.length) ∧ z = tail x i z.length := by
  have l := congrArg List.length h
  rw [List.length_append, List.length_take_of_le hi] at l
  have e := List.append_inj (h.trans (append_tail x i z.length).symm)
    (by rw [List.length_take_of_le (show i - z.length ≤ x.length by omega)]; omega)
  exact ⟨by omega,e⟩

omit [DecidableEq α] in
lemma projections (z : List α) :
    (diagonal z).filterMap Prod.fst = z ∧ (diagonal z).filterMap Prod.snd = z := by
  simp [diagonal, List.filterMap_map]

omit [DecidableEq α] in
lemma split_run {cs : List (Column α)} (valid : ∀ c ∈ cs, c ≠ (none, none)) :
    ∃ pre z, (pre = [] ∨ EndsWithEdit pre) ∧ cs = pre ++ diagonal z := by
  induction cs using List.reverseRecOn with
  | nil => exact ⟨[],[],Or.inl rfl,rfl⟩
  | append_singleton cs c ih =>
    by_cases he : c.1 = c.2
    · obtain ⟨pre,z,hpre,eq⟩ := ih (fun k hk => valid k (by simp [hk]))
      have hn := valid c (by simp)
      obtain ⟨a,ha⟩ : ∃ a, c = (some a,some a) := by
        obtain ⟨a,b⟩ := c
        change a = b at he
        subst b
        cases a with
        | none => exact False.elim (hn rfl)
        | some a => exact ⟨a,rfl⟩
      exact ⟨pre,z ++ [a],hpre,by simp [eq,ha,diagonal]⟩
    · exact ⟨cs ++ [c],[],Or.inr ⟨cs,c,rfl,he⟩,by simp [diagonal]⟩

omit [DecidableEq α] in
lemma remove_run {x y : List α} {i j : ℕ} (hi : i ≤ x.length) (hj : j ≤ y.length)
    {cs : List (Column α)} (h : IsAlignment (x.take i) (y.take j) cs) :
    ∃ r pre, MatchingSuffix x y i j r ∧ Ready x y (i-r) (j-r) pre ∧
      cs = pre ++ diagonal (tail x i r) := by
  obtain ⟨pre,z,hpre,rfl⟩ := split_run h.2.2
  obtain ⟨left,right,valid⟩ := h
  rw [List.filterMap_append, (projections z).1] at left
  rw [List.filterMap_append, (projections z).2] at right
  obtain ⟨li,e1,t1⟩ := peel_tail hi left
  obtain ⟨lj,e2,t2⟩ := peel_tail hj right
  exact ⟨z.length,pre,⟨le_min li lj,t1.symm.trans t2⟩,
    ⟨⟨e1,e2,fun c hc => valid c (List.mem_append_left _ hc)⟩,hpre⟩,
    congrArg (fun w => pre ++ diagonal w) t1⟩

omit [DecidableEq α] in
lemma add_run {x y : List α} {i j r : ℕ} {pre : List (Column α)}
    (hs : MatchingSuffix x y i j r) (h : Ready x y (i-r) (j-r) pre) :
    IsAlignment (x.take i) (y.take j) (pre ++ diagonal (tail x i r)) := by
  have e : tail x i r = tail y j r := hs.2
  refine ⟨?_,?_,?_⟩
  · rw [List.filterMap_append, h.1.1, (projections _).1, append_tail]
  · rw [List.filterMap_append, h.1.2.1, (projections _).2, e, append_tail]
  · intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact h.1.2.2 c hc
    · obtain ⟨a,_,rfl⟩ := List.mem_map.mp hc
      simp

omit [DecidableEq α] in
lemma cons_append {x : List α} {p i : ℕ} {a : Option α} (h : Consumes x p i a) :
    x.take p ++ a.toList = x.take i := by
  cases a with
  | none => simp [Consumes] at h; simp [h]
  | some a =>
    obtain ⟨rfl,hx⟩ := h
    rw [List.take_add_one,hx]

omit [DecidableEq α] in
lemma cons_before {x : List α} {p i : ℕ} {a : Option α} (h : Consumes x p i a) :
    p ≤ i := by
  cases a <;> simp [Consumes] at h <;> omega

omit [DecidableEq α] in
lemma cons_cut {x before : List α} {a : Option α} {i : ℕ}
    (hi : i ≤ x.length) (h : before ++ a.toList = x.take i) :
    ∃ p, Consumes x p i a ∧ before = x.take p := by
  cases a with
  | none => exact ⟨i,rfl,by simpa using h⟩
  | some a =>
    have l := congrArg List.length h
    rw [List.length_append, List.length_take_of_le hi] at l
    have e : i = before.length + 1 := by simpa using l.symm
    rw [e,List.take_add_one] at h
    obtain ⟨e1,e2⟩ := List.append_inj h
      (by rw [List.length_take_of_le (show before.length ≤ x.length by omega)])
    refine ⟨before.length,⟨e,?_⟩,e1⟩
    cases he : x[before.length]? <;> simp [he] at e2 ⊢
    exact e2.symm

omit [DecidableEq α] in
lemma project_last (cs : List (Column α)) (c : Column α) (f : Column α → Option α) :
    (cs ++ [c]).filterMap f = cs.filterMap f ++ (f c).toList := by
  rw [List.filterMap_append]
  cases e : f c <;> simp [e]

omit [DecidableEq α] in
lemma add_edit {x y : List α} {p q i j : ℕ} {a b : Option α}
    {cs : List (Column α)} (edge : EditEdge x y p q i j a b)
    (h : IsAlignment (x.take p) (y.take q) cs) :
    IsAlignment (x.take i) (y.take j) (cs ++ [(a,b)]) := by
  refine ⟨?_,?_,?_⟩
  · rw [project_last,h.1]; exact cons_append edge.1
  · rw [project_last,h.2.1]; exact cons_append edge.2.1
  · intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact h.2.2 c hc
    · rw [List.mem_singleton.mp hc]
      intro he
      exact edge.2.2 ((Prod.mk.inj he).1.trans (Prod.mk.inj he).2.symm)

omit [DecidableEq α] in
lemma remove_edit {x y : List α} {i j : ℕ} (hi : i ≤ x.length) (hj : j ≤ y.length)
    {cs : List (Column α)} {c : Column α} (ne : c.1 ≠ c.2)
    (h : IsAlignment (x.take i) (y.take j) (cs ++ [c])) :
    ∃ p q, EditEdge x y p q i j c.1 c.2 ∧ IsAlignment (x.take p) (y.take q) cs := by
  obtain ⟨left,right,valid⟩ := h
  rw [project_last] at left right
  obtain ⟨p,hp,lp⟩ := cons_cut hi left
  obtain ⟨q,hq,lq⟩ := cons_cut hj right
  exact ⟨p,q,⟨hp,hq,ne⟩,lp,lq,fun k hk => valid k (List.mem_append_left _ hk)⟩

lemma edit_reset (prices : Prices α) (spacing : Spacing) (cs rest : List (Column α))
    (c : Column α) (ne : c.1 ≠ c.2) (run : ℕ) :
    costFrom prices spacing run (cs ++ [c] ++ rest) =
      costFrom prices spacing run (cs ++ [c]) + costFrom prices spacing 0 rest := by
  induction cs generalizing run with
  | nil => simp [costFrom, ne]
  | cons d ds ih =>
    simp only [List.cons_append, costFrom]
    split <;> rw [ih]
    simp [add_assoc]

lemma ready_reset (prices : Prices α) (spacing : Spacing) (pre rest : List (Column α))
    (h : pre = [] ∨ EndsWithEdit pre) :
    cost prices spacing (pre ++ rest) = cost prices spacing pre + cost prices spacing rest := by
  rcases h with rfl | ⟨cs,c,rfl,ne⟩
  · simp [cost, costFrom]
  · exact edit_reset prices spacing cs rest c ne 0

lemma run_value (prices : Prices α) (spacing : Spacing) (z : List α)
    (rest : List (Column α)) (run : ℕ) :
    costFrom prices spacing run (diagonal z ++ rest) =
      costFrom prices spacing (run + z.length) rest := by
  induction z generalizing run with
  | nil => simp [diagonal]
  | cons a z ih =>
    change costFrom prices spacing run ((some a,some a) :: (diagonal z ++ rest)) = _
    rw [costFrom, ite_eq_left rfl, ih, List.length_cons]
    congr 1
    omega

lemma free_run (prices : Prices α) (spacing : Spacing) (pre : List (Column α)) (z : List α)
    (h : pre = [] ∨ EndsWithEdit pre) :
    cost prices spacing (pre ++ diagonal z) = cost prices spacing pre := by
  have hzero := run_value prices spacing z [] 0
  simp [costFrom] at hzero
  rw [ready_reset prices spacing pre _ h]
  exact (congrArg (cost prices spacing pre + ·) hzero).trans (add_zero _)

lemma charged_run (prices : Prices α) (spacing : Spacing) (pre : List (Column α))
    (z : List α) (c : Column α) (ne : c.1 ≠ c.2) (h : pre = [] ∨ EndsWithEdit pre) :
    (cost prices spacing (pre ++ diagonal z ++ [c]) : ℝ≥0∞) =
      (prices c.1 c.2 : ℝ≥0∞) + cost prices spacing pre + spacing z.length := by
  rw [List.append_assoc, ready_reset prices spacing pre _ h]
  have hx := run_value prices spacing z [c] 0
  simp [costFrom,ne] at hx
  unfold cost
  rw [hx, ENNReal.coe_add, ENNReal.coe_add]
  ac_rfl

end PrefixDP

end LocationMetric
