module
public import Coordinates
public import Mathlib

@[expose] public section
namespace WeightedSunlet.CycleRoutes

/-- The ports and their corresponding labelled leaves. -/
inductive Vertex (n : ℕ) where
  | port : ZMod n → Vertex n
  | tip : ZMod n → Vertex n
  deriving DecidableEq

instance {n : ℕ} [NeZero n] : Fintype (Vertex n) := Fintype.ofEquiv (ZMod n ⊕ ZMod n)
  { toFun := Sum.elim Vertex.port Vertex.tip
    invFun := fun v => match v with | .port x => .inl x | .tip x => .inr x
    left_inv := by rintro (x|x) <;> rfl
    right_inv := by rintro (x|x) <;> rfl }

open Vertex
variable {n : ℕ} [NeZero n]

omit [NeZero n] in
private theorem cast_ne_zero {j : ℕ} (pos : 0 < j) (lt : j < n) : (j : ZMod n) ≠ 0 := by
  intro e
  have h := congrArg ZMod.val e
  simp [ZMod.val_natCast_of_lt lt, Nat.ne_of_gt pos] at h

/-- The literal undirected simple graph on the 2n vertices of a sunlet. -/
def graph (hn : 3 ≤ n) : SimpleGraph (Vertex n) where
  Adj
    | port x, port y => y = x + 1 ∨ x = y + 1
    | port x, tip y | tip y, port x => x = y
    | tip _, tip _ => False
  symm.symm := by rintro (x|x) (y|y) h <;> simp_all [or_comm]
  loopless.irrefl := by
    rintro (x|x)
    · have one : (1 : ZMod n) ≠ 0 := by
        exact_mod_cast (cast_ne_zero (n := n) (j := 1) (by decide) (by omega))
      simp [one]
    · exact id

/-- A list spelling a simple graph path; the start is kept separately. -/
inductive Route {V : Type*} (G : SimpleGraph V) : V → List V → V → Prop
  | nil (x) : Route G x [] x
  | step {x y z l} (adj : G.Adj x y) (tail : Route G y l z)
      (fresh : x ∉ y :: l) : Route G x (y :: l) z

theorem route_iff_walk {V : Type*} (G : SimpleGraph V) (x y : V) (l : List V) :
    Route G x l y ↔ ∃ p : G.Walk x y, p.IsPath ∧ p.support = x :: l := by
  constructor
  · intro h
    induction h with
    | nil x => exact ⟨.nil, by simp, rfl⟩
    | step adj _ fresh ih =>
      obtain ⟨p, hp, hs⟩ := ih
      refine ⟨.cons adj p, ?_, by simp [hs]⟩
      apply (SimpleGraph.Walk.isPath_def _).mpr
      rw [SimpleGraph.Walk.support_cons, hs]
      exact List.nodup_cons.mpr ⟨fresh, hs ▸ p.isPath_def.mp hp⟩
  · rintro ⟨p, hp, hs⟩
    induction p generalizing l with
    | nil =>
      simp at hs
      subst l
      exact .nil _
    | @cons x z y a p ih =>
      obtain ⟨m, hm⟩ : ∃ m, p.support = z :: m := ⟨p.support.tail, p.cons_tail_support.symm⟩
      simp [hm] at hs
      subst l
      have nd := (SimpleGraph.Walk.isPath_def _).mp hp
      simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at nd
      exact .step a (ih m (p.isPath_def.mpr nd.2) hm) (hm ▸ nd.1)

def endpoint (x d : ZMod n) (k : ℕ) : ZMod n := x + (k : ZMod n) * d

omit [NeZero n] in
private theorem endpoint_succ (x d : ZMod n) (k : ℕ) :
    endpoint x d (k+1) = endpoint (x+d) d k := by simp [endpoint]; ring

omit [NeZero n] in
private theorem endpoint_ne {x d : ZMod n} (sg : d = 1 ∨ d = -1)
    {k : ℕ} (hk : 0 < k) (lt : k < n) : endpoint x d k ≠ x := by
  have a := cast_ne_zero hk lt
  rcases sg with rfl | rfl <;> simpa [endpoint] using a

/-- After the initial port, traverse k edges in direction d, then take the pendant edge. -/
def tailArc (x d : ZMod n) : ℕ → List (Vertex n)
  | 0 => [tip x]
  | k+1 => port (x+d) :: tailArc (x+d) d k

omit [NeZero n] in
private theorem tip_mem {x d z : ZMod n} (k : ℕ) :
    tip z ∈ tailArc x d k ↔ z = endpoint x d k := by
  induction k generalizing x with
  | zero => simp [tailArc,endpoint]
  | succ k ih => simp [tailArc, endpoint_succ,ih]

omit [NeZero n] in
private theorem port_mem {x d z : ZMod n} (k : ℕ) :
    port z ∈ tailArc x d k → ∃ j, 0 < j ∧ j ≤ k ∧ z = endpoint x d j := by
  induction k generalizing x with
  | zero => simp [tailArc]
  | succ k ih =>
    simp only [tailArc,List.mem_cons,Vertex.port.injEq]
    rintro (h|h)
    · exact ⟨1,by omega,by omega,by simpa [endpoint] using h⟩
    · obtain ⟨j,p,b,e⟩ := ih h
      exact ⟨j+1,by omega,by omega,by simpa [endpoint_succ] using e⟩

omit [NeZero n] in
private theorem port_forward (hn : 3 ≤ n) (x d : ZMod n) (sg : d = 1 ∨ d = -1) :
    (graph hn).Adj (port x) (port (x+d)) := by
  change x+d=x+1 ∨ x=x+d+1
  rcases sg with rfl|rfl <;> simp

omit [NeZero n] in
theorem route_arc (hn : 3 ≤ n) (x d : ZMod n) (sg : d = 1 ∨ d = -1)
    {k : ℕ} (lt : k < n) :
    Route (graph hn) (port x) (tailArc x d k) (tip (endpoint x d k)) := by
  induction k generalizing x with
  | zero => simpa [tailArc,endpoint] using
      (Route.step (G := graph hn) (x := port x) (y := tip x) (show x=x from rfl)
        (.nil _) (by simp))
  | succ k ih =>
    rw [endpoint_succ]
    refine .step (port_forward hn x d sg) (ih (x+d) (by omega)) ?_
    intro h
    obtain ⟨j,pos,b,e⟩ := port_mem (k+1) h
    exact endpoint_ne sg pos (by omega) e.symm

omit [NeZero n] in
private theorem route_contains_port (hn : 3 ≤ n) {s : Vertex n} {y : ZMod n} {l}
    (r : Route (graph hn) s l (tip y)) (ne : s ≠ tip y) : port y ∈ s :: l := by
  generalize h : tip y = z at r
  induction r with
  | nil => exact (ne h.symm).elim
  | @step x v z l a t f ih =>
    by_cases e : v = tip y
    · subst v
      cases x with
      | port x => exact List.mem_cons.mpr (.inl (congrArg port (show x=y from a).symm))
      | tip x => exact (show False from a).elim
    · exact List.mem_cons_of_mem _ (ih e h)

omit [NeZero n] in
private theorem route_tip_start (hn : 3 ≤ n) {x y : ZMod n} {l}
    (p : Route (graph hn) (tip x) l (tip y)) (ne : x ≠ y) :
    ∃ m, l = port x :: m ∧ Route (graph hn) (port x) m (tip y) := by
  cases p with
  | nil => exact (ne rfl).elim
  | @step _ v _ m e tail _ =>
    cases v with
    | port v => obtain rfl := (show v=x from e); exact ⟨_,rfl,tail⟩
    | tip v => exact (show False from e).elim

omit [NeZero n] in
private theorem forced (hn : 3 ≤ n) (d : ZMod n) (sg : d = 1 ∨ d = -1)
    {k : ℕ} (lt : k < n) {x y : ZMod n} (ey : y = endpoint x d k)
    {l} (r : Route (graph hn) (port x) l (tip y))
    (noBack : port (x-d) ∉ l) : l = tailArc x d k := by
  induction k generalizing x l with
  | zero =>
    have eq : y=x := by simpa [endpoint] using ey
    clear ey
    subst y
    cases r with
    | @step _ v _ m a t fresh =>
      by_cases e : v = tip x
      · subst v
        cases t with
        | nil => rfl
        | @step _ w _ rest e tail f =>
          cases w with
          | port w =>
            have eq : w=x := e
            exact (fresh (by simp [eq])).elim
          | tip w => exact (show False from e).elim
      · exact (fresh (route_contains_port hn t e)).elim
  | succ k ih =>
    have xy : x ≠ y := by
      rw [ey]
      exact (endpoint_ne sg (by omega) lt).symm
    cases r with
    | @step _ v _ m adj t fresh =>
      cases v with
      | tip v =>
        obtain rfl := (show x=v from adj)
        obtain ⟨_,e,_⟩ := route_tip_start hn t xy
        exact (fresh (by simp [e])).elim
      | port v =>
        have e : v = x+d ∨ v = x-d := by
          change v=x+1 ∨ x=v+1 at adj
          rcases sg with rfl|rfl <;> rcases adj with h|h <;> first | left; linear_combination h | right; linear_combination h | left; linear_combination -h | right; linear_combination -h
        rcases e with rfl|rfl
        · congr 1
          apply ih (by omega) (by simpa [endpoint_succ] using ey) t
          simpa using (fun h => fresh (List.mem_cons_of_mem _ h))
        · exact (noBack (by simp)).elim

omit [NeZero n] in
private theorem chosen_direction (hn : 3 ≤ n) (x y d : ZMod n)
    (sg : d = 1 ∨ d = -1) {k : ℕ} (pos : 0 < k) (lt : k < n)
    (ey : y = endpoint x d k) {m}
    (r : Route (graph hn) (port x) (port (x+d)::m) (tip y)) :
    port (x+d)::m = tailArc x d k := by
  cases k with
  | zero => omega
  | succ k =>
    cases r with
    | step _ t f =>
      congr 1
      apply forced hn d sg (by omega : k<n) (by simpa [endpoint_succ] using ey) t
      simpa using (fun h => f (List.mem_cons_of_mem _ h))

def steps (x y : ZMod n) := (y-x).val

omit [NeZero n] in
private theorem steps_pos (x y : ZMod n) (ne : x≠y) : 0 < steps x y := by
  have h : y-x ≠ 0 := sub_ne_zero.mpr ne.symm
  simpa [steps, Nat.pos_iff_ne_zero] using h

private theorem forward_end (x y : ZMod n) : endpoint x 1 (steps x y) = y := by
  simp [endpoint,steps]

private theorem backward_end (x y : ZMod n) : endpoint x (-1) (steps y x) = y := by
  simp [endpoint,steps]

def forward (x y : ZMod n) : List (Vertex n) := port x :: tailArc x 1 (steps x y)
def backward (x y : ZMod n) : List (Vertex n) := port x :: tailArc x (-1) (steps y x)

omit [NeZero n] in
private theorem leaf_arc (hn : 3 ≤ n) {x y d : ZMod n} (sg : d = 1 ∨ d = -1)
    {k : ℕ} (lt : k < n) (ey : y = endpoint x d k) (ne : x≠y) :
    Route (graph hn) (tip x) (port x :: tailArc x d k) (tip y) := by
  refine .step (show x=x from rfl) (ey ▸ route_arc hn x d sg lt) ?_
  simpa [tip_mem,← ey] using ne

/-- Precisely two possible vertex sequences for every pair of distinct labelled tips. -/
theorem route_iff_two (hn : 3 ≤ n) (x y : ZMod n) (ne : x ≠ y) (l : List (Vertex n)) :
    Route (graph hn) (tip x) l (tip y) ↔ l = forward x y ∨ l = backward x y := by
  constructor
  · intro r
    obtain ⟨m,rfl,rm⟩ := route_tip_start hn r ne
    cases rm with
    | @step _ v _ m e t f =>
      cases v with
      | tip v =>
        obtain rfl := (show x=v from e)
        obtain ⟨_,h,_⟩ := route_tip_start hn t ne
        exact (f (by simp [h])).elim
      | port v =>
        rcases (show v=x+1 ∨ x=v+1 from e) with h|h
        · subst v
          left
          exact congrArg (port x :: ·) (chosen_direction hn x y 1 (.inl rfl)
            (steps_pos x y ne) (ZMod.val_lt _) (forward_end x y).symm (.step e t f))
        · have h' : v=x+(-1) := by linear_combination -h
          subst v
          right
          exact congrArg (port x :: ·) (chosen_direction hn x y (-1) (.inr rfl)
            (steps_pos y x ne.symm) (ZMod.val_lt _) (backward_end x y).symm (.step e t f))
  · rintro (rfl|rfl)
    · exact leaf_arc hn (.inl rfl) (ZMod.val_lt _) (forward_end x y).symm ne
    · exact leaf_arc hn (.inr rfl) (ZMod.val_lt _) (backward_end x y).symm ne

omit [NeZero n] in
private theorem next_ne_prev (hn : 3 ≤ n) (x : ZMod n) : x+1 ≠ x+(-1) := by
  intro e
  have h : (2 : ZMod n) = 0 := by linear_combination e
  exact cast_ne_zero (j := 2) (by decide) (by omega) h

omit [NeZero n] in
theorem forward_ne_backward (hn : 3 ≤ n) (x y : ZMod n) (ne : x ≠ y) :
    forward x y ≠ backward x y := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (steps_pos x y ne))
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (steps_pos y x ne.symm))
  simp [forward,backward,hk,hj,tailArc,next_ne_prev hn x]

/-- The same classification expressed using Mathlib's undirected graph walks and IsPath. -/
theorem simple_walk_supports (hn : 3 ≤ n) (x y : ZMod n) (ne : x ≠ y) (l : List (Vertex n)) :
    (∃ p : (graph hn).Walk (tip x) (tip y), p.IsPath ∧ p.support = tip x :: l) ↔
      l = forward x y ∨ l = backward x y := (route_iff_walk _ _ _ _).symm.trans (route_iff_two _ _ _ ne _)

/-- Number of different simple paths, even when several paths have equal weight. -/
theorem card_simple_paths (hn : 3 ≤ n) (x y : ZMod n) (ne : x ≠ y) :
    Nat.card ((graph hn).Path (tip x) (tip y)) = 2 := by
  classical
  obtain ⟨f,hf,ef⟩ := (simple_walk_supports hn x y ne _).mpr (.inl rfl)
  obtain ⟨b,hb,eb⟩ := (simple_walk_supports hn x y ne _).mpr (.inr rfl)
  let choose : Bool → (graph hn).Path (tip x) (tip y)
    | true => ⟨f,hf⟩
    | false => ⟨b,hb⟩
  have neq : f ≠ b := by
    intro h
    exact forward_ne_backward hn x y ne (List.cons.inj (ef.symm.trans ((congrArg _ h).trans eb))).2
  have bij : Function.Bijective choose := by
    constructor
    · rintro (a|a) (b'|b') e <;> first | rfl | exact (neq (congrArg Subtype.val e)).elim | exact (neq (congrArg Subtype.val e).symm).elim
    · rintro ⟨p,hp⟩
      have e := p.cons_tail_support.symm
      rcases (simple_walk_supports hn x y ne _).mp ⟨p,hp,e⟩ with a|a
      · exact ⟨true,Subtype.ext (SimpleGraph.Walk.support_injective (ef.trans (by simpa [a] using e.symm)))⟩
      · exact ⟨false,Subtype.ext (SimpleGraph.Walk.support_injective (eb.trans (by simpa [a] using e.symm)))⟩
  simpa using (Nat.card_congr (Equiv.ofBijective choose bij)).symm

/-- The unoriented edge weight: w i is the cycle edge i—(i+1), and p i the pendant at i. -/
noncomputable def edgeWeight (w p : ZMod n → ℝ) : Vertex n → Vertex n → ℝ
  | port x, port y => if y=x+1 then w x else if x=y+1 then w y else 0
  | port x, tip y | tip y, port x => if x=y then p x else 0
  | tip _, tip _ => 0

omit [NeZero n] in
theorem edgeWeight_symm (hn : 3 ≤ n) (w p : ZMod n → ℝ) (u v : Vertex n) :
    edgeWeight w p u v = edgeWeight w p v u := by
  cases u with
  | tip x => cases v <;> rfl
  | port x =>
    cases v with
    | tip y => rfl
    | port y =>
      simp only [edgeWeight]
      split_ifs with h g <;> try rfl
      exact ((next_ne_prev hn x) (by linear_combination -h-g)).elim

/-- Sum over actual successive edges of a path, with vertices listed after the start. -/
noncomputable def pathWeight (w p : ZMod n → ℝ) (s : Vertex n) : List (Vertex n) → ℝ
  | [] => 0
  | v :: l => edgeWeight w p s v + pathWeight w p v l

/-- Sum of cycle edges traversed clockwise from x over k steps. -/
noncomputable def clockwiseSum (w : ZMod n → ℝ) (x : ZMod n) : ℕ → ℝ
  | 0 => 0
  | k+1 => w x + clockwiseSum w (x+1) k

/-- The corresponding counterclockwise sum. -/
noncomputable def counterSum (w : ZMod n → ℝ) (x : ZMod n) : ℕ → ℝ
  | 0 => 0
  | k+1 => w (x-1) + counterSum w (x-1) k

omit [NeZero n] in
private theorem forward_weight (w p : ZMod n → ℝ) (x : ZMod n) (k : ℕ) :
    pathWeight w p (port x) (tailArc x 1 k) = clockwiseSum w x k + p (endpoint x 1 k) := by
  induction k generalizing x with
  | zero => simp [pathWeight,edgeWeight,tailArc,endpoint,clockwiseSum]
  | succ k ih => simp [pathWeight,edgeWeight,tailArc,endpoint_succ,clockwiseSum,ih,add_assoc]

omit [NeZero n] in
private theorem backward_weight (hn : 3 ≤ n) (w p : ZMod n → ℝ) (x : ZMod n) (k : ℕ) :
    pathWeight w p (port x) (tailArc x (-1) k) = counterSum w x k + p (endpoint x (-1) k) := by
  induction k generalizing x with
  | zero => simp [pathWeight,edgeWeight,tailArc,endpoint,counterSum]
  | succ k ih =>
    simp [pathWeight,edgeWeight,tailArc,endpoint_succ,counterSum,ih,add_assoc,(next_ne_prev hn x).symm,sub_eq_add_neg]

omit [NeZero n] in
theorem clockwiseSum_add (w : ZMod n → ℝ) (x : ZMod n) (k j : ℕ) :
    clockwiseSum w x (k+j) = clockwiseSum w x k + clockwiseSum w (x+k) j := by
  induction k generalizing x with
  | zero => simp [clockwiseSum]
  | succ k ih =>
    rw [Nat.succ_add,clockwiseSum,ih,clockwiseSum]
    simp only [Nat.cast_add_one]
    rw [show x+1+k=x+(k+1) by ring, add_assoc]

omit [NeZero n] in
private theorem reverse_sum (w : ZMod n → ℝ) (x : ZMod n) (k : ℕ) :
    counterSum w x k = clockwiseSum w (x-k) k := by
  induction k generalizing x with
  | zero => simp [counterSum,clockwiseSum]
  | succ k ih =>
    rw [counterSum, ih, clockwiseSum_add _ _ k 1]
    have e : x-1-k=x-((k+1 : ℕ) : ZMod n) := by push_cast; ring
    have f : x-((k+1 : ℕ) : ZMod n)+k=x-1 := by push_cast; ring
    rw [e,f]
    simp [clockwiseSum,add_comm]

/-- Total weight around the cycle, based at port zero. -/
noncomputable def circumference (w : ZMod n → ℝ) : ℝ := clockwiseSum w 0 n

theorem total_independent (w : ZMod n → ℝ) (x : ZMod n) :
    clockwiseSum w x n = circumference w := by
  have c := clockwiseSum_add w 0 x.val n
  have d := clockwiseSum_add w 0 n x.val
  rw [Nat.add_comm] at c
  simp only [zero_add,ZMod.natCast_zmod_val,ZMod.natCast_self] at c d
  unfold circumference
  linarith

theorem complementary_sums (w : ZMod n → ℝ) (x y : ZMod n) (ne : x ≠ y) :
    clockwiseSum w x (steps x y) + counterSum w x (steps y x) = circumference w := by
  have : NeZero (y-x) := ⟨sub_ne_zero.mpr ne.symm⟩
  have sum : steps x y + steps y x = n := by
    unfold steps
    rw [show x-y = -(y-x) by abel,ZMod.val_neg_of_ne_zero]
    have := ZMod.val_lt (y-x)
    omega
  calc
    _ = clockwiseSum w x (steps x y + steps y x) := by
      rw [clockwiseSum_add,reverse_sum]
      simp [steps]
    _ = circumference w := (congrArg (clockwiseSum w x) sum).trans (total_independent w x)

/-- The two actual signed edge sums on the distinct paths. No positivity is required. -/
theorem two_path_weights (hn : 3 ≤ n) (w p : ZMod n → ℝ) (x y : ZMod n) (ne : x ≠ y) :
    pathWeight w p (tip x) (forward x y) = p x + p y + clockwiseSum w x (steps x y) ∧
    pathWeight w p (tip x) (backward x y) =
      p x + p y + (circumference w - clockwiseSum w x (steps x y)) := by
  have h := complementary_sums w x y ne
  simp only [forward,backward,pathWeight,edgeWeight,ite_true,forward_weight,backward_weight hn,
    forward_end,backward_end]
  constructor <;> linarith

/-- The real coordinate of a port in the cyclic indexing starting at zero. -/
noncomputable def coordinate (w : ZMod n → ℝ) (x : ZMod n) : ℝ := clockwiseSum w 0 x.val

private theorem coordinate_diff (w : ZMod n → ℝ) {x y : ZMod n} (xy : x.val ≤ y.val) :
    coordinate w y - coordinate w x = clockwiseSum w x (steps x y) := by
  have h : y - x = ((y.val - x.val : ℕ) : ZMod n) := by
    rw [Nat.cast_sub xy,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
  have lt : y.val-x.val < n := lt_of_le_of_lt (Nat.sub_le ..) (ZMod.val_lt y)
  have k := clockwiseSum_add w 0 x.val (y.val-x.val)
  simp [Nat.add_sub_of_le xy] at k
  simpa [coordinate,steps,h,ZMod.val_natCast_of_lt lt] using (sub_eq_iff_eq_add.mpr
    (k.trans (add_comm ..)))

omit [NeZero n] in
private theorem clockwiseSum_nonneg (w : ZMod n → ℝ) (nw : ∀ i, 0 ≤ w i) (x : ZMod n) (k : ℕ) :
    0 ≤ clockwiseSum w x k := by
  induction k generalizing x with
  | zero => simp [clockwiseSum]
  | succ k ih => exact add_nonneg (nw _) (ih _)

/-- Min and max of the weights of the two actual paths are the observed low and high
distances at prefix coordinates. Applies also to ties and zero cycle edge weights. -/
theorem path_extrema (hn : 3 ≤ n) (w p : ZMod n → ℝ) (nw : ∀ i, 0 ≤ w i)
    (x y : ZMod n) (ne : x ≠ y) :
    let a := pathWeight w p (tip x) (forward x y)
    let b := pathWeight w p (tip x) (backward x y)
    min a b = WeightedSunlet.low (circumference w) (coordinate w x) (coordinate w y) (p x) (p y) ∧
    max a b = WeightedSunlet.high (circumference w) (coordinate w x) (coordinate w y) (p x) (p y) := by
  dsimp only
  obtain ⟨a,b⟩ := two_path_weights hn w p x y ne
  rw [a,b]
  unfold WeightedSunlet.low WeightedSunlet.high WeightedSunlet.arc
  rw [← add_min,← add_max]
  rcases le_total x.val y.val with h|h
  · have e := coordinate_diff w h
    rw [abs_sub_comm,abs_of_nonneg (e ▸ clockwiseSum_nonneg w nw x (steps x y)),e]
    exact ⟨rfl,rfl⟩
  · have e := coordinate_diff w h
    have rev : counterSum w x (steps y x) = clockwiseSum w y (steps y x) := by
      rw [reverse_sum]; simp [steps]
    have both := complementary_sums w x y ne
    rw [rev] at both
    rw [abs_of_nonneg (e ▸ clockwiseSum_nonneg w nw y (steps y x)),e]
    rw [show circumference w - clockwiseSum w x (steps x y) = clockwiseSum w y (steps y x) by linarith,
      show circumference w - clockwiseSum w y (steps y x) = clockwiseSum w x (steps x y) by linarith,
      min_comm,max_comm]
    exact ⟨rfl,rfl⟩

/-- Weight obtained directly from the literal list of successive vertices of a walk. -/
noncomputable def walkWeight (hn : 3 ≤ n) (w p : ZMod n → ℝ) {s t : Vertex n}
    (P : (graph hn).Walk s t) := pathWeight w p s P.support.tail

/-- The observed support of edge-summed graph paths is exactly the low/high distance pair. -/
theorem walk_weight_iff (hn : 3 ≤ n) (w p : ZMod n → ℝ) (nw : ∀ i, 0 ≤ w i)
    (x y : ZMod n) (ne : x ≠ y) (z : ℝ) :
    (∃ P : (graph hn).Path (tip x) (tip y), walkWeight hn w p P.val = z) ↔
    z = WeightedSunlet.low (circumference w) (coordinate w x) (coordinate w y) (p x) (p y) ∨
    z = WeightedSunlet.high (circumference w) (coordinate w x) (coordinate w y) (p x) (p y) := by
  obtain ⟨lo,hi⟩ := path_extrema hn w p nw x y ne
  rw [← lo,← hi]
  let a := pathWeight w p (tip x) (forward x y)
  let b := pathWeight w p (tip x) (backward x y)
  have order : (z = min a b ∨ z = max a b) ↔ (z = a ∨ z = b) := by
    rcases le_total a b with h|h <;> simp [h,or_comm]
  rw [order]
  constructor
  · rintro ⟨⟨P,hP⟩,rfl⟩
    rcases (simple_walk_supports hn x y ne _).mp ⟨P,hP,P.cons_tail_support.symm⟩ with e|e
    · exact Or.inl (congrArg (pathWeight w p (tip x)) e)
    · exact Or.inr (congrArg (pathWeight w p (tip x)) e)
  · rintro (rfl|rfl)
    · obtain ⟨P,hP,e⟩ := (simple_walk_supports hn x y ne _).mpr (.inl rfl)
      exact ⟨⟨P,hP⟩,by simp [walkWeight,e,a]⟩
    · obtain ⟨P,hP,e⟩ := (simple_walk_supports hn x y ne _).mpr (.inr rfl)
      exact ⟨⟨P,hP⟩,by simp [walkWeight,e,b]⟩


/-- The literal multiset with one weight for each simple path. -/
noncomputable def observed (hn : 3 ≤ n) (w p : ZMod n → ℝ) (x y : ZMod n) : Multiset ℝ := by
  classical
  exact (Finset.univ : Finset ((graph hn).Path (tip x) (tip y))).val.map (fun P => walkWeight hn w p P.val)

theorem observed_eq (hn : 3 ≤ n) (w p : ZMod n → ℝ) (nw : ∀ i, 0 ≤ w i)
    (x y : ZMod n) (ne : x ≠ y) :
    observed hn w p x y =
    {WeightedSunlet.low (circumference w) (coordinate w x) (coordinate w y) (p x) (p y),
     WeightedSunlet.high (circumference w) (coordinate w x) (coordinate w y) (p x) (p y)} := by
  classical
  obtain ⟨f,hf,ef⟩ := (simple_walk_supports hn x y ne _).mpr (.inl rfl)
  obtain ⟨b,hb,eb⟩ := (simple_walk_supports hn x y ne _).mpr (.inr rfl)
  let F : (graph hn).Path (tip x) (tip y) := ⟨f,hf⟩
  let B : (graph hn).Path (tip x) (tip y) := ⟨b,hb⟩
  have sep : F ≠ B := by
    intro e
    have eq := congrArg (fun P : (graph hn).Path (tip x) (tip y) => P.val.support) e
    exact forward_ne_backward hn x y ne (List.cons.inj (ef.symm.trans (eq.trans eb))).2
  have allPaths : (Finset.univ : Finset ((graph hn).Path (tip x) (tip y))) = {F,B} := by
    ext P
    simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_iff]
    rcases (simple_walk_supports hn x y ne _).mp ⟨P.val,P.prop,P.val.cons_tail_support.symm⟩ with e|e
    · left;exact Subtype.ext (SimpleGraph.Walk.support_injective (P.val.cons_tail_support.symm.trans (by simpa [e] using ef.symm)))
    · right;exact Subtype.ext (SimpleGraph.Walk.support_injective (P.val.cons_tail_support.symm.trans (by simpa [e] using eb.symm)))
  obtain ⟨lo,hi⟩ := path_extrema hn w p nw x y ne
  rw [observed,allPaths,Finset.insert_val_of_notMem (by simpa using sep),←lo,←hi]
  simp only [Multiset.map_cons, Finset.singleton_val, Multiset.map_singleton, walkWeight, F, B,
    ef,eb,List.tail_cons]
  rcases le_total (pathWeight w p (tip x) (forward x y)) (pathWeight w p (tip x) (backward x y)) with h|h
  · simp [h]
  · simp only [min_eq_right h,max_eq_left h]
    exact Multiset.pair_comm ..

end WeightedSunlet.CycleRoutes
