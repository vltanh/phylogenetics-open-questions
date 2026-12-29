module
public import DecoderFibres

@[expose] public section
namespace DecoderFibres.NJ

abbrev Table (V : Type*) := ℕ → ℕ → V
abbrev Pair := ℕ × ℕ
abbrev Guard (V : Type*) := Bool × V

def pairs (live : List ℕ) : List Pair :=
  live.flatMap fun a => (live.filter (a < ·)).map (fun b => (a,b))

def next (live : List ℕ) (p : Pair) (u : ℕ) : List ℕ :=
  u :: live.filter fun a => a != p.1 && a != p.2

def Legal : List Pair → List ℕ → ℕ → Prop
  | [],live,_ => live.length = 3
  | p::ps,live,u => 4 ≤ live.length ∧ p ∈ pairs live ∧ u ∉ live ∧ Legal ps (next live p u) (u+1)

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

def total (live : List ℕ) (d : Table V) (i : ℕ) : V := (live.map (d i)).sum

def score (live : List ℕ) (d : Table V) (p : Pair) : V :=
  ((live.length : ℚ)-2) • d p.1 p.2 - total live d p.1 - total live d p.2

def reduce (d : Table V) (p : Pair) (u : ℕ) : Table V := fun i j =>
  let row k := (1/2 : ℚ) • (d p.1 k + d p.2 k - d p.1 p.2)
  if i=j then 0 else if i=u then row j else if j=u then row i else d i j

def limb (live : List ℕ) (d : Table V) (a b : ℕ) : V :=
  (1/2 : ℚ) • (d a b + ((live.length : ℚ)-2)⁻¹ • (total live d a - total live d b))

def lastLimb (d : Table V) (a b c : ℕ) : V := (1/2 : ℚ) • (d a b + d a c - d b c)

def strictGuard (lex : Bool) (a p : Pair) : Bool :=
  lex && decide (a.1 < p.1 ∨ (a.1 = p.1 ∧ a.2 < p.2))

def guards (lex : Bool) (live : List ℕ) (d : Table V) (p : Pair) : List (Guard V) :=
  (pairs live).map fun a => (strictGuard lex a p, score live d a - score live d p)

def constraints (lex : Bool) : List Pair → List ℕ → ℕ → Table V → List (Guard V)
  | [],_,_,_ => []
  | p::ps,live,u,d => guards lex live d p ++
      constraints lex ps (next live p u) (u+1) (reduce d p u)

def lengths : List Pair → List ℕ → ℕ → Table V → List V
  | [],[a,b,c],_,d => [lastLimb d a b c,lastLimb d b a c,lastLimb d c a b]
  | [],_,_,_ => []
  | p::ps,live,u,d => limb live d p.1 p.2 :: limb live d p.2 p.1 ::
      lengths ps (next live p u) (u+1) (reduce d p u)

def evaluate (f : V →ₗ[ℚ] W) (d : Table V) : Table W := fun i j => f (d i j)

theorem total_map (f : V →ₗ[ℚ] W) (live : List ℕ) (d : Table V) (i) :
    f (total live d i) = total live (evaluate f d) i := by
  induction live with
  | nil => simp [total]
  | cons a l ih => simpa [total,evaluate] using congrArg (f (d i a) + ·) ih

theorem score_map (f : V →ₗ[ℚ] W) (live : List ℕ) (d : Table V) (p) :
    f (score live d p) = score live (evaluate f d) p := by simp [score,evaluate,total_map]

theorem reduce_map (f : V →ₗ[ℚ] W) (p u) (d : Table V) :
    evaluate f (reduce d p u) = reduce (evaluate f d) p u := by
  funext i j
  simp only [reduce, evaluate, apply_ite f, map_zero, map_smul, map_add, map_sub]


/-- All rational score inequalities commute with evaluation at the original
dissimilarities. Lexicographic strict inequalities preserve tie decisions. -/
theorem constraints_map (f : V →ₗ[ℚ] W) (lex : Bool) (tr live u) (d : Table V) :
    (constraints lex tr live u d).map (fun g => (g.1, f g.2)) =
      constraints lex tr live u (evaluate f d) := by
  induction tr generalizing live u d with
  | nil => rfl
  | cons p tr ih => simp [constraints,guards,List.map_map,Function.comp_def,score_map,ih,reduce_map]

theorem lengths_map (f : V →ₗ[ℚ] W) (tr live u) (d : Table V) :
    (lengths tr live u d).map f = lengths tr live u (evaluate f d) := by
  induction tr generalizing live u d with
  | nil =>
    match live with
    | [a,b,c] => simp [lengths,lastLimb,evaluate]
    | [] | [_] | [_,_] | _::_::_::_::_ => rfl
  | cons p tr ih => simp [lengths,limb,total_map,ih,reduce_map,evaluate]

def pass (g : Guard ℝ) := if g.1 then 0 < g.2 else 0 ≤ g.2

/-- Direct real-arithmetic NJ choices along a given agglomeration sequence. -/
def follows (lex : Bool) : List Pair → List ℕ → ℕ → Table ℝ → Prop
  | [],_,_,_ => True
  | p::ps,live,u,d =>
    (∀ a ∈ pairs live, if strictGuard lex a p then score live d p < score live d a
      else score live d p ≤ score live d a) ∧ follows lex ps (next live p u) (u+1) (reduce d p u)

theorem satisfies_iff (lex : Bool) (tr live u) (d : Table ℝ) :
    (∀ g ∈ constraints lex tr live u d, pass g) ↔ follows lex tr live u d := by
  induction tr generalizing live u d with
  | nil => simp [constraints,follows]
  | cons p tr ih =>
    simp only [constraints,List.forall_mem_append,ih,follows]
    apply and_congr_left'
    simp only [guards,List.forall_mem_map,pass]
    apply forall_congr' (fun a => forall_congr' (fun _ => ?_))
    cases strictGuard lex a p <;> simp

/-- Combined fibre test for either NJ tie convention, including weighted output. -/
theorem weighted_fibre_iff (f : V →ₗ[ℚ] ℝ) (lex : Bool) (tr live u) (d : Table V) (wanted : List ℝ) :
    (Legal tr live u ∧ follows lex tr live u (evaluate f d) ∧ lengths tr live u (evaluate f d) = wanted) ↔
    (Legal tr live u ∧ (∀ g ∈ constraints lex tr live u d, pass (g.1, f g.2)) ∧
      (lengths tr live u d).map f = wanted) := by
  rw [lengths_map,← satisfies_iff,← constraints_map]
  simp

end DecoderFibres.NJ
