import Fitch

/-! Equality to a second formulation that explicitly merges labeled bit masks.
The proof lifts finite one-step identities to arbitrary real-parameter trees. -/
namespace Fitch.Literal

abbrev Mask (r : ℕ) := Fin (2^r)
def masks (r : ℕ) := List.finRange (2^r)

def card (x : Mask r) :=
  ((List.range r).filter fun i => x.val.testBit i).length

def probAt (a : Atom r) (x : Mask r) : ℚ :=
  if card x = size a ∧ (a.2 = false ∨ x.val.testBit 0) then
    1 / (if a.2 then (r-1).choose (size a-1) else r.choose (size a) : ℕ)
  else 0

def total [Zero R] [Add R] (l : List α) (f : α → R) : R :=
  match l with
  | [] => 0
  | a::b => f a + total b f

theorem total_affine (l : List α) (s t : ℝ) (f g : α → ℝ) :
    total l (fun a => s*f a + t*g a) = s*total l f + t*total l g := by
  induction l with
  | nil => simp [total]
  | cons a b ih => simp only [total, ih]; ring

theorem total_mean (l : List α) (m : Mix β) (f : α → β → ℝ) :
    total l (fun a => m.mean (f a)) = m.mean (fun b => total l (fun a => f a b)) := by
  induction m with
  | pure b => rfl
  | blend p m n hm hn => simp only [Mix.mean, total_affine, hm, hn]

theorem cast_total (l : List α) (f : α → ℚ) :
    ((total l f : ℚ) : ℝ) = total l (fun a => (f a : ℝ)) := by
  induction l with
  | nil => simp [total]
  | cons a b ih => simp [total,ih]

/-- Actual Fitch operation, using state zero as the reference state. -/
def combine (a b : Mask r) : ℕ :=
  let inter := a.val &&& b.val
  if inter = 0 then a.val ||| b.val else inter

def pairs (r : ℕ) (z : Mask r) :=
  ((masks r).flatMap fun a => (masks r).map fun b => (a,b)).filter
    (fun p => combine p.1 p.2 == z.val)

def sameSize (z : Mask r) := (masks r).filter (fun a => card a == card z)

def payoff (a : Mask r) : ℚ := if a.val.testBit 0 then 1 / (card a : ℚ) else 0

def literalIdentities (r : ℕ) : Prop :=
  (∀ a : Atom r, total (masks r) (fun z => probAt a z * payoff z) = score r a) ∧
  (∀ (a : Atom r) (z : Mask r),
    total (sameSize z) (probAt a) / (r.choose (card z) : ℚ) = probAt (redraw a) z) ∧
  (∀ (a b : Atom r) (z : Mask r), weighted (entries r a b) (fun c => probAt c z) =
    total (pairs r z) (fun p => probAt a p.1 * probAt b p.2))

instance (r : ℕ) : Decidable (literalIdentities r) := by
  unfold literalIdentities; infer_instance

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem literal_tables (r : ℕ) (lo : 2 ≤ r) (hi : r ≤ 5) : literalIdentities r := by
  interval_cases r <;> native_decide

noncomputable def mass (m : Mix (Atom r)) (z : Mask r) :=
  m.mean (fun a => (probAt a z : ℝ))

noncomputable def resetAt (d : Mask r → ℝ) (z : Mask r) :=
  total (sameSize z) d / (r.choose (card z) : ℝ)

noncomputable def edge (p : Prob) (d : Mask r → ℝ) (z : Mask r) :=
  p.val*d z + (1-p.val)*resetAt d z

noncomputable def join (l m : Mask r → ℝ) (z : Mask r) :=
  total (pairs r z) (fun p => l p.1 * m p.2)

noncomputable def direct (r : ℕ) : Tree → Mask r → ℝ
  | .leaf => fun z => if z.val = 1 then 1 else 0
  | .fork p q a b => join (edge p (direct r a)) (edge q (direct r b))

noncomputable def fitchAccuracy (r : ℕ) (tree : Tree) : ℝ :=
  total (masks r) (fun a => direct r tree a * payoff a)

theorem mean_mul (m : Mix α) (s : ℝ) (f : α → ℝ) :
    m.mean (fun a => s*f a) = s*m.mean f := by simpa using m.affine s 0 f

theorem mass_stem (h : literalIdentities r) (p : Prob) (m : Mix (Atom r)) (z : Mask r) :
    mass (stem p m) z = edge p (mass m) z := by
  have heq (a : Atom r) : (probAt (redraw a) z : ℝ) =
      total (sameSize z) (fun v => (probAt a v : ℝ)) / (r.choose (card z) : ℝ) := by
    rw [← cast_total]; exact_mod_cast (h.2.1 a z).symm
  simp only [mass, stem, Mix.mean, Mix.mean_bind, edge, resetAt]
  congr 1
  unfold mass
  rw [total_mean]
  simp_rw [heq, div_eq_inv_mul, mean_mul]

theorem mass_join (h : literalIdentities r) (g : GoodTable r)
    (m n : Mix (Atom r)) (z : Mask r) :
    mass (merge m n) z = join (mass m) (mass n) z := by
  have hsingle (a b : Atom r) : mass (mergeAtom r a b) z =
      total (pairs r z) (fun p => (probAt a p.1 : ℝ) * (probAt b p.2 : ℝ)) := by
    obtain ⟨hp,hw,_⟩ := g a b
    have v := fromEntries_correct a (fun c => probAt c z) (entries r a b) hp
    rw [hw] at v
    simp only [Rat.cast_one,one_mul] at v
    rw [h.2.2 a b z,cast_total] at v
    simpa only [mass,mergeAtom,Rat.cast_mul] using v
  change (merge m n).mean _ = _
  simp only [merge,Mix.mean_bind]
  change m.mean (fun a => n.mean (fun b => mass (mergeAtom r a b) z)) = _
  simp_rw [hsingle]
  unfold join mass
  simp_rw [← total_mean]
  congr 1
  funext w
  simp_rw [mean_mul]
  simp_rw [mul_comm ((probAt _ w.1 : ℚ) : ℝ) _, mean_mul]
  ring

/-- Pointwise propagation of the actual labeled-set law across an arbitrary tree. -/
theorem mass_direct (r : ℕ) (lo : 2 ≤ r) (hi : r ≤ 5) (tree : Tree) :
    mass (law r (by omega) tree) = direct r tree := by
  induction tree with
  | leaf =>
    funext z
    change (probAt ((⟨0,by omega⟩ : Fin r),true) z : ℝ) = (if z.val = 1 then 1 else 0)
    have hx : ∀ z : Mask r, probAt ((⟨0,by omega⟩ : Fin r),true) z =
        (if z.val = 1 then 1 else 0 : ℚ) := by
      interval_cases r <;> decide +kernel +revert
    rw [hx]; split <;> norm_num
  | fork p q a b ha hb =>
    funext z
    change mass (merge _ _) z = _
    rw [mass_join (literal_tables r lo hi) (small_tables r lo hi)]
    have hs (p : Prob) (m : Mix (Atom r)) :
        mass (stem p m) = edge p (mass m) := funext (mass_stem (literal_tables r lo hi) p m)
    simp only [hs,ha,hb,direct]

theorem literal_all_trees (r : ℕ) (lo : 2 ≤ r) (hi : r ≤ 5) (tree : Tree) :
    coin r tree ≤ fitchAccuracy r tree := by
  apply (all_trees r lo hi tree).trans
  apply le_of_eq
  unfold fitchAccuracy
  rw [← mass_direct r lo hi tree]
  unfold mass accuracy
  simp_rw [mul_comm _ ((payoff _ : ℚ) : ℝ), ← mean_mul]
  rw [total_mean]
  apply Mix.congr_mean
  intro a
  rw [← (literal_tables r lo hi).1 a, cast_total]
  simp only [Rat.cast_mul]
  congr 1; funext z; ring


/-- Materialized arrays prevent recomputation of descendant laws during exact replay. -/
def atMask (a : Array ℚ) (z : Mask r) := a.getD z.val 0

@[simp] theorem atMask_ofFn (f : Mask r → ℚ) (z : Mask r) : atMask (Array.ofFn f) z = f z := by
  simp [atMask,Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem (by simp : z.val < (Array.ofFn f).size)]

abbrev QProb := {p : ℚ // 0 ≤ p ∧ p ≤ 1}
def asProb (p : QProb) : Prob := ⟨(p.val : ℝ), by exact_mod_cast p.property⟩

inductive QTree
  | leaf
  | fork (p q : QProb) (a b : QTree)

def QTree.real : QTree → Tree
  | .leaf => .leaf
  | .fork p q a b => .fork (asProb p) (asProb q) a.real b.real

def qedge (r : ℕ) (p : QProb) (d : Array ℚ) : Array ℚ :=
  Array.ofFn fun z : Mask r => p.val*atMask d z + (1-p.val) *
    (total (sameSize z) (atMask d) / (r.choose (card z) : ℚ))

def qdirect (r : ℕ) : QTree → Array ℚ
  | .leaf => Array.ofFn fun z : Mask r => if z.val = 1 then 1 else 0
  | .fork p q a b =>
    let l := qedge r p (qdirect r a)
    let m := qedge r q (qdirect r b)
    Array.ofFn fun z : Mask r => total (pairs r z) (fun w => atMask l w.1 * atMask m w.2)

theorem cast_edge (p : QProb) (d : Array ℚ) (z : Mask r) :
    ((atMask (qedge r p d) z : ℚ) : ℝ) = edge (asProb p) (fun w => (atMask d w : ℝ)) z := by
  simp only [qedge, atMask_ofFn, edge, asProb, resetAt, Rat.cast_add,
    Rat.cast_mul, Rat.cast_sub, Rat.cast_one, Rat.cast_div, Rat.cast_natCast, cast_total]

theorem cast_direct (r : ℕ) (tree : QTree) (z : Mask r) :
    ((atMask (qdirect r tree) z : ℚ) : ℝ) = direct r tree.real z := by
  induction tree generalizing z with
  | leaf => simp only [qdirect, atMask_ofFn, QTree.real, direct]; split <;> norm_num
  | fork p q a b ha hb =>
    simp only [qdirect, atMask_ofFn, QTree.real, direct, join, cast_total,
      Rat.cast_mul, cast_edge, ha, hb]

def qaccuracy (r : ℕ) (t : QTree) : ℚ :=
  total (masks r) (fun z => atMask (qdirect r t) z * payoff z)

theorem cast_accuracy (r : ℕ) (t : QTree) :
    ((qaccuracy r t : ℚ) : ℝ) = fitchAccuracy r t.real := by
  simp only [qaccuracy, fitchAccuracy, cast_total, Rat.cast_mul, cast_direct]

def sixTree : QTree :=
  .fork ⟨3/4,by norm_num⟩ ⟨1/4,by norm_num⟩ .leaf
    (.fork ⟨1/5,by norm_num⟩ ⟨1/5,by norm_num⟩ .leaf .leaf)

theorem six_state_direct :
    fitchAccuracy 6 sixTree.real = 269/540 ∧ coin 6 sixTree.real = 1/2 := by
  constructor
  · rw [← cast_accuracy]
    have h : qaccuracy 6 sixTree = 269/540 := by native_decide
    rw [h]; norm_num
  · norm_num [sixTree,QTree.real,coin,transfer,asProb]

end Fitch.Literal
