import QuartetDesign

set_option autoImplicit false

namespace QuartetDesignChallenge

abbrev Params := Fin 5 → ℝ
abbrev Outcome := Fin 4

def Valid (p : Params) : Prop := ∀ i, 0 ≤ p i ∧ p i ≤ 1 / 2

def mix (t x y : ℝ) : ℝ := (1 - t) * x + t * y

def interp1 (a : ℝ) (f : Bool → ℝ) : ℝ := mix a (f false) (f true)
def interp2 (a b : ℝ) (f : Bool → Bool → ℝ) : ℝ :=
  mix a (interp1 b (f false)) (interp1 b (f true))
def interp3 (a b c : ℝ) (f : Bool → Bool → Bool → ℝ) : ℝ :=
  mix a (interp2 b c (f false)) (interp2 b c (f true))
def interp4 (a b c d : ℝ) (f : Bool → Bool → Bool → Bool → ℝ) : ℝ :=
  mix a (interp3 b c d (f false)) (interp3 b c d (f true))
def interp5 (a b c d e : ℝ) (f : Bool → Bool → Bool → Bool → Bool → ℝ) : ℝ :=
  mix a (interp4 b c d e (f false)) (interp4 b c d e (f true))

/-- Complement-invariant parsimony observation on topology 12|34.
    The first four bits are pendant flips and the fifth is the internal flip. -/
def observe (a b c d e : Bool) : Outcome :=
  let u := Bool.xor c e
  let v := Bool.xor d e
  if a = b ∧ u = v ∧ a ≠ u then 1
  else if a = u ∧ b = v ∧ a ≠ b then 2
  else if a = v ∧ b = u ∧ a ≠ b then 3
  else 0

def raw (p : Params) (f : Outcome → ℝ) : ℝ :=
  interp5 (p 0) (p 1) (p 2) (p 3) (p 4)
    (fun a b c d e => f (observe a b c d e))

def fidelity (p : Params) (i : Fin 5) : ℝ := 1 - 2 * p i

noncomputable def prob1 (p : Params) : ℝ :=
  let a := fidelity p 0; let b := fidelity p 1
  let c := fidelity p 2; let d := fidelity p 3; let e := fidelity p 4
  (1 + a*b + c*d - e*(a*c+a*d+b*c+b*d) + a*b*c*d) / 8

noncomputable def prob2 (p : Params) : ℝ :=
  let a := fidelity p 0; let b := fidelity p 1
  let c := fidelity p 2; let d := fidelity p 3; let e := fidelity p 4
  (1 - a*b - c*d + e*(a*c-a*d-b*c+b*d) + a*b*c*d) / 8

noncomputable def prob3 (p : Params) : ℝ :=
  let a := fidelity p 0; let b := fidelity p 1
  let c := fidelity p 2; let d := fidelity p 3; let e := fidelity p 4
  (1 - a*b - c*d + e*(-a*c+a*d+b*c-b*d) + a*b*c*d) / 8

noncomputable def prob0 (p : Params) : ℝ := 1 - prob1 p - prob2 p - prob3 p

noncomputable def expected (p : Params) (f : Outcome → ℝ) : ℝ :=
  prob0 p * f 0 + prob1 p * f 1 + prob2 p * f 2 + prob3 p * f 3

noncomputable def corner (a b c d e : Bool) : Params :=
  ![if a then 1/2 else 0, if b then 1/2 else 0,
    if c then 1/2 else 0, if d then 1/2 else 0, if e then 1/2 else 0]

noncomputable def cornerValue (f : Outcome → ℝ) (a b c d e : Bool) : ℝ :=
  expected (corner a b c d e) f

noncomputable def weightedDistance (p q : Params) : ℝ :=
  (|p 0-q 0| + |p 1-q 1| + |p 2-q 2| + |p 3-q 3|)/2 + |p 4-q 4|

def Close (p q : Params) (h : ℝ) : Prop := ∀ i, |p i-q i| ≤ h

/-- Expectation of a terminal payoff for N independent columns. -/
noncomputable def sample : ℕ → Params → (List Outcome → ℝ) → ℝ
  | 0, _, f => f []
  | n+1, p, f => expected p (fun a => sample n p (fun xs => f (a::xs)))

def twoSiteEvent (xs : List Outcome) : ℝ :=
  match xs with
  | [a,b] => if a ≠ 0 ∧ b ≠ 0 ∧ (a = 2 ∨ b = 2) then 1 else 0
  | _ => 0

noncomputable def eventRisk (p : Params) : ℝ :=
  prob2 p ^ 2 + 2 * prob2 p * (prob1 p + prob3 p)

noncomputable def witness : Params := ![0, 1/2, 0, 1/2, 1/3]
noncomputable def nearCorner (h : ℝ) : Params := ![h,h,h,h,1/2-h]
noncomputable def sharpCorner : Params := ![0,0,0,0,1/2]

def Grid (m : ℕ) (p : Params) : Prop :=
  ∀ i, ∃ k : ℤ, 0 ≤ k ∧ k ≤ (m : ℤ) ∧ p i = (k : ℝ)/(2*(m : ℝ))

noncomputable def rounded (m : ℕ) (p : Params) : Params :=
  fun i => (round (2*(m : ℝ)*p i) : ℝ)/(2*(m : ℝ))

noncomputable def delta (n m : ℕ) : ℝ := 3*(n : ℝ)/(4*(m : ℝ))

def decisionMass (q : Fin 3 → ℝ) : ℝ := q 0 + q 1 + q 2
def wrong (q : Fin 3 → ℝ) (i : Fin 3) : ℝ := decisionMass q - q i

def RuleValid {S : Type} (q : S → Fin 3 → ℝ) : Prop :=
  ∀ s, (∀ i, 0 ≤ q s i) ∧ decisionMass (q s) ≤ 1

def scaled {S : Type} (t : ℝ) (q : S → Fin 3 → ℝ) : S → Fin 3 → ℝ :=
  fun s i => t * q s i

def abstention {S : Type} [Fintype S] (w : S → ℝ) (q : S → Fin 3 → ℝ) : ℝ :=
  ∑ s, w s * (1 - decisionMass (q s))

noncomputable def risk {S : Type} (n : ℕ) (encode : List Outcome → S)
    (q : S → Fin 3 → ℝ) (i : Fin 3) (p : Params) : ℝ :=
  sample n p (fun xs => wrong (q (encode xs)) i)

/-- Move the base informative outcome 1 to the true topology's label i+1. -/
def relabel (i : Fin 3) (a : Outcome) : Outcome :=
  if i = 0 then a
  else if i = 1 then (if a = 1 then 2 else if a = 2 then 1 else a)
  else (if a = 1 then 3 else if a = 3 then 1 else a)

noncomputable def topologyRisk {S : Type} (n : ℕ) (encode : List Outcome → S)
    (q : S → Fin 3 → ℝ) (i : Fin 3) (p : Params) : ℝ :=
  risk n (fun xs => encode (xs.map (relabel i))) q i p

noncomputable def constantRule {S : Type} (a : ℝ) : S → Fin 3 → ℝ := fun _ _ => a/2


theorem raw_formula (p : Params) (f : Outcome → ℝ) : raw p f = expected p f := by
  exact QuartetDesign.raw_formula (p := p) (f := f)

theorem corner_interpolation (p : Params) (f : Outcome → ℝ) :
    expected p f = interp5 (2*p 0) (2*p 1) (2*p 2) (2*p 3) (2*p 4)
      (cornerValue f) := by
  exact QuartetDesign.corner_interpolation (p := p) (f := f)

theorem one_site_corner_certificate (p : Params) (hp : Valid p)
    (f : Outcome → ℝ) (L : ℝ)
    (hc : ∀ a b c d e, expected (corner a b c d e) f ≤ L) :
    expected p f ≤ L := by
  exact QuartetDesign.one_site_corner_certificate (p := p) (hp := hp) (f := f) (L := L) (hc := hc)

theorem quartet_facet (p : Params) (hp : Valid p) :
    prob1 p + 2*prob2 p + prob3 p ≤ 1/2 := by
  exact QuartetDesign.quartet_facet (p := p) (hp := hp)

theorem two_site_formula (p : Params) : sample 2 p twoSiteEvent = eventRisk p := by
  exact QuartetDesign.two_site_formula (p := p)

theorem two_site_other_wrong_topology (p : Params) :
    sample 2 p (fun xs => twoSiteEvent (xs.map (relabel 2))) = eventRisk p := by
  exact QuartetDesign.two_site_other_wrong_topology (p := p)

theorem two_site_global_bound (p : Params) (hp : Valid p) : eventRisk p ≤ 1/12 := by
  exact QuartetDesign.two_site_global_bound (p := p) (hp := hp)

theorem two_site_corner_bound (a b c d e : Bool) :
    eventRisk (corner a b c d e) ≤ 5/64 := by
  exact QuartetDesign.two_site_corner_bound (a := a) (b := b) (c := c) (d := d) (e := e)

theorem two_site_corner_attainment : eventRisk (corner false true false true true) = 5/64 := by
  exact QuartetDesign.two_site_corner_attainment

theorem two_site_attainment :
    Valid witness ∧ prob0 witness = 2/3 ∧ prob1 witness = 1/12 ∧
      prob2 witness = 1/6 ∧ prob3 witness = 1/12 ∧ eventRisk witness = 1/12 := by
  exact QuartetDesign.two_site_attainment

theorem two_site_corner_failure :
    eventRisk witness > 5/64 ∧ eventRisk witness / (5/64) = 16/15 := by
  exact QuartetDesign.two_site_corner_failure

theorem expected_lipschitz (p q : Params) (hp : Valid p) (hq : Valid q)
    (f : Outcome → ℝ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
    |expected p f-expected q f| ≤ weightedDistance p q := by
  exact QuartetDesign.expected_lipschitz (p := p) (q := q) (hp := hp) (hq := hq) (f := f) (hf := hf)

theorem sharp_lipschitz_witness (c : ℝ) (hc : c < 3) :
    ∃ h : ℝ, 0 < h ∧ Valid (nearCorner h) ∧ Valid sharpCorner ∧
      Close (nearCorner h) sharpCorner h ∧
      c*h < prob1 sharpCorner-prob1 (nearCorner h) := by
  exact QuartetDesign.sharp_lipschitz_witness (c := c) (hc := hc)

private theorem sample_eq (n : ℕ) (p : Params) (f : List Outcome → ℝ) :
    sample n p f = QuartetDesign.sample n p f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [sample, QuartetDesign.sample]
    simp only [ih]
    rfl

theorem sample_lipschitz (n : ℕ) (p q : Params) (hp : Valid p) (hq : Valid q)
    (f : List Outcome → ℝ) (hf : ∀ xs, 0 ≤ f xs ∧ f xs ≤ 1) :
    |sample n p f-sample n q f| ≤ (n : ℝ)*weightedDistance p q := by
  simp only [topologyRisk, risk, sample_eq] at ⊢
  exact QuartetDesign.sample_lipschitz (n := n) (p := p) (q := q) (hp := hp) (hq := hq) (f := f) (hf := hf)

theorem sample_supnorm (n : ℕ) (p q : Params) (hp : Valid p) (hq : Valid q)
    (h : ℝ) (hc : Close p q h) (f : List Outcome → ℝ)
    (hf : ∀ xs, 0 ≤ f xs ∧ f xs ≤ 1) :
    |sample n p f-sample n q f| ≤ 3*(n : ℝ)*h := by
  simp only [topologyRisk, risk, sample_eq] at ⊢
  exact QuartetDesign.sample_supnorm (n := n) (p := p) (q := q) (hp := hp) (hq := hq) (h := h) (hc := hc) (f := f) (hf := hf)

theorem rounded_grid (m : ℕ) (hm : 0 < m) (p : Params) (hp : Valid p) :
    Grid m (rounded m p) ∧ Valid (rounded m p) ∧
      Close p (rounded m p) (1/(4*(m : ℝ))) := by
  exact QuartetDesign.rounded_grid (m := m) (hm := hm) (p := p) (hp := hp)

theorem grid_risk_extension (n m : ℕ) (hm : 0 < m)
    (f : List Outcome → ℝ) (hf : ∀ xs, 0 ≤ f xs ∧ f xs ≤ 1)
    (a : ℝ) (hg : ∀ q, Grid m q → Valid q → sample n q f ≤ a)
    (p : Params) (hp : Valid p) : sample n p f ≤ a + delta n m := by
  simp only [topologyRisk, risk, sample_eq] at hg ⊢
  exact QuartetDesign.grid_risk_extension (n := n) (m := m) (hm := hm) (f := f) (hf := hf) (a := a) (hg := hg) (p := p) (hp := hp)

theorem abstention_scaled {S : Type} [Fintype S] (w : S → ℝ)
    (hsum : ∑ s, w s = 1) (q : S → Fin 3 → ℝ) (t : ℝ) :
    abstention w (scaled t q) = 1-t+t*abstention w q := by
  exact QuartetDesign.abstention_scaled (S := S) (w := w) (hsum := hsum) (q := q) (t := t)

theorem repaired_coverage {S : Type} (n m : ℕ) (hm : 0 < m)
    (encode : List Outcome → S) (q : S → Fin 3 → ℝ) (hq : RuleValid q)
    (a : ℝ) (ha : 0 < a)
    (hg : ∀ i p, Grid m p → Valid p → topologyRisk n encode q i p ≤ a) :
    RuleValid (scaled (a/(a+delta n m)) q) ∧
      ∀ i p, Valid p → topologyRisk n encode (scaled (a/(a+delta n m)) q) i p ≤ a := by
  simp only [topologyRisk, risk, sample_eq] at hg ⊢
  exact QuartetDesign.repaired_coverage (S := S) (n := n) (m := m) (hm := hm) (encode := encode) (q := q) (hq := hq) (a := a) (ha := ha) (hg := hg)

theorem grid_design_sandwich {S : Type} [Fintype S]
    (n m : ℕ) (hm : 0 < m) (encode : List Outcome → S)
    (w : S → ℝ) (hw : ∀ s, 0 ≤ w s) (hsum : ∑ s, w s = 1)
    (a : ℝ) (ha : 0 < a) (q : S → Fin 3 → ℝ) (hq : RuleValid q)
    (hg : ∀ i p, Grid m p → Valid p → topologyRisk n encode q i p ≤ a)
    (hopt : ∀ r, RuleValid r →
      (∀ i p, Grid m p → Valid p → topologyRisk n encode r i p ≤ a) →
      abstention w q ≤ abstention w r) :
    RuleValid (scaled (a/(a+delta n m)) q) ∧
    (∀ i p, Valid p → topologyRisk n encode (scaled (a/(a+delta n m)) q) i p ≤ a) ∧
    abstention w (scaled (a/(a+delta n m)) q) =
      (delta n m+a*abstention w q)/(a+delta n m) ∧
    (∀ r, RuleValid r → (∀ i p, Valid p → topologyRisk n encode r i p ≤ a) →
      abstention w q ≤ abstention w r ∧
      abstention w (scaled (a/(a+delta n m)) q) ≤
        abstention w r+delta n m/(a+delta n m)) := by
  simp only [topologyRisk, risk, sample_eq] at hg hopt ⊢
  exact QuartetDesign.grid_design_sandwich (S := S) (n := n) (m := m) (hm := hm) (encode := encode) (w := w) (hw := hw) (hsum := hsum) (a := a) (ha := ha) (q := q) (hq := hq) (hg := hg) (hopt := hopt)

theorem grid_error_le_epsilon (n m : ℕ) (a eps : ℝ)
    (ha : 0 < a) (heps : 0 < eps) (hm : 0 < m)
    (hmesh : 3*(n : ℝ) ≤ 4*(m : ℝ)*a*eps) :
    delta n m/(a+delta n m) ≤ eps := by
  exact QuartetDesign.grid_error_le_epsilon (n := n) (m := m) (a := a) (eps := eps) (ha := ha) (heps := heps) (hm := hm) (hmesh := hmesh)

theorem common_law_lower_bound (q : Fin 3 → ℝ) (a : ℝ)
    (h : ∀ i, wrong q i ≤ a) : 1-3*a/2 ≤ 1-decisionMass q := by
  exact QuartetDesign.common_law_lower_bound (q := q) (a := a) (h := h)

theorem minimax_lower_bound {S : Type} (n : ℕ) (encode : List Outcome → S)
    (q : S → Fin 3 → ℝ) (a : ℝ)
    (h : ∀ i p, Valid p → topologyRisk n encode q i p ≤ a) :
    1-3*a/2 ≤ 1-decisionMass (q (encode (List.replicate n (0 : Outcome)))) := by
  simp only [topologyRisk, risk, sample_eq] at h
  exact QuartetDesign.minimax_lower_bound (S := S) (n := n) (encode := encode) (q := q) (a := a) (h := h)

theorem minimax_attainment {S : Type} (n : ℕ) (encode : List Outcome → S)
    (a : ℝ) (ha : 0 ≤ a ∧ a ≤ 2/3) :
    RuleValid (constantRule (S := S) a) ∧
    (∀ i p, topologyRisk n encode (constantRule a) i p = a) ∧
    (∀ s : S, 1-decisionMass (constantRule a s) = 1-3*a/2) := by
  simp only [topologyRisk, risk, sample_eq] at ⊢
  exact QuartetDesign.minimax_attainment (S := S) (n := n) (encode := encode) (a := a) (ha := ha)

theorem posterior_grid (m : ℕ) (hm : 0 < m) (p r : ℝ)
    (hp : 0 < p) (hp' : p ≤ 1/2) (hr : 0 ≤ r) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ m ∧
      ∃ q : ℝ, q = (j : ℝ)^2 / (2*(m : ℝ)^2) ∧ 0 < q ∧ q ≤ 1/2 ∧
        r*(p/q) + (1-r)*((1-p)/(1-q)) ≤ 1 + 1/(m : ℝ)^2 := by
  exact QuartetDesign.posterior_grid m hm p r hp hp' hr

theorem bernstein_grid (n m : ℕ) (hm : 0 < m) (p : ℝ)
    (hp : 0 ≤ p) (hp' : p ≤ 1/2) (w : Fin (n+1) → ℝ) (hw : ∀ k, 0 ≤ w k) :
    ∃ j : ℕ, j ≤ m ∧
      ∃ q : ℝ, q = (j : ℝ)^2 / (2*(m : ℝ)^2) ∧
      (∑ k, w k * (p^k.val*(1-p)^(n-k.val))) ≤
      (1+1/(m : ℝ)^2)^n * ∑ k, w k * (q^k.val*(1-q)^(n-k.val)) := by
  exact QuartetDesign.bernstein_grid n m hm p hp hp' w hw

theorem square_grid_transfer (n m : ℕ) (hm : 0 < m) (F : Params → ℝ)
    (hpoly : ∀ p, Valid p → ∀ i : Fin 5, ∃ w : Fin (n+1) → ℝ, (∀ k, 0 ≤ w k) ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ 1/2 → F (Function.update p i t) =
        ∑ k, w k * (t^k.val*(1-t)^(n-k.val)))
    (a : ℝ) (hg : ∀ p, Valid p → (∀ i, ∃ j : ℕ, j ≤ m ∧
        p i = (j : ℝ)^2 / (2*(m : ℝ)^2)) → F p ≤ a)
    (p : Params) (hp : Valid p) :
    F p ≤ (1+1/(m : ℝ)^2)^(5*n) * a := by
  exact QuartetDesign.square_grid_transfer n m hm F hpoly a hg p hp

theorem sample_bernstein (n : ℕ) (f : List Outcome → ℝ) (hf : ∀ xs, 0 ≤ f xs)
    (p : Params) (hp : Valid p) (i : Fin 5) :
    ∃ w : Fin (n+1) → ℝ, (∀ k, 0 ≤ w k) ∧ ∀ t : ℝ,
      sample n (Function.update p i t) f =
        ∑ k, w k * (t^k.val*(1-t)^(n-k.val)) := by
  simp only [sample_eq]
  exact QuartetDesign.sample_bernstein n f hf p hp i

theorem square_risk {S : Type} (n m : ℕ) (hm : 0 < m)
    (encode : List Outcome → S) (q : S → Fin 3 → ℝ) (hq : RuleValid q)
    (a : ℝ) (hg : ∀ i p, Valid p → (∀ u, ∃ j : ℕ, j ≤ m ∧
        p u = (j : ℝ)^2 / (2*(m : ℝ)^2)) → topologyRisk n encode q i p ≤ a)
    (i : Fin 3) (p : Params) (hp : Valid p) :
    topologyRisk n encode q i p ≤ (1+1/(m : ℝ)^2)^(5*n)*a := by
  simp only [topologyRisk, risk, sample_eq] at hg ⊢
  exact QuartetDesign.square_risk n m hm encode q hq a hg i p hp

theorem square_mesh (n m : ℕ) (hm : 0 < m) :
    1-((1+1/(m : ℝ)^2)^(5*n))⁻¹ ≤ 5*(n : ℝ)/(1+(m : ℝ)^2) := by
  exact QuartetDesign.square_mesh n m hm

theorem square_design {S : Type} [Fintype S]
    (n m : ℕ) (hm : 0 < m) (encode : List Outcome → S)
    (w : S → ℝ) (hw : ∀ s, 0 ≤ w s) (hsum : ∑ s, w s = 1)
    (a : ℝ) (q : S → Fin 3 → ℝ) (hq : RuleValid q)
    (hg : ∀ i p, Valid p → (∀ u, ∃ j : ℕ, j ≤ m ∧
        p u = (j : ℝ)^2 / (2*(m : ℝ)^2)) → topologyRisk n encode q i p ≤ a)
    (hopt : ∀ r, RuleValid r →
      (∀ i p, Valid p → (∀ u, ∃ j : ℕ, j ≤ m ∧
        p u = (j : ℝ)^2 / (2*(m : ℝ)^2)) → topologyRisk n encode r i p ≤ a) →
      abstention w q ≤ abstention w r) :
    let t := ((1+1/(m : ℝ)^2)^(5*n))⁻¹
    RuleValid (scaled t q) ∧
    (∀ i p, Valid p → topologyRisk n encode (scaled t q) i p ≤ a) ∧
    abstention w (scaled t q) = 1-t+t*abstention w q ∧
    (∀ r, RuleValid r → (∀ i p, Valid p → topologyRisk n encode r i p ≤ a) →
      abstention w q ≤ abstention w r ∧
      abstention w (scaled t q) ≤ abstention w r+5*(n : ℝ)/(1+(m : ℝ)^2)) := by
  simp only [topologyRisk, risk, sample_eq] at hg hopt ⊢
  exact QuartetDesign.square_design n m hm encode w hw hsum a q hq hg hopt

theorem regret_transfer (n m : ℕ) (hm : 0 < m) (f g : List Outcome → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (r : ℝ) (hgrid : ∀ p, Valid p → (∀ u, ∃ j : ℕ, j ≤ m ∧
      p u = (j : ℝ)^2 / (2*(m : ℝ)^2)) → sample n p f - sample n p g ≤ r)
    (p : Params) (hp : Valid p) :
    let t := ((1+1/(m : ℝ)^2)^(5*n))⁻¹
    sample n p f - sample n p (fun x => t*g x) ≤ r + 2*(1-t) := by
  simp only [sample_eq] at hgrid ⊢
  exact QuartetDesign.regret_transfer n m hm f g hf hg r hgrid p hp

theorem regret_lower (z y r t : ℝ) (hz : z ≤ 1) (ht : t ≤ 1)
    (h : t*z-y ≤ r) : z-y ≤ r+(1-t) := by
  exact QuartetDesign.regret_lower z y r t hz ht h

theorem oracle_envelope (a b u d₀ d₁ d₂ z₀ z₁ z₂ : ℝ)
    (hb : 0 ≤ b) (hu : u ≤ 1) (hs : d₀+d₁+d₂ = 2*b)
    (ht : z₀+z₁+z₂ = 2*u) (hd : d₀ ≤ b) (h : d₀+z₀ ≤ 2*a)
    (h₀ : 3*d₀+z₀ ≤ 4*a) (h₁ : 3*d₁+z₁ ≤ 4*a) (h₂ : 3*d₂+z₂ ≤ 4*a) :
    (b+u)/2 ≤ min (5*a/2) (min ((5*a+1)/4) (a+1/3)) := by
  exact QuartetDesign.oracle_envelope a b u d₀ d₁ d₂ z₀ z₁ z₂ hb hu hs ht hd h h₀ h₁ h₂

theorem regret_one_lower (a H R b u v w : ℝ) (h0 : 3*a/2-b ≤ R)
    (h1 : H-(b+u)/2 ≤ R) (h2 : H-(b+v)/2 ≤ R) (h3 : H-(b+w)/2 ≤ R)
    (h4 : 5*b+u+v+w ≤ 12*a) :
    3/4*(H-3*a/2) ≤ R := by
  exact QuartetDesign.regret_one_lower a H R b u v w h0 h1 h2 h3 h4

theorem regret_one_witness (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 2/3) :
    let H := min (5*a/2) (min ((5*a+1)/4) (a+1/3))
    let R := 3/4*(H-3*a/2)
    let b := 3*a/2-R
    let u := 3*a/2+5*R/3
    let d := a-2*R/3
    let z := a+2*R
    0 ≤ R ∧ 0 ≤ b ∧ b ≤ 1 ∧ 0 ≤ u ∧ u ≤ 1 ∧
    2*b/3 = d ∧ 0 ≤ u-d ∧ 0 ≤ u-z ∧ (u-d)+2*(u-z) = u ∧
    d ≤ a ∧ d ≤ z ∧ 3*d+z ≤ 4*a ∧ 5*d+d+2*z ≤ 8*a ∧
    3*a/2-b ≤ R ∧ 3*a/2-(3*b+u)/4 ≤ R ∧ 3*a/2-(5*b+3*u)/8 ≤ R ∧
    H-(b+u)/2 ≤ R := by
  exact QuartetDesign.regret_one_witness a ha ha'

end QuartetDesignChallenge
