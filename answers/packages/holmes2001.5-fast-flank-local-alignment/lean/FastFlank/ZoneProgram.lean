module

public import FastFlank.Observable
import all FastFlank.LengthLaws
import all FastFlank.Variation
import all FastFlank.Observable

/-! Normalized leaf-column generation and its exact TKF91 edge and tree word laws. -/

public noncomputable section
namespace FastFlank

open scoped BigOperators Classical

/-- A finite program whose loops have geometric length and whose steps emit leaf columns. -/
inductive ZoneProgram (A : Type) (k : ℕ)
  | empty
  | emit (c : Column A k)
  | sequence (p q : ZoneProgram A k)
  | choose (n : ℕ) (weight : Fin n → ℝ) (next : Fin n → ZoneProgram A k)
  | geometric (continuation : ℝ) (body : ZoneProgram A k)

def ZoneProgram.Valid {A : Type} {k : ℕ} : ZoneProgram A k → Prop
  | .empty => True
  | .emit _ => True
  | .sequence p q => p.Valid ∧ q.Valid
  | .choose _ w p => (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = 1 ∧ ∀ j, (p j).Valid
  | .geometric b p => b ∈ Set.Ico (0:ℝ) 1 ∧ p.Valid

private def chooseFinite {A X : Type} [Fintype X] {k : ℕ} (weights : X → ℝ)
    (body : X → ZoneProgram A k) : ZoneProgram A k :=
  let E := Fintype.equivFin X
  .choose (Fintype.card X) (weights ∘ E.symm) (body ∘ E.symm)

private theorem chooseFinite_valid {A X : Type} [Fintype X] {k : ℕ} (weights : X → ℝ)
    (weightsNN : ∀ x, 0 ≤ weights x) (total : ∑ x, weights x = 1)
    (body : X → ZoneProgram A k) (bodyValid : ∀ x, (body x).Valid) :
    (chooseFinite weights body).Valid := by
  let E := Fintype.equivFin X
  change (∀ j, 0 ≤ weights (E.symm j)) ∧ (∑ j, weights (E.symm j)) = 1 ∧ ∀ j, (body (E.symm j)).Valid
  exact ⟨fun j => weightsNN _,(E.symm.sum_comp weights).trans total,fun j => bodyValid _⟩

private def firstDescendant {A : Type} [Fintype A] [DecidableEq A]
    (p : Parameters A) (s : ℝ) (a : A) : Option A → ℝ
  | none => emptyBlock p s
  | some b => Real.exp (-p.death*s)*subst p s a b +
      (1-Real.exp (-p.death*s)-emptyBlock p s)*p.pi b

private theorem firstDescendant_nonnegative {A : Type} [Fintype A] [DecidableEq A]
    (p : Parameters A) (hp : p.Valid) (s : ℝ) (hs : 0 ≤ s) (a : A) (b : Option A) :
    0 ≤ firstDescendant p s a b := by
  cases b with
  | none => exact (emptyBlock_range p hp s hs).1
  | some b =>
    exact add_nonneg
      (mul_nonneg (Real.exp_nonneg _) (subst_nonnegative p hp s hs a b))
      (mul_nonneg (mortality_replacement_nonneg p hp s hs) (hp.2.2.1 b))

private theorem firstDescendant_total {A : Type} [Fintype A] [DecidableEq A]
    (p : Parameters A) (hp : p.Valid) (s : ℝ) (hs : 0 ≤ s) (a : A) :
    (∑ b, firstDescendant p s a b) = 1 := by
  rw [Fintype.sum_option]
  simp only [firstDescendant,Finset.sum_add_distrib,← Finset.mul_sum,subst_row_total p hp s a,
    hp.2.2.2.1,mul_one]
  ring

private def letterLoop {A : Type} [Fintype A] {k : ℕ} (p : Parameters A) (r : ℝ)
    (body : A → ZoneProgram A k) : ZoneProgram A k :=
  .geometric r (chooseFinite p.pi body)

private theorem letterLoop_valid {A : Type} [Fintype A] {k : ℕ} (p : Parameters A) (hp : p.Valid)
    (r : ℝ) (hr : r ∈ Set.Ico (0:ℝ) 1) (body : A → ZoneProgram A k)
    (bodyValid : ∀ a, (body a).Valid) : (letterLoop p r body).Valid :=
  ⟨hr,chooseFinite_valid p.pi hp.2.2.1 hp.2.2.2.1 body bodyValid⟩

private def edgeImmortalProgram {A : Type} [Fintype A] {k : ℕ} (p : Parameters A) (s : ℝ)
    (body : A → ZoneProgram A k) : ZoneProgram A k := letterLoop p (rho p*emptyBlock p s) body

private theorem edgeImmortalProgram_valid {A : Type} [Fintype A] {k : ℕ} (p : Parameters A) (hp : p.Valid)
    (s : ℝ) (hs : 0 ≤ s) (body : A → ZoneProgram A k)
    (bodyValid : ∀ a, (body a).Valid) : (edgeImmortalProgram p s body).Valid :=
  letterLoop_valid p hp _ (beta_range p hp s hs) body bodyValid

private def mortalContinuation {A : Type} [Fintype A] {k : ℕ}
    (p : Parameters A) (s : ℝ) (body : A → ZoneProgram A k) : Option A → ZoneProgram A k
  | none => .empty
  | some b => .sequence (body b) (edgeImmortalProgram p s body)

private def edgeMortalProgram {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (p : Parameters A) (s : ℝ) (a : A) (body : A → ZoneProgram A k) : ZoneProgram A k :=
  chooseFinite (firstDescendant p s a) (mortalContinuation p s body)

private theorem edgeMortalProgram_valid {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (p : Parameters A) (hp : p.Valid) (s : ℝ) (hs : 0 ≤ s) (a : A) (body : A → ZoneProgram A k)
    (bodyValid : ∀ a, (body a).Valid) : (edgeMortalProgram p s a body).Valid := by
  apply chooseFinite_valid _ (firstDescendant_nonnegative p hp s hs a) (firstDescendant_total p hp s hs a)
  intro b
  cases b with
  | none => trivial
  | some b => exact ⟨bodyValid b,edgeImmortalProgram_valid p hp s hs body bodyValid⟩

/-- Propagate one observed or ancestral residue to the terminal leaves below the given node. -/
def descendProgram {A : Type} [Fintype A] [DecidableEq A] {k : ℕ} (p : Parameters A) (c : ℝ) :
    Tree k → A → ZoneProgram A k
  | .leaf i, a => .emit (fun j => if j = i then some a else none)
  | .branch sl l sr r, a =>
    .sequence (edgeMortalProgram p (c*sl) a (descendProgram p c l))
      (edgeMortalProgram p (c*sr) a (descendProgram p c r))

private theorem descendProgram_valid {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (p : Parameters A) (hp : p.Valid) (c : ℝ) (hc : 0 ≤ c) (t : Tree k) (ht : t.positiveTimes) :
    ∀ a, (descendProgram p c t a).Valid := by
  induction t with
  | leaf i => intro a; trivial
  | branch sl l sr r ihl ihr =>
    obtain ⟨ls,rs,lp,rp⟩ := ht
    exact fun a => ⟨edgeMortalProgram_valid p hp _ (mul_nonneg hc ls.le) a _ (ihl lp),
      edgeMortalProgram_valid p hp _ (mul_nonneg hc rs.le) a _ (ihr rp)⟩

/-- Initialize immortal prefixes before forwarding letters from the parent. -/
def initializeProgram {A : Type} [Fintype A] [DecidableEq A] {k : ℕ} (p : Parameters A) (c : ℝ) :
    Tree k → ZoneProgram A k
  | .leaf _ => .empty
  | .branch sl l sr r =>
    .sequence (.sequence (initializeProgram p c l) (edgeImmortalProgram p (c*sl) (descendProgram p c l)))
      (.sequence (initializeProgram p c r) (edgeImmortalProgram p (c*sr) (descendProgram p c r)))

private theorem initializeProgram_valid {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (p : Parameters A) (hp : p.Valid) (c : ℝ) (hc : 0 ≤ c) (t : Tree k) (ht : t.positiveTimes) :
    (initializeProgram p c t).Valid := by
  induction t with
  | leaf i => trivial
  | branch sl l sr r ihl ihr =>
    obtain ⟨ls,rs,lp,rp⟩ := ht
    exact ⟨⟨ihl lp,edgeImmortalProgram_valid p hp _ (mul_nonneg hc ls.le) _ (descendProgram_valid p hp c hc l lp)⟩,
      ⟨ihr rp,edgeImmortalProgram_valid p hp _ (mul_nonneg hc rs.le) _ (descendProgram_valid p hp c hc r rp)⟩⟩

def zoneProgram {A : Type} [Fintype A] [DecidableEq A] {k : ℕ} (p : Parameters A) (clock : ℝ)
    (t : Tree k) : ZoneProgram A k :=
  .sequence (initializeProgram p clock t) (letterLoop p (rho p) (descendProgram p clock t))

theorem zoneProgram_valid {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (p : Parameters A) (hp : p.Valid) (c : ℝ) (hc : 0 ≤ c) (t : Tree k) (ht : t.positiveTimes) :
    (zoneProgram p c t).Valid := by
  have r := rho_range p hp
  exact ⟨initializeProgram_valid p hp c hc t ht,
    letterLoop_valid p hp _ ⟨r.1.le,r.2⟩ _ (descendProgram_valid p hp c hc t ht)⟩

/-- A run records the chosen branches and the finite list of repetitions in each loop. -/
def ZoneProgram.Trace {A : Type} {k : ℕ} : ZoneProgram A k → Type
  | .empty => Unit
  | .emit _ => Unit
  | .sequence p q => p.Trace × q.Trace
  | .choose n _ p => Σ i : Fin n, (p i).Trace
  | .geometric _ p => List p.Trace

private def loopTraceWeight {X : Type} (b : ℝ) (w : Law X) (l : List X) : ℝ :=
  ((1-b)*b^l.length)*(l.map w).prod

def ZoneProgram.traceWeight {A : Type} {k : ℕ} : (p : ZoneProgram A k) → Law p.Trace
  | .empty, _ => 1
  | .emit _, _ => 1
  | .sequence p q, t => p.traceWeight t.1*q.traceWeight t.2
  | .choose _ w p, t => w t.1*(p t.1).traceWeight t.2
  | .geometric b p, t => loopTraceWeight b p.traceWeight t

private theorem independent_tuple_probability {X : Type} (w : Law X) (hw : IsProbability w) (n : ℕ) :
    IsProbability (fun x : Fin n → X => ∏ j, w (x j)) := by
  refine ⟨fun x => Finset.prod_nonneg (fun _ _ => hw.1 _),?_⟩
  induction n with
  | zero =>
    letI : Unique (Fin 0 → X) := ⟨⟨fun j => Fin.elim0 j⟩,fun x => funext (fun j => Fin.elim0 j)⟩
    simpa using hasSum_fintype (fun _ : Fin 0 → X => (1:ℝ))
  | succ n ih =>
    let E := Fin.consEquiv (fun _ : Fin (n+1) => X)
    have law := nonneg_product_hasSum w (fun x : Fin n → X => ∏ j, w (x j))
      hw.1 (fun x => Finset.prod_nonneg (fun _ _ => hw.1 _)) 1 1 hw.2 ih
    have carried := E.symm.hasSum_iff.mpr law
    have form (x : Fin (n+1) → X) : w (E.symm x).1*(∏ j, w ((E.symm x).2 j)) = ∏ j, w (x j) := by
      simp [E,Fin.consEquiv,Fin.prod_univ_succ,Fin.tail]
    simpa only [Function.comp_def,one_mul,form] using carried

private theorem loopTrace_probability {X : Type} (b : ℝ) (hb : b ∈ Set.Ico (0:ℝ) 1)
    (w : Law X) (hw : IsProbability w) : IsProbability (loopTraceWeight b w) := by
  let geom (n : ℕ) := (1-b)*b^n
  have geomNN (n : ℕ) : 0 ≤ geom n := mul_nonneg (sub_nonneg.mpr hb.2.le) (pow_nonneg hb.1 _)
  refine ⟨fun l => mul_nonneg (geomNN l.length) (List.prod_nonneg (by
    intro v hv
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hv
    exact hw.1 x)),?_⟩
  let F (x : Σ n, Fin n → X) := geom x.1*(∏ j, w (x.2 j))
  have hn (x : Σ n, Fin n → X) : 0 ≤ F x :=
    mul_nonneg (geomNN _) (Finset.prod_nonneg (fun _ _ => hw.1 _))
  have geomTotal : HasSum geom 1 := by
    change HasSum (fun n : ℕ => (1-b)*b^n) 1
    simpa only [mul_inv_cancel₀ (sub_pos.mpr hb.2).ne'] using
      (hasSum_geometric_of_lt_one hb.1 hb.2).mul_left (1-b)
  have rows (n : ℕ) : HasSum (fun x : Fin n → X => F ⟨n,x⟩) (geom n) := by
    simpa only [mul_one] using (independent_tuple_probability w hw n).2.mul_left (geom n)
  have good : Summable F := (summable_sigma_of_nonneg hn).mpr
    ⟨fun n => (rows n).summable,geomTotal.summable.congr (fun n => (rows n).tsum_eq.symm)⟩
  have source := geomTotal.sigma_of_hasSum rows good
  have actual := List.equivSigmaTuple.hasSum_iff.mpr source
  have form (l : List X) : F (List.equivSigmaTuple l) = loopTraceWeight b w l := by
    change geom l.length*(∏ j, w (l.get j)) = geom l.length*(l.map w).prod
    congr 1
    have L : List.ofFn (fun j => w (l.get j)) = l.map w := by
      change List.ofFn (w ∘ l.get) = l.map w
      rw [← List.map_ofFn,List.ofFn_get]
    rw [← List.prod_ofFn,L]
  simpa only [Function.comp_def,form] using actual

private theorem ZoneProgram.trace_probability {A : Type} {k : ℕ} (p : ZoneProgram A k) (hp : p.Valid) :
    IsProbability p.traceWeight := by
  induction p with
  | empty =>
    change IsProbability (fun _ : Unit => (1:ℝ))
    exact ⟨fun _ => zero_le_one,by simpa using hasSum_fintype (fun _ : Unit => (1:ℝ))⟩
  | emit c =>
    change IsProbability (fun _ : Unit => (1:ℝ))
    exact ⟨fun _ => zero_le_one,by simpa using hasSum_fintype (fun _ : Unit => (1:ℝ))⟩
  | sequence p q ihp ihq => exact product_isProbability _ _ (ihp hp.1) (ihq hp.2)
  | choose n w p ih =>
    obtain ⟨nn,total,valid⟩ := hp
    have F (t : Σ j : Fin n, (p j).Trace) : 0 ≤ w t.1*(p t.1).traceWeight t.2 :=
      mul_nonneg (nn _) ((ih t.1 (valid t.1)).1 t.2)
    refine ⟨F,?_⟩
    have rows (j : Fin n) : HasSum (fun x => w j*(p j).traceWeight x) (w j) := by
      simpa only [mul_one] using (ih j (valid j)).2.mul_left (w j)
    have sum : HasSum w 1 := total ▸ hasSum_fintype w
    have summable := (summable_sigma_of_nonneg F).mpr
      ⟨fun j => (rows j).summable,sum.summable.congr (fun j => (rows j).tsum_eq.symm)⟩
    exact sum.sigma_of_hasSum rows summable
  | geometric b p ih => exact loopTrace_probability b hp.1 _ (ih hp.2)

/-- The columns emitted by a finite program run, in order. -/
def ZoneProgram.traceColumns {A : Type} {k : ℕ} : (p : ZoneProgram A k) → p.Trace → List (Column A k)
  | .empty, _ => []
  | .emit c, _ => [c]
  | .sequence p q, t => p.traceColumns t.1 ++ q.traceColumns t.2
  | .choose _ _ p, t => (p t.1).traceColumns t.2
  | .geometric _ p, t => t.flatMap p.traceColumns

def ZoneProgram.traceWords {A : Type} {k : ℕ} (p : ZoneProgram A k) (t : p.Trace) : LeafWords A k :=
  fun i => (p.traceColumns t).filterMap (· i)

def ZoneProgram.emittedLaw {A : Type} [DecidableEq A] {k : ℕ} (p : ZoneProgram A k) : Law (LeafWords A k) :=
  pushforward p.traceWords p.traceWeight

private theorem loopTraceWeight_cons {X : Type} (b : ℝ) (w : Law X) (x : X) (xs : List X) :
    loopTraceWeight b w (x::xs) = b*w x*loopTraceWeight b w xs := by
  simp only [loopTraceWeight,List.length_cons,pow_succ,List.map_cons,List.prod_cons]
  ring

private def listMapConsFiber {X Y : Type} (f : X → Y) (y : Y) (ys : List Y) :
    {l : List X // l.map f = y::ys} ≃ {x : X // f x = y} × {l : List X // l.map f = ys} where
  toFun l := match l with
    | ⟨[], h⟩ => by simp at h
    | ⟨x::xs,h⟩ => ⟨⟨x,(List.cons.inj h).1⟩,⟨xs,(List.cons.inj h).2⟩⟩
  invFun z := ⟨z.1.1::z.2.1,by rw [List.map_cons,z.1.2,z.2.2]⟩
  left_inv := by
    rintro ⟨l,h⟩
    cases l with
    | nil => simp at h
    | cons x xs => rfl
  right_inv := by rintro ⟨⟨x,h⟩,⟨xs,h'⟩⟩; rfl

/-- A geometric run followed by a letterwise observation has the geometric law of the observed
one-step distribution. -/
private theorem loopTrace_pushforward_map {X Y : Type} [DecidableEq Y] (f : X → Y) (b : ℝ)
    (hb : b ∈ Set.Ico (0:ℝ) 1) (w : Law X) (hw : IsProbability w) :
    pushforward (List.map f) (loopTraceWeight b w) = loopTraceWeight b (pushforward f w) := by
  funext l
  induction l with
  | nil =>
    unfold pushforward
    rw [tsum_eq_single ([] : List X)]
    · simp [loopTraceWeight]
    · intro x ne
      have maps : x.map f ≠ [] := by
        intro empty
        exact ne (List.map_eq_nil_iff.mp empty)
      simp [maps]
  | cons y ys ih =>
    rw [loopTraceWeight_cons,← ih,pushforward_fiber,pushforward_fiber,pushforward_fiber]
    let E := listMapConsFiber f y ys
    let headWeight : {x : X // f x = y} → ℝ := fun x => w x
    let tailWeight : {x : List X // x.map f = ys} → ℝ := fun x => loopTraceWeight b w x
    have headSummable : Summable headWeight := hw.2.summable.subtype _
    have tailSummable : Summable tailWeight := (loopTrace_probability b hb w hw).2.summable.subtype _
    have pair := nonneg_product_hasSum headWeight tailWeight (fun x => hw.1 x)
      (fun x => (loopTrace_probability b hb w hw).1 x) _ _ headSummable.hasSum tailSummable.hasSum
    have scaled := pair.mul_left b
    have actual := E.hasSum_iff.mpr scaled
    have form (x : {l : List X // l.map f = y::ys}) :
        b*(headWeight (E x).1*tailWeight (E x).2) = loopTraceWeight b w x := by
      obtain ⟨l,h⟩ := x
      cases l with
      | nil => simp at h
      | cons x xs =>
        change b*(w x*loopTraceWeight b w xs) = loopTraceWeight b w (x::xs)
        rw [loopTraceWeight_cons,mul_assoc]
    change HasSum (fun x => b*(headWeight (E x).1*tailWeight (E x).2)) _ at actual
    simp_rw [form] at actual
    rw [actual.tsum_eq,mul_assoc]

private def chosenSymbol {A X : Type} [Fintype X] {k : ℕ} (w : Law X)
    (body : X → ZoneProgram A k) (t : (chooseFinite w body).Trace) : X :=
  (Fintype.equivFin X).symm t.1

private theorem chooseFinite_sourceLaw {A X : Type} [Fintype X] [DecidableEq X] {k : ℕ}
    (w : Law X) (wNN : ∀ x, 0 ≤ w x) (total : ∑ x, w x = 1)
    (body : X → ZoneProgram A k) (bodyV : ∀ x, (body x).Valid) :
    pushforward (chosenSymbol w body) (chooseFinite w body).traceWeight = w := by
  funext x
  let E := Fintype.equivFin X
  let W := chooseFinite w body
  let F (z : W.Trace) := if chosenSymbol w body z = x then W.traceWeight z else 0
  have known := ZoneProgram.trace_probability _ (chooseFinite_valid w wNN total body bodyV)
  have sign (z : W.Trace) : 0 ≤ F z := by unfold F; split; exact known.1 z; exact le_rfl
  have sum : Summable F := Summable.of_nonneg_of_le sign
    (fun z => by unfold F; split; exact le_rfl; exact known.1 z) known.2.summable
  let cell (j : Fin (Fintype.card X)) := if E.symm j = x then w x else 0
  have rows (j : Fin (Fintype.card X)) :
      HasSum (fun z : (body (E.symm j)).Trace => F ⟨j,z⟩) (cell j) := by
    by_cases e : E.symm j = x
    · have form (z : (body (E.symm j)).Trace) :
          F ⟨j,z⟩ = w (E.symm j)*(body (E.symm j)).traceWeight z := by
        change (if E.symm j = x then w (E.symm j)*(body (E.symm j)).traceWeight z else 0) = _
        rw [ite_eq_left e]
      simp_rw [form]
      have bias := ((ZoneProgram.trace_probability _ (bodyV (E.symm j))).2.mul_left (w (E.symm j)))
      simpa only [cell,ite_eq_left e,mul_one,e] using bias
    · have form (z : (body (E.symm j)).Trace) : F ⟨j,z⟩ = 0 := by
        change (if E.symm j = x then w (E.symm j)*(body (E.symm j)).traceWeight z else 0) = _
        rw [ite_eq_right e]
      simp_rw [form,cell,ite_eq_right e]
      exact hasSum_zero
  have carried := sum.hasSum.sigma rows
  change (∑' z, F z) = w x
  rw [← carried.tsum_eq,tsum_eq_single (E x)]
  · simp [cell]
  · intro j ne
    have absent : E.symm j ≠ x := fun e => ne (E.symm_apply_eq.mp e)
    simp [cell,absent]

private def loopLetters {A : Type} [Fintype A] {k : ℕ} (p : Parameters A) (b : ℝ)
    (body : A → ZoneProgram A k) (t : (letterLoop p b body).Trace) : Word A :=
  t.map (chosenSymbol p.pi body)

private theorem letterLoop_sourceLaw {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (p : Parameters A) (hp : p.Valid) (b : ℝ) (hb : b ∈ Set.Ico (0:ℝ) 1)
    (body : A → ZoneProgram A k) (bodyV : ∀ a, (body a).Valid) :
    pushforward (loopLetters p b body) (letterLoop p b body).traceWeight = loopTraceWeight b p.pi := by
  change pushforward (List.map (chosenSymbol p.pi body)) (loopTraceWeight b (chooseFinite p.pi body).traceWeight) = _
  rw [loopTrace_pushforward_map _ _ hb _ (ZoneProgram.trace_probability _
    (chooseFinite_valid p.pi hp.2.2.1 hp.2.2.2.1 body bodyV)),
    chooseFinite_sourceLaw p.pi hp.2.2.1 hp.2.2.2.1 body bodyV]

private theorem immortal_program_sourceLaw {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (p : Parameters A) (hp : p.Valid) (s : ℝ) (hs : 0 ≤ s)
    (body : A → ZoneProgram A k) (bodyV : ∀ a, (body a).Valid) :
    pushforward (loopLetters p (rho p*emptyBlock p s) body) (edgeImmortalProgram p s body).traceWeight =
      immortalBlock p s := by
  unfold edgeImmortalProgram
  exact letterLoop_sourceLaw p hp _ (beta_range p hp s hs) body bodyV

private def choiceOutput {A X Y : Type} [Fintype X] {k : ℕ} (w : Law X)
    (body : X → ZoneProgram A k) (output : (x : X) → (body x).Trace → Y)
    (t : (chooseFinite w body).Trace) : Y := output (chosenSymbol w body t) t.2

private theorem chooseFinite_outputLaw {A X Y : Type} [Fintype X] [DecidableEq Y] {k : ℕ}
    (w : Law X) (nn : ∀ x, 0 ≤ w x) (total : ∑ x, w x = 1)
    (body : X → ZoneProgram A k) (bodyV : ∀ x, (body x).Valid)
    (output : (x : X) → (body x).Trace → Y) (y : Y) :
    pushforward (choiceOutput w body output) (chooseFinite w body).traceWeight y =
      ∑ i, w i * pushforward (output i) (body i).traceWeight y := by
  let E := Fintype.equivFin X
  let W := chooseFinite w body
  let F (z : W.Trace) := if choiceOutput w body output z = y then W.traceWeight z else 0
  have known := ZoneProgram.trace_probability _ (chooseFinite_valid w nn total body bodyV)
  have sign (z : W.Trace) : 0 ≤ F z := by unfold F; split; exact known.1 z; exact le_rfl
  have sum : Summable F := Summable.of_nonneg_of_le sign
    (fun z => by unfold F; split; exact le_rfl; exact known.1 z) known.2.summable
  let cell (x : X) := w x * pushforward (output x) (body x).traceWeight y
  have rows (j : Fin (Fintype.card X)) :
      HasSum (fun z : (body (E.symm j)).Trace => F ⟨j,z⟩) (cell (E.symm j)) := by
    let x := E.symm j
    let chosenWeight (z : (body x).Trace) := if output x z = y then (body x).traceWeight z else 0
    have law := ZoneProgram.trace_probability _ (bodyV x)
    have summable : Summable chosenWeight := Summable.of_nonneg_of_le
      (fun z => by unfold chosenWeight; split; exact law.1 z; exact le_rfl)
      (fun z => by unfold chosenWeight; split; exact le_rfl; exact law.1 z) law.2.summable
    have form (z : (body x).Trace) : F ⟨j,z⟩ = w x*chosenWeight z := by
      change (if output x z = y then w x*(body x).traceWeight z else 0) = _
      by_cases hit : output x z = y <;> simp [chosenWeight,hit]
    simp_rw [form]
    exact summable.hasSum.mul_left (w x)
  have gathered := sum.hasSum.sigma rows
  change (∑' z, F z) = ∑ x, cell x
  rw [← gathered.tsum_eq,tsum_fintype]
  exact E.symm.sum_comp cell

private theorem sequence_right_projection {A X : Type} [DecidableEq X] {k : ℕ}
    (p q : ZoneProgram A k) (hp : p.Valid) (hq : q.Valid) (f : q.Trace → X) :
    pushforward (fun z : (p.sequence q).Trace => f z.2) (p.sequence q).traceWeight =
      pushforward f q.traceWeight := by
  funext x
  let test (z : q.Trace) := eventScore (fun y => f y = x) z
  have eq := product_expected_snd p.traceWeight q.traceWeight (ZoneProgram.trace_probability _ hp)
    (ZoneProgram.trace_probability _ hq) test (eventScore_unit _)
  have left (z : p.Trace × q.Trace) : productLaw p.traceWeight q.traceWeight z*test z.2 =
      if f z.2 = x then (p.sequence q).traceWeight z else 0 := by
    by_cases t : f z.2 = x <;> simp [test,eventScore,t,productLaw,ZoneProgram.traceWeight]
  have right (z : q.Trace) : q.traceWeight z*test z = if f z = x then q.traceWeight z else 0 := by
    by_cases t : f z = x <;> simp [test,eventScore,t]
  simp_rw [left,right] at eq
  exact eq

private def mortalContinuationLetters {A : Type} [Fintype A] {k : ℕ}
    (p : Parameters A) (s : ℝ) (body : A → ZoneProgram A k) :
    (a : Option A) → (mortalContinuation p s body a).Trace → Word A
  | none, _ => []
  | some a, z => a::loopLetters p (rho p*emptyBlock p s) body z.2

private def mortalLetters {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (p : Parameters A) (s : ℝ) (a : A) (body : A → ZoneProgram A k) :
    (edgeMortalProgram p s a body).Trace → Word A :=
  choiceOutput (firstDescendant p s a) (mortalContinuation p s body) (mortalContinuationLetters p s body)

private theorem pushforward_cons {A : Type} [DecidableEq A] (a : A) (p : Law (Word A)) :
    pushforward (List.cons a) p = fun w => match w with
    | [] => 0
    | b::tail => if a = b then p tail else 0 := by
  funext w
  unfold pushforward
  cases w with
  | nil => simp
  | cons b tail =>
    by_cases eq : a = b
    · subst b
      rw [tsum_eq_single tail]
      · simp
      · intro y ne
        simp [ne]
    · simp [eq]

private theorem mortal_program_sourceLaw {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (p : Parameters A) (hp : p.Valid) (s : ℝ) (hs : 0 ≤ s) (a : A)
    (body : A → ZoneProgram A k) (bodyV : ∀ a, (body a).Valid) :
    pushforward (mortalLetters p s a body) (edgeMortalProgram p s a body).traceWeight =
      mortalBlock p s a := by
  let K := mortalContinuation p s body
  let project := mortalContinuationLetters p s body
  have startV : ∀ z, (K z).Valid := by
    intro z
    cases z with
    | none => trivial
    | some u => exact ⟨bodyV u,edgeImmortalProgram_valid p hp s hs body bodyV⟩
  let l (z : Option A) := pushforward (project z) (K z).traceWeight
  have empty (y : Word A) : l none y = if y = [] then 1 else 0 := by
    change (∑' z : Unit, if ([] : Word A) = y then (1:ℝ) else 0) = _
    by_cases now : y = []
    · simp [now,tsum_fintype]
    · simp [now,Ne.symm now]
  have branch (b : A) : l (some b) = pushforward (List.cons b) (immortalBlock p s) := by
    let tail := edgeImmortalProgram p s body
    let letters : tail.Trace → Word A := loopLetters p (rho p*emptyBlock p s) body
    have tailV := edgeImmortalProgram_valid p hp s hs body bodyV
    change pushforward (fun z : ((body b).sequence tail).Trace => b::letters z.2)
      ((body b).sequence tail).traceWeight = _
    refine (sequence_right_projection (body b) tail (bodyV b) tailV (fun z => b::letters z)).trans ?_
    change pushforward (List.cons b ∘ letters) tail.traceWeight = _
    calc
      _ = pushforward (List.cons b) (pushforward letters tail.traceWeight) :=
        (pushforward_comp_local letters (List.cons b) tail.traceWeight
          (ZoneProgram.trace_probability _ tailV)).symm
      _ = _ := congrArg (pushforward (List.cons b)) (immortal_program_sourceLaw p hp s hs body bodyV)
  funext y
  change pushforward (choiceOutput (firstDescendant p s a) K project)
    (chooseFinite (firstDescendant p s a) K).traceWeight y = _
  rw [chooseFinite_outputLaw _ (firstDescendant_nonnegative p hp s hs a) (firstDescendant_total p hp s hs a)
    K startV project y]
  change (∑ z, firstDescendant p s a z * l z y) = _
  rw [Fintype.sum_option,empty]
  simp_rw [branch,pushforward_cons]
  cases y with
  | nil => simp [firstDescendant,mortalBlock]
  | cons b tail =>
    have matchSum : (∑ x, firstDescendant p s a (some x) * (if x = b then immortalBlock p s tail else 0)) =
        firstDescendant p s a (some b) * immortalBlock p s tail := by
      rw [Finset.sum_eq_single b]
      · simp
      · intro x _ ne
        simp [ne]
      · intro absent
        exact (absent (Finset.mem_univ b)).elim
    simp only [List.cons_ne_nil,ite_false,mul_zero,zero_add,matchSum]
    unfold firstDescendant immortalBlock mortalBlock
    ring

private def wordProgram {A : Type} {k : ℕ} (body : A → ZoneProgram A k) : Word A → ZoneProgram A k
  | [] => .empty
  | a::as => .sequence (body a) (wordProgram body as)

private def groupRuns {A : Type} {k : ℕ} (body : A → ZoneProgram A k) :
    List (Σ a : A, (body a).Trace) → Σ w : Word A, (wordProgram body w).Trace
  | [] => ⟨[],()⟩
  | x::xs =>
    let tail := groupRuns body xs
    ⟨x.1::tail.1,(x.2,tail.2)⟩

private def ungroupRuns {A : Type} {k : ℕ} (body : A → ZoneProgram A k) :
    (w : Word A) → (wordProgram body w).Trace → List (Σ a : A, (body a).Trace)
  | [], _ => []
  | a::as, t => ⟨a,t.1⟩::ungroupRuns body as t.2

private def groupedRunsEquiv {A : Type} {k : ℕ} (body : A → ZoneProgram A k) :
    List (Σ a : A, (body a).Trace) ≃ Σ w : Word A, (wordProgram body w).Trace where
  toFun := groupRuns body
  invFun t := ungroupRuns body t.1 t.2
  left_inv := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rcases x with ⟨a,ra⟩
      change (⟨a,ra⟩ : Σ a : A, (body a).Trace)::ungroupRuns body (groupRuns body xs).1 (groupRuns body xs).2 = _
      change ungroupRuns body (groupRuns body xs).1 (groupRuns body xs).2 = xs at ih
      rw [ih]
  right_inv := by
    rintro ⟨x,r⟩
    induction x with
    | nil =>
      change Unit at r
      cases r
      rfl
    | cons a as ih =>
      change (body a).Trace × (wordProgram body as).Trace at r
      rcases r with ⟨ra,rs⟩
      change (let tail := groupRuns body (ungroupRuns body as rs)
              ⟨a::tail.1,(ra,tail.2)⟩ : Σ w : Word A, (wordProgram body w).Trace) = _
      rw [ih rs]

private def finiteChoiceTraceEquiv {A : Type} [Fintype A] {k : ℕ} (w : Law A)
    (body : A → ZoneProgram A k) : (chooseFinite w body).Trace ≃ Σ a : A, (body a).Trace := by
  let E := Fintype.equivFin A
  change (Σ j : Fin (Fintype.card A), (body (E.symm j)).Trace) ≃ Σ a : A, (body a).Trace
  exact Equiv.sigmaCongrLeft (β := fun a => (body a).Trace) E.symm

private def listMapEquiv {X Y : Type} (E : X ≃ Y) : List X ≃ List Y where
  toFun := List.map E
  invFun := List.map E.symm
  left_inv t := by simp [List.map_map,Function.comp_def]
  right_inv t := by simp [List.map_map,Function.comp_def]

private def letterLoopRunsEquiv {A : Type} [Fintype A] {k : ℕ} (p : Parameters A) (b : ℝ)
    (body : A → ZoneProgram A k) :
    (letterLoop p b body).Trace ≃ Σ w : Word A, (wordProgram body w).Trace :=
  (listMapEquiv (finiteChoiceTraceEquiv p.pi body)).trans (groupedRunsEquiv body)

private theorem groupedRuns_weight {A : Type} {k : ℕ} (weight : Law A) (b : ℝ)
    (body : A → ZoneProgram A k) (x : List (Σ a : A, (body a).Trace)) :
    loopTraceWeight b (fun r => weight r.1*(body r.1).traceWeight r.2) x =
      loopTraceWeight b weight (groupRuns body x).1 *
        (wordProgram body (groupRuns body x).1).traceWeight (groupRuns body x).2 := by
  induction x with
  | nil => simp [loopTraceWeight,groupRuns,wordProgram,ZoneProgram.traceWeight]
  | cons c t ih =>
    rcases c with ⟨a,r⟩
    change loopTraceWeight b (fun x => weight x.1*(body x.1).traceWeight x.2) (⟨a,r⟩::t) =
      loopTraceWeight b weight (a::(groupRuns body t).1) *
        ((body a).traceWeight r*(wordProgram body (groupRuns body t).1).traceWeight (groupRuns body t).2)
    rw [loopTraceWeight_cons,ih,loopTraceWeight_cons]
    ring

private theorem letterLoopRuns_weight {A : Type} [Fintype A] {k : ℕ} (p : Parameters A) (b : ℝ)
    (body : A → ZoneProgram A k) (x : (letterLoop p b body).Trace) :
    let run := letterLoopRunsEquiv p b body x
    (letterLoop p b body).traceWeight x = loopTraceWeight b p.pi run.1 *
      (wordProgram body run.1).traceWeight run.2 := by
  let E := finiteChoiceTraceEquiv p.pi body
  change List (chooseFinite p.pi body).Trace at x
  change loopTraceWeight b (chooseFinite p.pi body).traceWeight x =
    loopTraceWeight b p.pi (groupRuns body (x.map E)).1 *
      (wordProgram body (groupRuns body (x.map E)).1).traceWeight (groupRuns body (x.map E)).2
  rw [← groupedRuns_weight p.pi b body (x.map E)]
  have branch (r : (chooseFinite p.pi body).Trace) : (chooseFinite p.pi body).traceWeight r =
      p.pi (E r).1*(body (E r).1).traceWeight (E r).2 := rfl
  have shape : (x.map (chooseFinite p.pi body).traceWeight) =
      (x.map E).map (fun r => p.pi r.1*(body r.1).traceWeight r.2) := by
    rw [List.map_map]
    exact congrArg (List.map · x) (funext branch)
  unfold loopTraceWeight
  simp only [List.length_map,shape]

private theorem groupedRuns_columns {A : Type} {k : ℕ} (body : A → ZoneProgram A k)
    (x : List (Σ a : A, (body a).Trace)) :
    x.flatMap (fun r => (body r.1).traceColumns r.2) =
      (wordProgram body (groupRuns body x).1).traceColumns (groupRuns body x).2 := by
  induction x with
  | nil => rfl
  | cons r t ih =>
    change (body r.1).traceColumns r.2 ++ t.flatMap (fun r => (body r.1).traceColumns r.2) =
      (body r.1).traceColumns r.2 ++ (wordProgram body (groupRuns body t).1).traceColumns (groupRuns body t).2
    rw [ih]

private theorem letterLoopRuns_columns {A : Type} [Fintype A] {k : ℕ} (p : Parameters A) (b : ℝ)
    (body : A → ZoneProgram A k) (x : (letterLoop p b body).Trace) :
    let run := letterLoopRunsEquiv p b body x
    (letterLoop p b body).traceColumns x = (wordProgram body run.1).traceColumns run.2 := by
  let E := finiteChoiceTraceEquiv p.pi body
  change List (chooseFinite p.pi body).Trace at x
  change x.flatMap (chooseFinite p.pi body).traceColumns =
    (wordProgram body (groupRuns body (x.map E)).1).traceColumns (groupRuns body (x.map E)).2
  rw [← groupedRuns_columns, List.flatMap_map]
  rfl

private def zipBranchRuns {A : Type} {k : ℕ} (left right : A → ZoneProgram A k) :
    (w : Word A) → (wordProgram left w).Trace → (wordProgram right w).Trace →
      (wordProgram (fun a => (left a).sequence (right a)) w).Trace
  | [], _, _ => ()
  | _::w, l, r => ((l.1,r.1),zipBranchRuns left right w l.2 r.2)

private def unzipBranchRuns {A : Type} {k : ℕ} (left right : A → ZoneProgram A k) :
    (w : Word A) → (wordProgram (fun a => (left a).sequence (right a)) w).Trace →
      (wordProgram left w).Trace × (wordProgram right w).Trace
  | [], _ => ((),())
  | _::w, z =>
    let tail := unzipBranchRuns left right w z.2
    ((z.1.1,tail.1),(z.1.2,tail.2))

private def branchRunsEquiv {A : Type} {k : ℕ} (left right : A → ZoneProgram A k) (w : Word A) :
    (wordProgram left w).Trace × (wordProgram right w).Trace ≃
      (wordProgram (fun a => (left a).sequence (right a)) w).Trace where
  toFun x := zipBranchRuns left right w x.1 x.2
  invFun x := unzipBranchRuns left right w x
  left_inv := by
    rintro ⟨l,r⟩
    induction w with
    | nil =>
      change Unit at l r
      cases l
      cases r
      rfl
    | cons a w ih =>
      change (left a).Trace × (wordProgram left w).Trace at l
      change (right a).Trace × (wordProgram right w).Trace at r
      rcases l with ⟨l,ls⟩
      rcases r with ⟨r,rs⟩
      have sub : unzipBranchRuns left right w (zipBranchRuns left right w ls rs) = (ls,rs) := ih ls rs
      change (let tail := unzipBranchRuns left right w (zipBranchRuns left right w ls rs)
              ((l,tail.1),(r,tail.2))) = ((l,ls),(r,rs))
      rw [sub]
  right_inv := by
    intro z
    induction w with
    | nil =>
      change Unit at z
      cases z
      rfl
    | cons a w ih =>
      change ((left a).Trace × (right a).Trace) × (wordProgram (fun a => (left a).sequence (right a)) w).Trace at z
      rcases z with ⟨⟨l,r⟩,z⟩
      let tail := unzipBranchRuns left right w z
      have sub : zipBranchRuns left right w tail.1 tail.2 = z := ih z
      change ((l,r),zipBranchRuns left right w tail.1 tail.2) = ((l,r),z)
      rw [sub]

private theorem zipBranchRuns_weight {A : Type} {k : ℕ} (left right : A → ZoneProgram A k)
    (w : Word A) (l : (wordProgram left w).Trace) (r : (wordProgram right w).Trace) :
    (wordProgram (fun a => (left a).sequence (right a)) w).traceWeight (zipBranchRuns left right w l r) =
      (wordProgram left w).traceWeight l * (wordProgram right w).traceWeight r := by
  induction w with
  | nil =>
    change (1:ℝ) = 1*1
    ring
  | cons a w ih =>
    change (left a).Trace × (wordProgram left w).Trace at l
    change (right a).Trace × (wordProgram right w).Trace at r
    rcases l with ⟨l,ls⟩
    rcases r with ⟨r,rs⟩
    change ((left a).traceWeight l*(right a).traceWeight r)*
        (wordProgram (fun a => (left a).sequence (right a)) w).traceWeight (zipBranchRuns left right w ls rs) =
      ((left a).traceWeight l*(wordProgram left w).traceWeight ls) *
        ((right a).traceWeight r*(wordProgram right w).traceWeight rs)
    rw [ih]
    ring

private def ZoneProgram.SupportOn {A : Type} {k : ℕ} (s : Set (Fin k)) : ZoneProgram A k → Prop
  | .empty => True
  | .emit c => ∀ i ∉ s, c i = none
  | .sequence p q => p.SupportOn s ∧ q.SupportOn s
  | .choose _ _ p => ∀ z, (p z).SupportOn s
  | .geometric _ p => p.SupportOn s

private theorem traceWords_sequence {A : Type} {k : ℕ} (p q : ZoneProgram A k)
    (t : (p.sequence q).Trace) (i : Fin k) :
    (p.sequence q).traceWords t i = p.traceWords t.1 i ++ q.traceWords t.2 i := by
  exact List.filterMap_append

private theorem traceWords_absent {A : Type} {k : ℕ} (p : ZoneProgram A k) (s : Set (Fin k))
    (hs : p.SupportOn s) (i : Fin k) (hi : i ∉ s) (t : p.Trace) : p.traceWords t i = [] := by
  induction p with
  | empty => rfl
  | emit c =>
    have none := hs i hi
    simp [ZoneProgram.traceWords,ZoneProgram.traceColumns,none]
  | sequence p q ihp ihq => rw [traceWords_sequence,ihp hs.1,ihq hs.2]; rfl
  | choose n w p ih => exact ih t.1 (hs t.1) t.2
  | geometric b p ih =>
    change List p.Trace at t
    induction t with
    | nil => rfl
    | cons t ts rest =>
      change ((p.traceColumns t ++ ts.flatMap p.traceColumns).filterMap (· i)) = []
      rw [List.filterMap_append]
      exact congrArg₂ (· ++ ·) (ih hs t) rest

private theorem zippedBranchWords {A : Type} {k : ℕ} (left right : A → ZoneProgram A k)
    (u v : Set (Fin k)) (hLeft : ∀ a, (left a).SupportOn u) (hRight : ∀ a, (right a).SupportOn v)
    (disjoint : Disjoint u v) (w : Word A) (l : (wordProgram left w).Trace)
    (r : (wordProgram right w).Trace) (i : Fin k) :
    (wordProgram (fun a => (left a).sequence (right a)) w).traceWords (zipBranchRuns left right w l r) i =
      (wordProgram left w).traceWords l i ++ (wordProgram right w).traceWords r i := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change (left a).Trace × (wordProgram left w).Trace at l
    change (right a).Trace × (wordProgram right w).Trace at r
    rcases l with ⟨l,ls⟩
    rcases r with ⟨r,rs⟩
    have expand : ((left a).sequence (right a)).traceWords (l,r) i =
        (left a).traceWords l i ++ (right a).traceWords r i := traceWords_sequence _ _ _ _
    have mid := ih ls rs
    change _ = (wordProgram left (a::w)).traceWords (l,ls) i ++ (wordProgram right (a::w)).traceWords (r,rs) i
    calc
      _ = ((left a).traceWords l i ++ (right a).traceWords r i) ++
            ((wordProgram left w).traceWords ls i ++ (wordProgram right w).traceWords rs i) := by
        have step := traceWords_sequence ((left a).sequence (right a))
          (wordProgram (fun a => (left a).sequence (right a)) w) ((l,r),zipBranchRuns left right w ls rs) i
        exact step.trans (congrArg₂ (· ++ ·) expand mid)
      _ = _ := by
        have absent (ps : A → ZoneProgram A k) (s : Set (Fin k)) (hs : ∀ a, (ps a).SupportOn s)
            (hi : i ∉ s) (z : Word A) (t : (wordProgram ps z).Trace) :
            (wordProgram ps z).traceWords t i = [] := by
          apply traceWords_absent _ s _ i hi
          induction z with
          | nil => trivial
          | cons z zs ih => exact ⟨hs z,ih (t := t.2)⟩
        have lwords := traceWords_sequence (left a) (wordProgram left w) (l,ls) i
        have rwords := traceWords_sequence (right a) (wordProgram right w) (r,rs) i
        change _ = (ZoneProgram.sequence (left a) (wordProgram left w)).traceWords (l,ls) i ++
          (ZoneProgram.sequence (right a) (wordProgram right w)).traceWords (r,rs) i
        rw [lwords,rwords]
        by_cases inU : i ∈ u
        · have notV : i ∉ v := fun inV => (Set.disjoint_left.mp disjoint) inU inV
          rw [traceWords_absent _ v (hRight _) _ notV r, absent right v hRight notV w rs]
          simp
        · rw [traceWords_absent _ u (hLeft _) _ inU l, absent left u hLeft inU w ls]
          simp

private theorem wordProgram_valid {A : Type} {k : ℕ} (body : A → ZoneProgram A k)
    (h : ∀ a, (body a).Valid) (w : Word A) : (wordProgram body w).Valid := by
  induction w with
  | nil => trivial
  | cons a w ih => exact ⟨h a,ih⟩

/-- The part of the simulation conditional on the root word. -/
def conditionalZoneProgram {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (p : Parameters A) (c : ℝ) (t : Tree k) (w : Word A) : ZoneProgram A k :=
  .sequence (initializeProgram p c t) (wordProgram (descendProgram p c t) w)

private theorem conditionalZoneProgram_valid {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (p : Parameters A) (hp : p.Valid) (c : ℝ) (hc : 0 ≤ c) (t : Tree k) (ht : t.positiveTimes)
    (w : Word A) : (conditionalZoneProgram p c t w).Valid :=
  ⟨initializeProgram_valid p hp c hc t ht,wordProgram_valid _ (descendProgram_valid p hp c hc t ht) w⟩

private def rootRunsEquiv {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (p : Parameters A) (c : ℝ) (t : Tree k) :
    (zoneProgram p c t).Trace ≃ Σ w : Word A, (conditionalZoneProgram p c t w).Trace where
  toFun x :=
    let inner := letterLoopRunsEquiv p (rho p) (descendProgram p c t) x.2
    ⟨inner.1,(x.1,inner.2)⟩
  invFun x := (x.2.1,(letterLoopRunsEquiv p (rho p) (descendProgram p c t)).symm ⟨x.1,x.2.2⟩)
  left_inv := by
    intro x
    change (initializeProgram p c t).Trace × (letterLoop p (rho p) (descendProgram p c t)).Trace at x
    let E := letterLoopRunsEquiv p (rho p) (descendProgram p c t)
    change (x.1,E.symm ⟨(E x.2).1,(E x.2).2⟩) = x
    rw [show (⟨(E x.2).1,(E x.2).2⟩ : Σ w : Word A, (wordProgram (descendProgram p c t) w).Trace) = E x.2 from rfl,
      Equiv.symm_apply_apply]
  right_inv := by
    rintro ⟨w,x⟩
    change (initializeProgram p c t).Trace × (wordProgram (descendProgram p c t) w).Trace at x
    let E := letterLoopRunsEquiv p (rho p) (descendProgram p c t)
    have h := E.apply_symm_apply ⟨w,x.2⟩
    change (let y := E (E.symm ⟨w,x.2⟩); ⟨y.1,(x.1,y.2)⟩ : Σ w : Word A, (conditionalZoneProgram p c t w).Trace) = _
    rw [h]

private theorem rootRuns_weight {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (p : Parameters A) (c : ℝ) (t : Tree k) (x : (zoneProgram p c t).Trace) :
    let z := rootRunsEquiv p c t x
    (zoneProgram p c t).traceWeight x = stationary p z.1*(conditionalZoneProgram p c t z.1).traceWeight z.2 := by
  let E := letterLoopRunsEquiv p (rho p) (descendProgram p c t)
  let I := initializeProgram p c t
  let L := letterLoop p (rho p) (descendProgram p c t)
  change I.Trace × L.Trace at x
  change I.traceWeight x.1 * L.traceWeight x.2 = stationary p (E x.2).1 *
    (I.traceWeight x.1 * (wordProgram (descendProgram p c t) (E x.2).1).traceWeight (E x.2).2)
  have h := letterLoopRuns_weight p (rho p) (descendProgram p c t) x.2
  have h' : L.traceWeight x.2 = stationary p (E x.2).1 *
      (wordProgram (descendProgram p c t) (E x.2).1).traceWeight (E x.2).2 := h
  rw [h']
  ring

private theorem rootRuns_columns {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (p : Parameters A) (c : ℝ) (t : Tree k) (x : (zoneProgram p c t).Trace) :
    let z := rootRunsEquiv p c t x
    (zoneProgram p c t).traceColumns x = (conditionalZoneProgram p c t z.1).traceColumns z.2 := by
  let E := letterLoopRunsEquiv p (rho p) (descendProgram p c t)
  let I := initializeProgram p c t
  let L := letterLoop p (rho p) (descendProgram p c t)
  change I.Trace × L.Trace at x
  change I.traceColumns x.1 ++ L.traceColumns x.2 = I.traceColumns x.1 ++
    (wordProgram (descendProgram p c t) (E x.2).1).traceColumns (E x.2).2
  exact congrArg (I.traceColumns x.1 ++ ·) (letterLoopRuns_columns p (rho p) _ x.2)

theorem zoneProgram_root_mixture {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (p : Parameters A) (hp : p.Valid) (c : ℝ) (hc : 0 ≤ c) (t : Tree k) (ht : t.positiveTimes)
    (w : LeafWords A k) :
    (zoneProgram p c t).emittedLaw w = ∑' x,
      stationary p x*(conditionalZoneProgram p c t x).emittedLaw w := by
  let g := zoneProgram p c t
  let edge (x : Word A) := conditionalZoneProgram p c t x
  let E := rootRunsEquiv p c t
  let weight (x : g.Trace) := if g.traceWords x = w then g.traceWeight x else 0
  have prog := ZoneProgram.trace_probability _ (zoneProgram_valid p hp c hc t ht)
  have weightSum : Summable weight := Summable.of_nonneg_of_le
    (fun x => by unfold weight; split; exact prog.1 x; exact le_rfl)
    (fun x => by unfold weight; split; exact le_rfl; exact prog.1 x) prog.2.summable
  let packed (x : Σ v : Word A, (edge v).Trace) :=
    stationary p x.1*(if (edge x.1).traceWords x.2 = w then (edge x.1).traceWeight x.2 else 0)
  have termEq (x : g.Trace) : weight x = packed (E x) := by
    have wordEq : g.traceWords x = (edge (E x).1).traceWords (E x).2 := by
      funext j
      exact congrArg (List.filterMap (· j)) (rootRuns_columns p c t x)
    have massEq : g.traceWeight x = stationary p (E x).1*(edge (E x).1).traceWeight (E x).2 :=
      rootRuns_weight p c t x
    cases Classical.propDecidable ((edge (E x).1).traceWords (E x).2 = w) with
    | isFalse h => simp [weight,packed,wordEq,h]
    | isTrue h => simp [weight,packed,wordEq,h,massEq]
  have carried := E.symm.hasSum_iff.mpr weightSum.hasSum
  have normalized : HasSum packed (∑' x, weight x) := by
    have point (z : Σ v : Word A, (edge v).Trace) : weight (E.symm z) = packed z :=
      (termEq (E.symm z)).trans (congrArg packed (E.apply_symm_apply z))
    simpa only [Function.comp_def,point] using carried
  have cells (x : Word A) : HasSum (fun t : (edge x).Trace => packed ⟨x,t⟩)
      (stationary p x*(edge x).emittedLaw w) := by
    let f (t : (edge x).Trace) := if (edge x).traceWords t = w then (edge x).traceWeight t else 0
    have normalized := ZoneProgram.trace_probability _ (conditionalZoneProgram_valid p hp c hc t ht x)
    have summable : Summable f := Summable.of_nonneg_of_le
      (fun x => by unfold f; split; exact normalized.1 x; exact le_rfl)
      (fun x => by unfold f; split; exact le_rfl; exact normalized.1 x) normalized.2.summable
    exact summable.hasSum.mul_left (stationary p x)
  exact (normalized.sigma cells).tsum_eq.symm

private theorem sequence_program_projection {A X Y Z : Type} [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    {k : ℕ} (p q : ZoneProgram A k) (hp : p.Valid) (hq : q.Valid)
    (f : p.Trace → X) (g : q.Trace → Y) (h : X × Y → Z) :
    pushforward (fun r : (p.sequence q).Trace => h (f r.1,g r.2)) (p.sequence q).traceWeight =
      pushforward h (productLaw (pushforward f p.traceWeight) (pushforward g q.traceWeight)) := by
  let prior := productLaw p.traceWeight q.traceWeight
  let inputs (x : p.Trace × q.Trace) := (f x.1,g x.2)
  have pv := ZoneProgram.trace_probability p hp
  have qv := ZoneProgram.trace_probability q hq
  have composition := pushforward_comp_local inputs h prior (product_isProbability _ _ pv qv)
  have independent := pushforward_product_local f g p.traceWeight q.traceWeight pv qv
  exact composition.symm.trans (congrArg (pushforward h) independent)

private def appendFiberSplits {A : Type} (w : Word A) :
    {x : Word A × Word A // x.1 ++ x.2 = w} ≃ Fin (w.length+1) where
  toFun x := ⟨x.1.1.length,by
    have lengths := congrArg List.length x.2
    simp only [List.length_append] at lengths
    omega⟩
  invFun n := ⟨(w.take n,w.drop n),List.take_append_drop _ _⟩
  left_inv := by
    rintro ⟨⟨l,r⟩,eq⟩
    apply Subtype.ext
    apply Prod.ext
    · exact (congrArg (List.take l.length) eq).symm.trans List.take_left
    · exact (congrArg (List.drop l.length) eq).symm.trans List.drop_left
  right_inv := by
    intro n
    apply Fin.ext
    change (w.take (n:ℕ)).length = (n:ℕ)
    rw [List.length_take]
    have := n.isLt
    omega

private theorem appendLaw_splits {A : Type} [DecidableEq A] (P Q : Law (Word A)) (w : Word A) :
    appendLaw P Q w = ∑ n ∈ Finset.range (w.length+1), P (w.take n)*Q (w.drop n) := by
  unfold appendLaw
  rw [pushforward_fiber]
  let E := appendFiberSplits w
  have eq := E.symm.tsum_eq (fun x => productLaw P Q x.1)
  change (∑' n : Fin (w.length+1), P (w.take n)*Q (w.drop n)) = _ at eq
  rw [tsum_fintype] at eq
  exact eq.symm.trans (Fin.sum_univ_eq_sum_range (fun n => P (w.take n)*Q (w.drop n)) (w.length+1))

private def mortalsProgram {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (p : Parameters A) (s : ℝ) (body : A → ZoneProgram A k) (x : Word A) : ZoneProgram A k :=
  wordProgram (fun a => edgeMortalProgram p s a body) x

private def mortalsProgramLetters {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (p : Parameters A) (s : ℝ) (body : A → ZoneProgram A k) :
    (x : Word A) → (mortalsProgram p s body x).Trace → Word A
  | [], _ => []
  | a::x, t => mortalLetters p s a body t.1 ++ mortalsProgramLetters p s body x t.2

private theorem mortalsProgramLetters_law {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (p : Parameters A) (hp : p.Valid) (s : ℝ) (hs : 0 ≤ s)
    (body : A → ZoneProgram A k) (bodyV : ∀ a, (body a).Valid) (x : Word A) :
    pushforward (mortalsProgramLetters p s body x) (mortalsProgram p s body x).traceWeight =
      mortalConvolution p s x := by
  have M (a : A) := edgeMortalProgram_valid p hp s hs a body bodyV
  induction x with
  | nil =>
    funext y
    change (∑' _ : Unit, if ([] : Word A) = y then (1:ℝ) else 0) = _
    by_cases eq : y = []
    · simp [eq,tsum_fintype,mortalConvolution]
    · simp [eq,Ne.symm eq,mortalConvolution]
  | cons a x ih =>
    let L := edgeMortalProgram p s a body
    let R := mortalsProgram p s body x
    have rV : R.Valid := wordProgram_valid _ M x
    let addWord (u : Word A × Word A) := u.1 ++ u.2
    have conv := sequence_program_projection L R (M a) rV (mortalLetters p s a body)
      (mortalsProgramLetters p s body x) addWord
    refine conv.trans ?_
    rw [mortal_program_sourceLaw p hp s hs a body bodyV,ih]
    funext y
    exact appendLaw_splits _ _ y

private def edgeSourcesProgram {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (p : Parameters A) (s : ℝ) (body : A → ZoneProgram A k) (x : Word A) : ZoneProgram A k :=
  .sequence (edgeImmortalProgram p s body) (mortalsProgram p s body x)

private def edgeSourcesLetters {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (p : Parameters A) (s : ℝ) (body : A → ZoneProgram A k) (x : Word A)
    (t : (edgeSourcesProgram p s body x).Trace) : Word A :=
  loopLetters p (rho p*emptyBlock p s) body t.1 ++ mortalsProgramLetters p s body x t.2

private theorem edgeSourcesLetters_law {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (p : Parameters A) (hp : p.Valid) (s : ℝ) (hs : 0 ≤ s)
    (body : A → ZoneProgram A k) (bodyV : ∀ a, (body a).Valid) (x : Word A) :
    pushforward (edgeSourcesLetters p s body x) (edgeSourcesProgram p s body x).traceWeight = edge p s x := by
  let L := edgeImmortalProgram p s body
  let R := mortalsProgram p s body x
  have lV : L.Valid := edgeImmortalProgram_valid p hp s hs body bodyV
  have rV : R.Valid := wordProgram_valid _ (fun a => edgeMortalProgram_valid p hp s hs a body bodyV) x
  let addWord (u : Word A × Word A) := u.1 ++ u.2
  have conv := sequence_program_projection L R lV rV (loopLetters p (rho p*emptyBlock p s) body)
    (mortalsProgramLetters p s body x) addWord
  refine conv.trans ?_
  have left : pushforward (loopLetters p (rho p*emptyBlock p s) body : L.Trace → Word A) L.traceWeight =
    immortalBlock p s := immortal_program_sourceLaw p hp s hs body bodyV
  have right : pushforward (mortalsProgramLetters p s body x : R.Trace → Word A) R.traceWeight =
    mortalConvolution p s x := mortalsProgramLetters_law p hp s hs body bodyV x
  refine (congrArg (pushforward addWord) (congrArg₂
    (fun L R : Law (Word A) => productLaw L R) left right)).trans ?_
  funext y
  exact appendLaw_splits _ _ y

private def appendWordRuns {A : Type} {k : ℕ} (body : A → ZoneProgram A k) :
    (u v : Word A) → (wordProgram body u).Trace → (wordProgram body v).Trace →
      (wordProgram body (u++v)).Trace
  | [], _, _, r => r
  | _::us, v, l, r => (l.1,appendWordRuns body us v l.2 r)

private def splitWordRuns {A : Type} {k : ℕ} (body : A → ZoneProgram A k) :
    (u v : Word A) → (wordProgram body (u++v)).Trace →
      (wordProgram body u).Trace × (wordProgram body v).Trace
  | [], _, r => ((),r)
  | _::us, v, r => let m := splitWordRuns body us v r.2; ((r.1,m.1),m.2)

private def appendWordRunsEquiv {A : Type} {k : ℕ} (body : A → ZoneProgram A k) (u v : Word A) :
    ((wordProgram body u).Trace × (wordProgram body v).Trace) ≃ (wordProgram body (u++v)).Trace where
  toFun r := appendWordRuns body u v r.1 r.2
  invFun r := splitWordRuns body u v r
  left_inv := by
    rintro ⟨l,r⟩
    induction u with
    | nil =>
      change Unit at l
      cases l
      rfl
    | cons a u ih =>
      change (body a).Trace × (wordProgram body u).Trace at l
      obtain ⟨l,tail⟩ := l
      have e : splitWordRuns body u v (appendWordRuns body u v tail r) = (tail,r) := ih tail
      change (let m := splitWordRuns body u v (appendWordRuns body u v tail r); ((l,m.1),m.2)) = ((l,tail),r)
      rw [e]
  right_inv := by
    intro r
    induction u with
    | nil => rfl
    | cons a u ih =>
      change (body a).Trace × (wordProgram body (u++v)).Trace at r
      obtain ⟨l,r⟩ := r
      let m := splitWordRuns body u v r
      have e : appendWordRuns body u v m.1 m.2 = r := ih r
      change (l,appendWordRuns body u v m.1 m.2) = (l,r)
      rw [e]

private theorem appendWordRuns_weight {A : Type} {k : ℕ} (body : A → ZoneProgram A k) (u v : Word A)
    (l : (wordProgram body u).Trace) (r : (wordProgram body v).Trace) :
    (wordProgram body (u++v)).traceWeight (appendWordRuns body u v l r) =
      (wordProgram body u).traceWeight l*(wordProgram body v).traceWeight r := by
  induction u with
  | nil =>
    change (wordProgram body v).traceWeight r = 1*(wordProgram body v).traceWeight r
    rw [one_mul]
  | cons a u ih =>
    change (body a).Trace × (wordProgram body u).Trace at l
    obtain ⟨l,ls⟩ := l
    change (body a).traceWeight l*(wordProgram body (u++v)).traceWeight (appendWordRuns body u v ls r) =
      ((body a).traceWeight l*(wordProgram body u).traceWeight ls)*(wordProgram body v).traceWeight r
    rw [ih,mul_assoc]

private theorem appendWordRuns_columns {A : Type} {k : ℕ} (body : A → ZoneProgram A k) (u v : Word A)
    (l : (wordProgram body u).Trace) (r : (wordProgram body v).Trace) :
    (wordProgram body (u++v)).traceColumns (appendWordRuns body u v l r) =
      (wordProgram body u).traceColumns l ++ (wordProgram body v).traceColumns r := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    change (body a).Trace × (wordProgram body u).Trace at l
    obtain ⟨l,ls⟩ := l
    change (body a).traceColumns l ++ (wordProgram body (u++v)).traceColumns (appendWordRuns body u v ls r) =
      ((body a).traceColumns l ++ (wordProgram body u).traceColumns ls) ++ (wordProgram body v).traceColumns r
    rw [ih,List.append_assoc]

private structure SourceRuns {A : Type} {k : ℕ} (body : A → ZoneProgram A k)
    (P : ZoneProgram A k) (project : P.Trace → Word A) where
  Source : Type
  prior : Law Source
  probability : IsProbability prior
  spell : Source → Word A
  split : P.Trace ≃ Σ x : Source, (wordProgram body (spell x)).Trace
  spelling : ∀ t, project t = spell (split t).1
  weight : ∀ t, P.traceWeight t = prior (split t).1*(wordProgram body (spell (split t).1)).traceWeight (split t).2
  columns : ∀ t, P.traceColumns t = (wordProgram body (spell (split t).1)).traceColumns (split t).2

private def noSourceRuns {A : Type} {k : ℕ} (body : A → ZoneProgram A k) :
    SourceRuns body (.empty : ZoneProgram A k) (fun _ => []) where
  Source := Unit
  prior := fun _ => 1
  probability := ⟨fun _ => zero_le_one,by simpa using hasSum_fintype (fun _ : Unit => (1:ℝ))⟩
  spell := fun _ => []
  split :=
    { toFun := fun x => ⟨(),x⟩
      invFun := fun x => x.2
      left_inv := fun _ => rfl
      right_inv := by rintro ⟨⟨⟩,x⟩; rfl }
  spelling := fun _ => rfl
  weight := fun _ => by change (1:ℝ) = 1*1; norm_num
  columns := fun _ => rfl

private theorem groupRuns_spelling {A : Type} {k : ℕ} (body : A → ZoneProgram A k)
    (x : List (Σ a : A, (body a).Trace)) : (groupRuns body x).1 = x.map Sigma.fst := by
  induction x with
  | nil => rfl
  | cons a x ih => exact congrArg (a.1:: ·) ih

private def letterLoop_sourceRuns {A : Type} [Fintype A] {k : ℕ}
    (p : Parameters A) (hp : p.Valid) (b : ℝ) (hb : b ∈ Set.Ico (0:ℝ) 1)
    (body : A → ZoneProgram A k) : SourceRuns body (letterLoop p b body) (loopLetters p b body) where
  Source := Word A
  prior := loopTraceWeight b p.pi
  probability := loopTrace_probability b hb p.pi ⟨hp.2.2.1,hp.2.2.2.1 ▸ hasSum_fintype p.pi⟩
  spell := id
  split := letterLoopRunsEquiv p b body
  spelling := by
    intro t
    let E := finiteChoiceTraceEquiv p.pi body
    change List (chooseFinite p.pi body).Trace at t
    change t.map (chosenSymbol p.pi body) = (groupRuns body (t.map E)).1
    rw [groupRuns_spelling,List.map_map]
    rfl
  weight := letterLoopRuns_weight p b body
  columns := letterLoopRuns_columns p b body

private def sourceSequenceEquiv {A X Y : Type} {k : ℕ} (body : A → ZoneProgram A k)
    (P Q : ZoneProgram A k) (left : X → Word A) (right : Y → Word A)
    (E : P.Trace ≃ Σ x : X, (wordProgram body (left x)).Trace)
    (F : Q.Trace ≃ Σ y : Y, (wordProgram body (right y)).Trace) :
    (P.sequence Q).Trace ≃ Σ z : X × Y, (wordProgram body (left z.1 ++ right z.2)).Trace where
  toFun t :=
    let l := E t.1
    let r := F t.2
    ⟨(l.1,r.1),appendWordRuns body (left l.1) (right r.1) l.2 r.2⟩
  invFun t :=
    let parts := splitWordRuns body (left t.1.1) (right t.1.2) t.2
    (E.symm ⟨t.1.1,parts.1⟩,F.symm ⟨t.1.2,parts.2⟩)
  left_inv := by
    intro t
    change P.Trace × Q.Trace at t
    let l := E t.1
    let r := F t.2
    have split : splitWordRuns body (left l.1) (right r.1)
        (appendWordRuns body (left l.1) (right r.1) l.2 r.2) = (l.2,r.2) :=
      (appendWordRunsEquiv body (left l.1) (right r.1)).left_inv (l.2,r.2)
    change (E.symm ⟨l.1,(splitWordRuns body (left l.1) (right r.1)
          (appendWordRuns body (left l.1) (right r.1) l.2 r.2)).1⟩,
        F.symm ⟨r.1,(splitWordRuns body (left l.1) (right r.1)
          (appendWordRuns body (left l.1) (right r.1) l.2 r.2)).2⟩) = t
    rw [split]
    exact Prod.ext (E.symm_apply_apply _) (F.symm_apply_apply _)
  right_inv := by
    rintro ⟨⟨l,r⟩,t⟩
    let parts := splitWordRuns body (left l) (right r) t
    have provedL := E.apply_symm_apply ⟨l,parts.1⟩
    have provedR := F.apply_symm_apply ⟨r,parts.2⟩
    have all : appendWordRuns body (left l) (right r) parts.1 parts.2 = t :=
      (appendWordRunsEquiv body (left l) (right r)).right_inv t
    change (let x := E (E.symm ⟨l,parts.1⟩); let y := F (F.symm ⟨r,parts.2⟩)
       ⟨(x.1,y.1),appendWordRuns body (left x.1) (right y.1) x.2 y.2⟩ :
      Σ z : X × Y, (wordProgram body (left z.1 ++ right z.2)).Trace) = _
    rw [provedL,provedR]
    exact congrArg (fun trace => (⟨(l,r),trace⟩ : Σ z : X × Y, (wordProgram body (left z.1 ++ right z.2)).Trace)) all

private def sequenceSourceRuns {A : Type} {k : ℕ} (body : A → ZoneProgram A k)
    (P Q : ZoneProgram A k) (left : P.Trace → Word A) (right : Q.Trace → Word A)
    (SP : SourceRuns body P left) (SQ : SourceRuns body Q right) :
    SourceRuns body (P.sequence Q) (fun t => left t.1 ++ right t.2) where
  Source := SP.Source × SQ.Source
  prior := productLaw SP.prior SQ.prior
  probability := product_isProbability _ _ SP.probability SQ.probability
  spell := fun r => SP.spell r.1 ++ SQ.spell r.2
  split := sourceSequenceEquiv body P Q SP.spell SQ.spell SP.split SQ.split
  spelling := by
    intro tr
    exact congrArg₂ List.append (SP.spelling tr.1) (SQ.spelling tr.2)
  weight := by
    intro tr
    change P.Trace × Q.Trace at tr
    let l := SP.split tr.1
    let r := SQ.split tr.2
    change P.traceWeight tr.1*Q.traceWeight tr.2 = (SP.prior l.1*SQ.prior r.1)*
      (wordProgram body (SP.spell l.1 ++ SQ.spell r.1)).traceWeight
        (appendWordRuns body (SP.spell l.1) (SQ.spell r.1) l.2 r.2)
    rw [SP.weight tr.1,SQ.weight tr.2,appendWordRuns_weight]
    ring
  columns := by
    intro tr
    change P.Trace × Q.Trace at tr
    let l := SP.split tr.1
    let r := SQ.split tr.2
    change P.traceColumns tr.1 ++ Q.traceColumns tr.2 =
      (wordProgram body (SP.spell l.1 ++ SQ.spell r.1)).traceColumns
        (appendWordRuns body (SP.spell l.1) (SQ.spell r.1) l.2 r.2)
    rw [SP.columns tr.1,SQ.columns tr.2,appendWordRuns_columns]

private def mortalRunsEquiv {A : Type} [Fintype A] {k : ℕ} (p : Parameters A) (s : ℝ)
    (body : A → ZoneProgram A k) :
    (Σ b : Option A, (mortalContinuation p s body b).Trace) ≃ Σ w : Word A, (wordProgram body w).Trace where
  toFun
    | ⟨none,t⟩ => ⟨[],t⟩
    | ⟨some b,t⟩ =>
      let E := letterLoopRunsEquiv p (rho p*emptyBlock p s) body
      let tail := E t.2
      ⟨b::tail.1,(t.1,tail.2)⟩
  invFun
    | ⟨[],t⟩ => ⟨none,t⟩
    | ⟨b::rest,t⟩ =>
      let E := letterLoopRunsEquiv p (rho p*emptyBlock p s) body
      ⟨some b,(t.1,E.symm ⟨rest,t.2⟩)⟩
  left_inv := by
    rintro ⟨(_ | b),t⟩
    · rfl
    · let E := letterLoopRunsEquiv p (rho p*emptyBlock p s) body
      change (body b).Trace × (letterLoop p (rho p*emptyBlock p s) body).Trace at t
      change (⟨some b,(t.1,E.symm ⟨(E t.2).1,(E t.2).2⟩)⟩ : Σ b : Option A, (mortalContinuation p s body b).Trace) = ⟨some b,t⟩
      rw [show (⟨(E t.2).1,(E t.2).2⟩ : Σ w : Word A, (wordProgram body w).Trace) = E t.2 from rfl,
        Equiv.symm_apply_apply]
      rfl
  right_inv := by
    rintro ⟨w,t⟩
    cases w with
    | nil => rfl
    | cons b rest =>
      let E := letterLoopRunsEquiv p (rho p*emptyBlock p s) body
      change (body b).Trace × (wordProgram body rest).Trace at t
      let z := E (E.symm ⟨rest,t.2⟩)
      have select : z = ⟨rest,t.2⟩ := E.apply_symm_apply _
      change (⟨b::z.1,(t.1,z.2)⟩ : Σ w : Word A, (wordProgram body w).Trace) = ⟨b::rest,t⟩
      rw [select]

private def mortalSourceRuns {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (p : Parameters A) (hp : p.Valid) (s : ℝ) (hs : 0 ≤ s) (a : A)
    (body : A → ZoneProgram A k) : SourceRuns body (edgeMortalProgram p s a body) (mortalLetters p s a body) where
  Source := Word A
  prior := mortalBlock p s a
  probability := by
    refine ⟨mortalBlock_nonneg p hp s hs a,?_⟩
    have h := mortal_word_pgf p hp s 1 hs (by norm_num) a
    simp only [one_pow,mul_one] at h
    rw [div_self (sub_pos.mpr (beta_range p hp s hs).2).ne'] at h
    convert h using 1
    ring
  spell := id
  split := by
    let E := Fintype.equivFin (Option A)
    let X (b : Option A) := (mortalContinuation p s body b).Trace
    change (Σ j : Fin (Fintype.card (Option A)), X (E.symm j)) ≃ Σ w : Word A, (wordProgram body w).Trace
    exact (Equiv.sigmaCongrLeft (β:=X) E.symm).trans (mortalRunsEquiv p s body)
  spelling := by
    intro tr
    let E := Fintype.equivFin (Option A)
    change (Σ j : Fin (Fintype.card (Option A)), (mortalContinuation p s body (E.symm j)).Trace) at tr
    let z : Σ b : Option A, (mortalContinuation p s body b).Trace := ⟨E.symm tr.1,tr.2⟩
    change mortalContinuationLetters p s body z.1 z.2 = (mortalRunsEquiv p s body z).1
    rcases z with ⟨(_ | b),t⟩
    · rfl
    · have h := (letterLoop_sourceRuns p hp _ (beta_range p hp s hs) body).spelling t.2
      exact congrArg (b:: ·) h
  weight := by
    intro tr
    let E := Fintype.equivFin (Option A)
    change (Σ j : Fin (Fintype.card (Option A)), (mortalContinuation p s body (E.symm j)).Trace) at tr
    let x : Σ b : Option A, (mortalContinuation p s body b).Trace := ⟨E.symm tr.1,tr.2⟩
    let z := mortalRunsEquiv p s body x
    change firstDescendant p s a x.1*(mortalContinuation p s body x.1).traceWeight x.2 =
      mortalBlock p s a z.1*(wordProgram body z.1).traceWeight z.2
    dsimp only [z]
    rcases x with ⟨(_ | b),t⟩
    · rfl
    · let group := letterLoopRunsEquiv p (rho p*emptyBlock p s) body t.2
      have weight := letterLoopRuns_weight p (rho p*emptyBlock p s) body t.2
      change firstDescendant p s a (some b)*((body b).traceWeight t.1 *
          (letterLoop p (rho p*emptyBlock p s) body).traceWeight t.2) =
        mortalBlock p s a (b::group.1)*((body b).traceWeight t.1*(wordProgram body group.1).traceWeight group.2)
      have m : mortalBlock p s a (b::group.1) = firstDescendant p s a (some b)*
          loopTraceWeight (rho p*emptyBlock p s) p.pi group.1 := by
        unfold mortalBlock firstDescendant loopTraceWeight letterMass
        ring
      have factor : (letterLoop p (rho p*emptyBlock p s) body).traceWeight t.2 =
          loopTraceWeight (rho p*emptyBlock p s) p.pi group.1*(wordProgram body group.1).traceWeight group.2 := weight
      rw [m,factor]
      ring
  columns := by
    intro tr
    let E := Fintype.equivFin (Option A)
    change (Σ j : Fin (Fintype.card (Option A)), (mortalContinuation p s body (E.symm j)).Trace) at tr
    let x : Σ b : Option A, (mortalContinuation p s body b).Trace := ⟨E.symm tr.1,tr.2⟩
    change (mortalContinuation p s body x.1).traceColumns x.2 =
      (wordProgram body (mortalRunsEquiv p s body x).1).traceColumns (mortalRunsEquiv p s body x).2
    rcases x with ⟨(_ | b),t⟩
    · rfl
    · exact congrArg ((body b).traceColumns t.1 ++ ·)
        (letterLoopRuns_columns p (rho p*emptyBlock p s) body t.2)

private def mortalsSourceRuns {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (p : Parameters A) (hp : p.Valid) (s : ℝ) (hs : 0 ≤ s) (body : A → ZoneProgram A k) :
    (x : Word A) → SourceRuns body (mortalsProgram p s body x) (mortalsProgramLetters p s body x)
  | [] => noSourceRuns body
  | a::x => sequenceSourceRuns body _ _ _ _ (mortalSourceRuns p hp s hs a body) (mortalsSourceRuns p hp s hs body x)

private def edgeSourceRuns {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (p : Parameters A) (hp : p.Valid) (s : ℝ) (hs : 0 ≤ s) (body : A → ZoneProgram A k) (x : Word A) :
    SourceRuns body (edgeSourcesProgram p s body x) (edgeSourcesLetters p s body x) :=
  sequenceSourceRuns body _ _ _ _ (letterLoop_sourceRuns p hp _ (beta_range p hp s hs) body)
    (mortalsSourceRuns p hp s hs body x)

private def prefixSourceSplit {A : Type} {k : ℕ} (body : A → ZoneProgram A k)
    (I P : ZoneProgram A k) (project : P.Trace → Word A) (S : SourceRuns body P project) :
    (I.sequence P).Trace ≃ Σ x : S.Source, (I.sequence (wordProgram body (S.spell x))).Trace where
  toFun t := let r := S.split t.2; ⟨r.1,(t.1,r.2)⟩
  invFun x := (x.2.1,S.split.symm ⟨x.1,x.2.2⟩)
  left_inv := by
    intro t
    change I.Trace × P.Trace at t
    change (t.1,S.split.symm ⟨(S.split t.2).1,(S.split t.2).2⟩) = _
    exact Prod.ext rfl (S.split.symm_apply_apply t.2)
  right_inv := by
    rintro ⟨src,t⟩
    change I.Trace × (wordProgram body (S.spell src)).Trace at t
    let r := S.split (S.split.symm ⟨src,t.2⟩)
    have eq : r = ⟨src,t.2⟩ := S.split.apply_symm_apply _
    change (⟨r.1,(t.1,r.2)⟩ : Σ x : S.Source, (I.sequence (wordProgram body (S.spell x))).Trace) = _
    rw [eq]

private theorem sourceRuns_expectation {A : Type} {k : ℕ} (body : A → ZoneProgram A k)
    (I P : ZoneProgram A k) (IV : I.Valid) (PV : P.Valid) (bodyV : ∀ a, (body a).Valid)
    (project : P.Trace → Word A) (S : SourceRuns body P project)
    (test : Word A → LeafWords A k → ℝ) (testV : ∀ x w, test x w ∈ Set.Icc (0:ℝ) 1) :
    (∑' r : (I.sequence P).Trace, (I.sequence P).traceWeight r*
      test (project r.2) ((I.sequence P).traceWords r)) =
    ∑' s : S.Source, S.prior s *
      (∑' r : (I.sequence (wordProgram body (S.spell s))).Trace,
        (I.sequence (wordProgram body (S.spell s))).traceWeight r*
          test (S.spell s) ((I.sequence (wordProgram body (S.spell s))).traceWords r)) := by
  let E := prefixSourceSplit body I P project S
  let In := I.sequence P
  let Out (s : S.Source) := I.sequence (wordProgram body (S.spell s))
  let value (r : In.Trace) := In.traceWeight r*test (project r.2) (In.traceWords r)
  let value' (r : Σ s : S.Source, (Out s).Trace) :=
    S.prior r.1*((Out r.1).traceWeight r.2*test (S.spell r.1) ((Out r.1).traceWords r.2))
  have eq (r : In.Trace) : value r = value' (E r) := by
    change I.Trace × P.Trace at r
    let x := S.split r.2
    have word : In.traceWords r = (Out x.1).traceWords (r.1,x.2) := by
      funext i
      have cols : In.traceColumns r = (Out x.1).traceColumns (r.1,x.2) := by
        change I.traceColumns r.1 ++ P.traceColumns r.2 =
          I.traceColumns r.1 ++ (wordProgram body (S.spell x.1)).traceColumns x.2
        exact congrArg (I.traceColumns r.1 ++ ·) (S.columns r.2)
      exact congrArg (List.filterMap (· i)) cols
    have letters : project r.2 = S.spell x.1 := S.spelling r.2
    have mass : In.traceWeight r = S.prior x.1*(Out x.1).traceWeight (r.1,x.2) := by
      change I.traceWeight r.1*P.traceWeight r.2 = S.prior x.1*(I.traceWeight r.1*
        (wordProgram body (S.spell x.1)).traceWeight x.2)
      rw [S.weight r.2]
      ring
    change In.traceWeight r*test (project r.2) (In.traceWords r) =
      S.prior x.1*((Out x.1).traceWeight (r.1,x.2)*test (S.spell x.1) ((Out x.1).traceWords (r.1,x.2)))
    rw [word,letters,mass,mul_assoc]
  have IN : IsProbability In.traceWeight := ZoneProgram.trace_probability In ⟨IV,PV⟩
  have observed : Summable value := bounded_weight_summable In.traceWeight _ IN (fun r => testV _ _)
  have transported := E.symm.hasSum_iff.mpr observed.hasSum
  have packed : HasSum value' (∑' r, value r) := by
    have point (r : Σ s : S.Source, (Out s).Trace) : value (E.symm r) = value' r :=
      (eq (E.symm r)).trans (congrArg value' (E.apply_symm_apply r))
    simpa only [Function.comp_def,point] using transported
  have cells (s : S.Source) : HasSum (fun r : (Out s).Trace => value' ⟨s,r⟩)
      (S.prior s*(∑' r : (Out s).Trace,
        (Out s).traceWeight r*test (S.spell s) ((Out s).traceWords r))) := by
    have law : IsProbability (Out s).traceWeight := ZoneProgram.trace_probability _
      ⟨IV,wordProgram_valid body bodyV (S.spell s)⟩
    exact (bounded_weight_summable _ _ law (fun _ => testV _ _)).hasSum.mul_left (S.prior s)
  exact (packed.sigma cells).tsum_eq.symm

private theorem sourceRuns_projectLaw {A : Type} [DecidableEq A] {k : ℕ}
    (body : A → ZoneProgram A k) (P : ZoneProgram A k) (PV : P.Valid) (bodyV : ∀ a, (body a).Valid)
    (project : P.Trace → Word A) (S : SourceRuns body P project) :
    pushforward S.spell S.prior = pushforward project P.traceWeight := by
  funext w
  let I : ZoneProgram A k := .empty
  let test (u : Word A) (_ : LeafWords A k) := eventScore (· = w) u
  have exactness := sourceRuns_expectation body I P True.intro PV bodyV project S test
    (fun u _ => eventScore_unit _ u)
  have left : (∑' r : (I.sequence P).Trace, (I.sequence P).traceWeight r*
      test (project r.2) ((I.sequence P).traceWords r)) =
      pushforward project P.traceWeight w := by
    have pushed := product_expected_snd I.traceWeight P.traceWeight
      (ZoneProgram.trace_probability I True.intro) (ZoneProgram.trace_probability P PV)
      (fun x => eventScore (· = w) (project x)) (fun _ => eventScore_unit _ _)
    have rhs (x : P.Trace) : P.traceWeight x*eventScore (· = w) (project x) =
        if project x = w then P.traceWeight x else 0 := by
      by_cases eq : project x = w <;> simp [eventScore,eq]
    simp_rw [rhs] at pushed
    exact pushed
  have cells (s : S.Source) : (∑' r : (I.sequence (wordProgram body (S.spell s))).Trace,
      (I.sequence (wordProgram body (S.spell s))).traceWeight r*
        test (S.spell s) ((I.sequence (wordProgram body (S.spell s))).traceWords r)) =
      eventScore (· = w) (S.spell s) := by
    have total := (ZoneProgram.trace_probability (I.sequence (wordProgram body (S.spell s)))
      ⟨True.intro,wordProgram_valid body bodyV _⟩).2
    change (∑' r, (I.sequence (wordProgram body (S.spell s))).traceWeight r * eventScore (· = w) (S.spell s)) = _
    rw [tsum_mul_right,total.tsum_eq,one_mul]
  have right (s : S.Source) : S.prior s*eventScore (· = w) (S.spell s) =
      if S.spell s = w then S.prior s else 0 := by
    by_cases eq : S.spell s = w <;> simp [eventScore,eq]
  simp_rw [cells,right] at exactness
  exact (left.symm.trans exactness).symm

private theorem sourceRuns_prefixEmitted {A : Type} [DecidableEq A] {k : ℕ}
    (body : A → ZoneProgram A k) (I P : ZoneProgram A k) (IV : I.Valid) (PV : P.Valid)
    (bodyV : ∀ a, (body a).Valid) (project : P.Trace → Word A) (S : SourceRuns body P project)
    (w : LeafWords A k) : (I.sequence P).emittedLaw w =
      ∑' y, pushforward project P.traceWeight y * (I.sequence (wordProgram body y)).emittedLaw w := by
  let H (y : Word A) := (I.sequence (wordProgram body y)).emittedLaw w
  let test (_ : Word A) (v : LeafWords A k) := eventScore (· = w) v
  have Hunit (y : Word A) : H y ∈ Set.Icc (0:ℝ) 1 := by
    have law := pushforward_probability (I.sequence (wordProgram body y)).traceWords _ (ZoneProgram.trace_probability (I.sequence (wordProgram body y))
      ⟨IV,wordProgram_valid body bodyV _⟩)
    exact ⟨law.1 w,probability_le_one law w⟩
  have fromExpectation := sourceRuns_expectation body I P IV PV bodyV project S test (fun _ _ => eventScore_unit _ _)
  have point (T : ZoneProgram A k) (x : T.Trace) : T.traceWeight x * eventScore (· = w) (T.traceWords x) =
      if T.traceWords x = w then T.traceWeight x else 0 := by
    by_cases eq : T.traceWords x = w <;> simp [eventScore,eq]
  change (∑' x, (I.sequence P).traceWeight x*eventScore (· = w) ((I.sequence P).traceWords x)) =
    ∑' s, S.prior s*(∑' x, (I.sequence (wordProgram body (S.spell s))).traceWeight x*
      eventScore (· = w) ((I.sequence (wordProgram body (S.spell s))).traceWords x)) at fromExpectation
  simp_rw [point] at fromExpectation
  have carried := (pushforward_expectation S.spell S.prior H S.probability.2.summable S.probability.1 Hunit).tsum_eq
  rw [sourceRuns_projectLaw body P PV bodyV project S] at carried
  exact fromExpectation.trans carried.symm

private theorem emittedLaw_reindex {A : Type} [DecidableEq A] {k : ℕ} (P Q : ZoneProgram A k)
    (E : P.Trace ≃ Q.Trace) (mass : ∀ x, P.traceWeight x = Q.traceWeight (E x))
    (words : ∀ x, P.traceWords x = Q.traceWords (E x)) : P.emittedLaw = Q.emittedLaw := by
  funext w
  unfold ZoneProgram.emittedLaw pushforward
  let term (x : Q.Trace) := if Q.traceWords x = w then Q.traceWeight x else 0
  have switch (x : P.Trace) : (if P.traceWords x = w then P.traceWeight x else 0) = term (E x) := by
    simp [term,words x,mass x]
  simp_rw [switch]
  exact E.tsum_eq term

private theorem emittedLaw_sequence {A : Type} [DecidableEq A] {k : ℕ} (P Q : ZoneProgram A k)
    (hp : P.Valid) (hq : Q.Valid) : (P.sequence Q).emittedLaw =
      pushforward (fun xy : LeafWords A k × LeafWords A k => fun i => xy.1 i ++ xy.2 i)
        (productLaw P.emittedLaw Q.emittedLaw) := by
  let add (xy : LeafWords A k × LeafWords A k) := fun i => xy.1 i ++ xy.2 i
  have eq := sequence_program_projection P Q hp hq P.traceWords Q.traceWords add
  have point (x : (P.sequence Q).Trace) : (P.sequence Q).traceWords x = add (P.traceWords x.1,Q.traceWords x.2) := by
    funext i
    exact traceWords_sequence _ _ _ _
  exact (congrArg (fun f => pushforward f (P.sequence Q).traceWeight) (funext point)).trans eq

private theorem wordProgram_support {A : Type} {k : ℕ} (body : A → ZoneProgram A k) (s : Set (Fin k))
    (hp : ∀ a, (body a).SupportOn s) (w : Word A) : (wordProgram body w).SupportOn s := by
  induction w with
  | nil => trivial
  | cons a w ih => exact ⟨hp a,ih⟩

private theorem interleaveProgram_emitted {A : Type} [DecidableEq A] {k : ℕ}
    (P Q : ZoneProgram A k) (L R : A → ZoneProgram A k) (u v : Set (Fin k)) (disj : Disjoint u v)
    (hQ : Q.SupportOn v) (hL : ∀ a, (L a).SupportOn u) (hR : ∀ a, (R a).SupportOn v)
    (w : Word A) :
    ((P.sequence Q).sequence (wordProgram (fun a => (L a).sequence (R a)) w)).emittedLaw =
      ((P.sequence (wordProgram L w)).sequence (Q.sequence (wordProgram R w))).emittedLaw := by
  let U := wordProgram L w
  let V := wordProgram R w
  let W := wordProgram (fun a => (L a).sequence (R a)) w
  let F := branchRunsEquiv L R w
  let E : ((P.sequence U).sequence (Q.sequence V)).Trace ≃ ((P.sequence Q).sequence W).Trace :=
    { toFun := fun x => ((x.1.1,x.2.1),F (x.1.2,x.2.2))
      invFun := fun x => ((x.1.1,(F.symm x.2).1),(x.1.2,(F.symm x.2).2))
      left_inv := by
        rintro ⟨⟨p,u⟩,⟨q,v⟩⟩
        change ((p,(F.symm (F (u,v))).1),(q,(F.symm (F (u,v))).2)) = ((p,u),(q,v))
        rw [Equiv.symm_apply_apply]
      right_inv := by
        rintro ⟨⟨p,q⟩,w⟩
        change ((p,q),F ⟨(F.symm w).1,(F.symm w).2⟩) = ((p,q),w)
        rw [show ((F.symm w).1,(F.symm w).2) = F.symm w from rfl,Equiv.apply_symm_apply] }
  symm
  apply emittedLaw_reindex _ _ E
  · intro x
    change (P.Trace × U.Trace) × (Q.Trace × V.Trace) at x
    change (P.traceWeight x.1.1 * U.traceWeight x.1.2)*(Q.traceWeight x.2.1*V.traceWeight x.2.2) =
      (P.traceWeight x.1.1*Q.traceWeight x.2.1)*W.traceWeight (zipBranchRuns L R w x.1.2 x.2.2)
    rw [zipBranchRuns_weight]
    ring
  · intro x
    change (P.Trace × U.Trace) × (Q.Trace × V.Trace) at x
    funext i
    have zipped := zippedBranchWords L R u v hL hR disj w x.1.2 x.2.2 i
    change ((P.sequence U).sequence (Q.sequence V)).traceWords x i =
      ((P.sequence Q).sequence W).traceWords ((x.1.1,x.2.1),zipBranchRuns L R w x.1.2 x.2.2) i
    have leftWords := (traceWords_sequence (P.sequence U) (Q.sequence V) x i).trans
      (congrArg₂ List.append (traceWords_sequence P U x.1 i) (traceWords_sequence Q V x.2 i))
    have rightWords := (traceWords_sequence (P.sequence Q) W
      ((x.1.1,x.2.1),zipBranchRuns L R w x.1.2 x.2.2) i).trans
      (congrArg₂ List.append (traceWords_sequence P Q (x.1.1,x.2.1) i) zipped)
    refine leftWords.trans (Eq.trans ?_ rightWords.symm)
    by_cases hu : i ∈ u
    · have hv : i ∉ v := fun hv => (Set.disjoint_left.mp disj) hu hv
      rw [traceWords_absent Q v hQ i hv,traceWords_absent V v (wordProgram_support R v hR w) i hv]
      simp [U]
    · rw [traceWords_absent U u (wordProgram_support L u hL w) i hu]
      simp [V]

private theorem supportOn_mono {A : Type} {k : ℕ} (p : ZoneProgram A k) (s t : Set (Fin k))
    (h : s ⊆ t) (hp : p.SupportOn s) : p.SupportOn t := by
  induction p with
  | empty => trivial
  | emit c => exact fun i hi => hp i (fun si => hi (h si))
  | sequence P Q ihp ihq => exact ⟨ihp hp.1,ihq hp.2⟩
  | choose n w p ih => exact fun j => ih j (hp j)
  | geometric b p ih => exact ih hp

private theorem immortalProgram_support {A : Type} [Fintype A] {k : ℕ} (p : Parameters A) (s : ℝ)
    (body : A → ZoneProgram A k) (J : Set (Fin k)) (bodyS : ∀ a, (body a).SupportOn J) :
    (edgeImmortalProgram p s body).SupportOn J := fun j => bodyS _

private theorem mortalProgram_support {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (p : Parameters A) (s : ℝ) (a : A) (body : A → ZoneProgram A k)
    (J : Set (Fin k)) (bodyS : ∀ a, (body a).SupportOn J) :
    (edgeMortalProgram p s a body).SupportOn J := by
  let E := Fintype.equivFin (Option A)
  change ∀ j, (mortalContinuation p s body (E.symm j)).SupportOn J
  intro j
  cases E.symm j with
  | none => trivial
  | some x => exact ⟨bodyS x,immortalProgram_support p s body J bodyS⟩

private theorem descendProgram_support {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (p : Parameters A) (clock : ℝ) (t : Tree k) :
    ∀ a, (descendProgram p clock t a).SupportOn {i | i ∈ t.labels} := by
  induction t with
  | leaf j =>
    intro a
    change ∀ i, i ∉ {x : Fin k | x ∈ (Tree.leaf j).labels} → (if i=j then some a else none) = none
    intro i hi
    have no : i ≠ j := fun eq => hi (by simp [eq,Tree.labels])
    simp [no]
  | branch sl l sr r ihl ihr =>
    let ul : Set (Fin k) := {i | i ∈ l.labels}
    let ur : Set (Fin k) := {i | i ∈ r.labels}
    let u : Set (Fin k) := {i | i ∈ (Tree.branch sl l sr r).labels}
    have ll : ul ⊆ u := fun i h => List.mem_append_left _ h
    have rr : ur ⊆ u := fun i h => List.mem_append_right _ h
    intro a
    exact ⟨supportOn_mono _ ul u ll (mortalProgram_support p _ a _ ul ihl),
      supportOn_mono _ ur u rr (mortalProgram_support p _ a _ ur ihr)⟩

private theorem initializeProgram_support {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (p : Parameters A) (clock : ℝ) (t : Tree k) :
    (initializeProgram p clock t).SupportOn {i | i ∈ t.labels} := by
  induction t with
  | leaf _ => trivial
  | branch sl l sr r ihl ihr =>
    let ul : Set (Fin k) := {i | i ∈ l.labels}
    let ur : Set (Fin k) := {i | i ∈ r.labels}
    let u : Set (Fin k) := {i | i ∈ (Tree.branch sl l sr r).labels}
    have ll : ul ⊆ u := fun i h => List.mem_append_left _ h
    have rr : ur ⊆ u := fun i h => List.mem_append_right _ h
    exact ⟨⟨supportOn_mono _ ul u ll ihl,
      supportOn_mono _ ul u ll (immortalProgram_support p _ _ ul (descendProgram_support p clock l))⟩,
      ⟨supportOn_mono _ ur u rr ihr,
      supportOn_mono _ ur u rr (immortalProgram_support p _ _ ur (descendProgram_support p clock r))⟩⟩

private def wordSupported {A : Type} {k : ℕ} (s : Set (Fin k)) (w : LeafWords A k) : Prop :=
  ∀ i ∉ s, w i = []

private def restrictWords {A : Type} {k : ℕ} (s : Set (Fin k)) (w : LeafWords A k) : LeafWords A k :=
  fun i => if i ∈ s then w i else []

private theorem restrictWords_supported {A : Type} {k : ℕ} (s : Set (Fin k)) (w : LeafWords A k) :
    wordSupported s (restrictWords s w) := fun i absent => ite_eq_right absent

private theorem emittedLaw_supported {A : Type} [DecidableEq A] {k : ℕ} (P : ZoneProgram A k)
    (s : Set (Fin k)) (hP : P.SupportOn s) (w : LeafWords A k) (hw : ¬wordSupported s w) :
    P.emittedLaw w = 0 := by
  unfold ZoneProgram.emittedLaw pushforward
  have no (x : P.Trace) : P.traceWords x ≠ w := by
    intro eq
    apply hw
    intro i absent
    exact (congrFun eq i).symm.trans (traceWords_absent P s hP i absent x)
  simp [no]

private theorem independentDisjointWords {A : Type} [DecidableEq A] {k : ℕ}
    (L R : Law (LeafWords A k)) (s t : Set (Fin k)) (disj : Disjoint s t)
    (ls : ∀ w, ¬wordSupported s w → L w = 0) (rs : ∀ w, ¬wordSupported t w → R w = 0)
    (w : LeafWords A k) :
    pushforward (fun x : LeafWords A k × LeafWords A k => fun i => x.1 i ++ x.2 i) (productLaw L R) w =
      if wordSupported (s∪t) w then L (restrictWords s w)*R (restrictWords t w) else 0 := by
  let F (x : LeafWords A k × LeafWords A k) := fun i => x.1 i ++ x.2 i
  let term (x : LeafWords A k × LeafWords A k) := if F x = w then productLaw L R x else 0
  have forced (x : LeafWords A k × LeafWords A k) (hn : term x ≠ 0) :
      wordSupported (s∪t) w ∧ x = (restrictWords s w,restrictWords t w) := by
    have l : wordSupported s x.1 := by
      by_contra absent
      exact hn (by simp [term,productLaw,ls _ absent])
    have r : wordSupported t x.2 := by
      by_contra absent
      exact hn (by simp [term,productLaw,rs _ absent])
    have joined : F x = w := by
      by_contra no
      exact hn (ite_eq_right no)
    constructor
    · intro i absent
      have a : i ∉ s := fun h => absent (Or.inl h)
      have b : i ∉ t := fun h => absent (Or.inr h)
      have q := congrFun joined i
      change x.1 i ++ x.2 i = w i at q
      simpa only [l i a,r i b,List.nil_append] using q.symm
    · apply Prod.ext <;> funext i
      · by_cases a : i ∈ s
        · have b : i ∉ t := fun b => (Set.disjoint_left.mp disj) a b
          have q := congrFun joined i
          change x.1 i ++ x.2 i = w i at q
          simpa only [restrictWords,ite_eq_left a,r i b,List.append_nil] using q
        · simp [restrictWords,a,l i a]
      · by_cases b : i ∈ t
        · have a : i ∉ s := fun a => (Set.disjoint_left.mp disj) a b
          have q := congrFun joined i
          change x.1 i ++ x.2 i = w i at q
          simpa only [restrictWords,ite_eq_left b,l i a,List.nil_append] using q
        · simp [restrictWords,b,r i b]
  change (∑' x, term x) = _
  by_cases yes : wordSupported (s∪t) w
  · have atSingle : F (restrictWords s w,restrictWords t w) = w := by
      funext i
      by_cases a : i ∈ s
      · have b : i ∉ t := fun b => (Set.disjoint_left.mp disj) a b
        simp [F,restrictWords,a,b]
      · by_cases b : i ∈ t
        · simp [F,restrictWords,a,b]
        · have empty := yes i (fun e => e.elim a b)
          simp [F,restrictWords,a,b,empty]
    rw [ite_eq_left yes,tsum_eq_single (restrictWords s w,restrictWords t w)]
    · exact ite_eq_left atSingle
    · intro x ne
      contrapose! ne
      exact (forced x ne).2
  · rw [ite_eq_right yes]
    have zero (x) : term x = 0 := Classical.byContradiction (fun hn => yes (forced x hn).1)
    simp [zero]

private def childEdgeProgram {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (p : Parameters A) (clock s : ℝ) (t : Tree k) (x : Word A) : ZoneProgram A k :=
  .sequence (initializeProgram p clock t) (edgeSourcesProgram p (clock*s) (descendProgram p clock t) x)

private theorem childEdgeProgram_valid {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (p : Parameters A) (hp : p.Valid) (clock s : ℝ) (hc : 0 ≤ clock) (hs : 0 ≤ s)
    (t : Tree k) (ht : t.positiveTimes) (x : Word A) : (childEdgeProgram p clock s t x).Valid := by
  have body := descendProgram_valid p hp clock hc t ht
  have edgeTime := mul_nonneg hc hs
  exact ⟨initializeProgram_valid p hp clock hc t ht,
    ⟨edgeImmortalProgram_valid p hp _ edgeTime _ body,
      wordProgram_valid _ (fun a => edgeMortalProgram_valid p hp _ edgeTime a _ body) x⟩⟩

private theorem childEdgeProgram_support {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (p : Parameters A) (clock s : ℝ) (t : Tree k) (x : Word A) :
    (childEdgeProgram p clock s t x).SupportOn {i | i ∈ t.labels} :=
  ⟨initializeProgram_support p clock t,
    ⟨immortalProgram_support p _ _ _ (descendProgram_support p clock t),
      wordProgram_support _ _ (fun a => mortalProgram_support p _ a _ _ (descendProgram_support p clock t)) x⟩⟩

private theorem childEdgeProgram_law {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (p : Parameters A) (hp : p.Valid) (clock s : ℝ) (hc : 0 ≤ clock) (hs : 0 ≤ s)
    (t : Tree k) (ht : t.positiveTimes) (x : Word A) (w : LeafWords A k) :
    (childEdgeProgram p clock s t x).emittedLaw w = ∑' y, edge p (clock*s) x y*(conditionalZoneProgram p clock t y).emittedLaw w := by
  let B := descendProgram p clock t
  let I := initializeProgram p clock t
  let P := edgeSourcesProgram p (clock*s) B x
  let source : P.Trace → Word A := edgeSourcesLetters p (clock*s) B x
  have IV := initializeProgram_valid p hp clock hc t ht
  have CP := childEdgeProgram_valid p hp clock s hc hs t ht x
  have PV : P.Valid := CP.2
  have BV := descendProgram_valid p hp clock hc t ht
  let S := edgeSourceRuns p hp (clock*s) (mul_nonneg hc hs) B x
  have fact := sourceRuns_prefixEmitted B I P IV PV BV source S w
  have transported : pushforward source P.traceWeight = edge p (clock*s) x :=
    edgeSourcesLetters_law p hp (clock*s) (mul_nonneg hc hs) B BV x
  exact fact.trans (congrArg (fun f : Law (Word A) => ∑' y, f y*(conditionalZoneProgram p clock t y).emittedLaw w) transported)

private theorem branchProgram_law {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (p : Parameters A) (clock sl sr : ℝ) (l r : Tree k)
    (disj : Disjoint {i | i ∈ l.labels} {i | i ∈ r.labels}) (x : Word A) :
    (conditionalZoneProgram p clock (.branch sl l sr r) x).emittedLaw =
      ((childEdgeProgram p clock sl l x).sequence (childEdgeProgram p clock sr r x)).emittedLaw := by
  let bl := descendProgram p clock l
  let br := descendProgram p clock r
  let I := initializeProgram p clock l
  let J := initializeProgram p clock r
  let L := edgeImmortalProgram p (clock*sl) bl
  let R := edgeImmortalProgram p (clock*sr) br
  let wl (a : A) := edgeMortalProgram p (clock*sl) a bl
  let wr (a : A) := edgeMortalProgram p (clock*sr) a br
  have rearranged := interleaveProgram_emitted (I.sequence L) (J.sequence R) wl wr _ _ disj
    ⟨initializeProgram_support p clock r,immortalProgram_support p _ _ _ (descendProgram_support p clock r)⟩
    (fun a => mortalProgram_support p _ a _ _ (descendProgram_support p clock l))
    (fun a => mortalProgram_support p _ a _ _ (descendProgram_support p clock r)) x
  let wl' := wordProgram wl x
  let wr' := wordProgram wr x
  let P := ((I.sequence L).sequence wl').sequence ((J.sequence R).sequence wr')
  let Q := (I.sequence (L.sequence wl')).sequence (J.sequence (R.sequence wr'))
  have same : P.emittedLaw = Q.emittedLaw := by
    let LE : ((I.sequence L).sequence wl').Trace ≃ (I.sequence (L.sequence wl')).Trace := Equiv.prodAssoc _ _ _
    let RE : ((J.sequence R).sequence wr').Trace ≃ (J.sequence (R.sequence wr')).Trace := Equiv.prodAssoc _ _ _
    let E : P.Trace ≃ Q.Trace := Equiv.prodCongr LE RE
    apply emittedLaw_reindex P Q E
    · intro x
      change (I.traceWeight x.1.1.1*L.traceWeight x.1.1.2*wl'.traceWeight x.1.2)*
        (J.traceWeight x.2.1.1*R.traceWeight x.2.1.2*wr'.traceWeight x.2.2) =
        (I.traceWeight x.1.1.1*(L.traceWeight x.1.1.2*wl'.traceWeight x.1.2))*
          (J.traceWeight x.2.1.1*(R.traceWeight x.2.1.2*wr'.traceWeight x.2.2))
      ring
    · intro x
      funext i
      change List.filterMap (fun c : Column A k => c i) (P.traceColumns x) =
        List.filterMap (fun c : Column A k => c i) (Q.traceColumns (E x))
      apply congrArg (List.filterMap (fun c : Column A k => c i))
      change (I.traceColumns x.1.1.1 ++ L.traceColumns x.1.1.2 ++ wl'.traceColumns x.1.2) ++
        (J.traceColumns x.2.1.1 ++ R.traceColumns x.2.1.2 ++ wr'.traceColumns x.2.2) =
        (I.traceColumns x.1.1.1 ++ (L.traceColumns x.1.1.2 ++ wl'.traceColumns x.1.2)) ++
          (J.traceColumns x.2.1.1 ++ (R.traceColumns x.2.1.2 ++ wr'.traceColumns x.2.2))
      simp only [List.append_assoc]
  exact rearranged.trans same

private def copyLeafWord {A : Type} {k : ℕ} (j : Fin k) (x : Word A) : LeafWords A k :=
  fun i => if i = j then x else []

private theorem leafProgram_words {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (p : Parameters A) (c : ℝ) (j : Fin k) (x : Word A)
    (r : (wordProgram (descendProgram p c (.leaf j)) x).Trace) :
    (wordProgram (descendProgram p c (.leaf j)) x).traceWords r = copyLeafWord j x := by
  induction x with
  | nil => funext i; simp [copyLeafWord,wordProgram,ZoneProgram.traceWords,ZoneProgram.traceColumns]
  | cons a xs ih =>
    let D := descendProgram p c (.leaf j)
    change (D a).Trace × (wordProgram D xs).Trace at r
    funext i
    have compare := (traceWords_sequence (D a) (wordProgram D xs) r i).trans
      (congrArg ((D a).traceWords r.1 i ++ ·) (congrFun (ih r.2) i))
    refine compare.trans ?_
    change (List.filterMap (fun c : Column A k => c i) [fun l => if l = j then some a else none]) ++
      copyLeafWord j xs i = copyLeafWord j (a::xs) i
    by_cases eq : i = j <;> simp [copyLeafWord,eq]

private theorem leafConditional_law {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (p : Parameters A) (hp : p.Valid) (c : ℝ) (hc : 0 ≤ c) (j : Fin k) (x : Word A) (w : LeafWords A k) :
    (conditionalZoneProgram p c (.leaf j) x).emittedLaw w = if copyLeafWord j x = w then 1 else 0 := by
  let P := conditionalZoneProgram p c (.leaf j) x
  have emission (r : P.Trace) : P.traceWords r = copyLeafWord j x := by
    funext i
    have changeTo := traceWords_sequence (.empty : ZoneProgram A k) (wordProgram (descendProgram p c (.leaf j)) x) r i
    exact changeTo.trans (congrFun (leafProgram_words p c j x r.2) i)
  have normalized : HasSum P.traceWeight 1 := (ZoneProgram.trace_probability P
    (conditionalZoneProgram_valid p hp c hc (.leaf j) True.intro x)).2
  change (∑' r : P.Trace, if P.traceWords r = w then P.traceWeight r else 0) = _
  by_cases known : copyLeafWord j x = w
  · simpa only [emission,ite_eq_left known] using normalized.tsum_eq
  · simp only [emission,ite_eq_right known,tsum_zero]

private theorem treeFromWord_congr_on_labels {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (p : Parameters A) (c : ℝ) (t : Tree k) (u v : LeafWords A k)
    (same : ∀ i ∈ t.labels, u i = v i) (x : Word A) :
    treeFromWord p c false u t x = treeFromWord p c false v t x := by
  induction t generalizing x with
  | leaf j =>
    have witness : u j = v j := same j (by simp [Tree.labels])
    simp [treeFromWord,witness]
  | branch sl l sr r ihl ihr =>
    have left (y : Word A) := ihl (fun j hj => same j (List.mem_append_left _ hj)) y
    have right (y : Word A) := ihr (fun j hj => same j (List.mem_append_right _ hj)) y
    simp only [treeFromWord,left,right]

private theorem branchWeight_plain {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (p : Parameters A) (t : Tree k) (s : ℝ) (x y : Word A) : branchWeight p false t s x y = edge p s x y := by
  cases t <;> rfl

private theorem conditionalZoneProgram_matches {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (p : Parameters A) (hp : p.Valid) (c : ℝ) (hc : 0 ≤ c) (t : Tree k)
    (ht : t.positiveTimes) (nodup : t.labels.Nodup) (x : Word A) (w : LeafWords A k) :
    (conditionalZoneProgram p c t x).emittedLaw w =
      if wordSupported {i | i ∈ t.labels} w then treeFromWord p c false w t x else 0 := by
  induction t generalizing x w with
  | leaf j =>
    rw [leafConditional_law p hp c hc j x w]
    by_cases supported : wordSupported {i | i ∈ (Tree.leaf j).labels} w
    · have same : copyLeafWord j x = w ↔ x = w j := by
        constructor
        · intro eq
          simpa [copyLeafWord] using congrFun eq j
        · intro eq
          funext i
          by_cases e : i = j
          · subst i
            simpa [copyLeafWord] using eq
          · have empty := supported i (by simp [Tree.labels,e])
            simp [copyLeafWord,e,empty]
      rw [ite_eq_left supported]
      by_cases here : x = w j
      · have copy := same.mpr here
        simp only [ite_eq_left copy,treeFromWord,ite_eq_left here]
      · have copy : copyLeafWord j x ≠ w := fun e => here (same.mp e)
        simp only [ite_eq_right copy,treeFromWord,ite_eq_right here]
    · have unequal : copyLeafWord j x ≠ w := by
        intro same
        apply supported
        intro i absent
        have e : i ≠ j := fun eq => absent (by simp [Tree.labels,eq])
        simpa only [copyLeafWord,ite_eq_right e] using (congrFun same i).symm
      simp only [ite_eq_right supported,ite_eq_right unequal]
  | branch sl l sr r ihl ihr =>
    obtain ⟨slP,srP,lpos,rpos⟩ := ht
    have separated : (l.labels++r.labels).Nodup := nodup
    have dl := separated.of_append_left
    have dr := separated.of_append_right
    let s : Set (Fin k) := {i | i ∈ l.labels}
    let u : Set (Fin k) := {i | i ∈ r.labels}
    have disj : Disjoint s u := Set.disjoint_left.mpr (fun i inL inR =>
      (List.disjoint_left.mp (List.disjoint_of_nodup_append separated)) inL inR)
    have union : s∪u = {i | i ∈ (Tree.branch sl l sr r).labels} := by
      ext i
      exact List.mem_append.symm
    let L := childEdgeProgram p c sl l x
    let R := childEdgeProgram p c sr r x
    have lV : L.Valid := childEdgeProgram_valid p hp c sl hc slP.le l lpos x
    have rV : R.Valid := childEdgeProgram_valid p hp c sr hc srP.le r rpos x
    have lS : L.SupportOn s := childEdgeProgram_support p c sl l x
    have rS : R.SupportOn u := childEdgeProgram_support p c sr r x
    have seqLaw : (conditionalZoneProgram p c (.branch sl l sr r) x).emittedLaw w =
        if wordSupported (s∪u) w then L.emittedLaw (restrictWords s w)*R.emittedLaw (restrictWords u w) else 0 := by
      have first := congrFun (branchProgram_law p c sl sr l r disj x) w
      have second := congrFun (emittedLaw_sequence L R lV rV) w
      exact first.trans (second.trans (independentDisjointWords _ _ s u disj
        (fun a => emittedLaw_supported L s lS a) (fun a => emittedLaw_supported R u rS a) w))
    rw [seqLaw,union]
    by_cases yes : wordSupported {i | i ∈ (Tree.branch sl l sr r).labels} w
    · rw [ite_eq_left yes,ite_eq_left yes]
      have LL : L.emittedLaw (restrictWords s w) = ∑' y, edge p (c*sl) x y*treeFromWord p c false w l y := by
        refine (childEdgeProgram_law p hp c sl hc slP.le l lpos x (restrictWords s w)).trans (tsum_congr fun y => ?_)
        have low := ihl lpos dl y (restrictWords s w)
        rw [ite_eq_left (restrictWords_supported s w)] at low
        have agree (i : Fin k) (mem : i ∈ l.labels) : restrictWords s w i = w i := ite_eq_left mem
        exact congrArg (edge p (c*sl) x y * ·) (low.trans (treeFromWord_congr_on_labels p c l _ w agree y))
      have RR : R.emittedLaw (restrictWords u w) = ∑' y, edge p (c*sr) x y*treeFromWord p c false w r y := by
        refine (childEdgeProgram_law p hp c sr hc srP.le r rpos x (restrictWords u w)).trans (tsum_congr fun y => ?_)
        have low := ihr rpos dr y (restrictWords u w)
        rw [ite_eq_left (restrictWords_supported u w)] at low
        have agree (i : Fin k) (mem : i ∈ r.labels) : restrictWords u w i = w i := ite_eq_left mem
        exact congrArg (edge p (c*sr) x y * ·) (low.trans (treeFromWord_congr_on_labels p c r _ w agree y))
      rw [LL,RR]
      simp only [treeFromWord,branchWeight_plain]
    · simp only [ite_eq_right yes]

theorem zoneProgram_matches_zoneMass {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (p : Parameters A) (hp : p.Valid) (clock : ℝ) (hc : 0 ≤ clock) (t : Tree k) (ht : t.Valid) :
    (zoneProgram p clock t).emittedLaw = zoneMass t p clock := by
  funext w
  rw [zoneProgram_root_mixture p hp clock hc t ht.2.2.2]
  unfold zoneMass
  apply tsum_congr
  intro x
  have eq := conditionalZoneProgram_matches p hp clock hc t ht.2.2.2 ht.2.1 x w
  have support : wordSupported {i | i ∈ t.labels} w := by
    intro j absent
    exact (absent (ht.2.2.1 j)).elim
  rw [ite_eq_left support] at eq
  rw [eq]

end FastFlank
