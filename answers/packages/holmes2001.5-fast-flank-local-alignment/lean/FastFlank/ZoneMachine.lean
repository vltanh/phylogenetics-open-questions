module

public import FastFlank.Machine
public import FastFlank.ZoneProgram
import all FastFlank.Machine
import all FastFlank.ZoneProgram

/-! Compilation of the normalized program into a finite machine, with a complete correspondence of traces and paths. -/

public noncomputable section
namespace FastFlank

open scoped Classical

/-- Compilation uses a fresh hub for an initial branch selection or geometric loop. -/
private def ZoneProgram.Control {A : Type} {k : ℕ} : ZoneProgram A k → Type
  | .empty => Unit
  | .emit _ => Bool
  | .sequence p q => p.Control ⊕ q.Control
  | .choose n _ p => Option (Σ j : Fin n, (p j).Control)
  | .geometric _ p => Option p.Control

private def controlFintype {A : Type} {k : ℕ} (p : ZoneProgram A k) : Fintype p.Control := by
  induction p with
  | empty => exact inferInstanceAs (Fintype Unit)
  | emit c => exact inferInstanceAs (Fintype Bool)
  | sequence p q hp hq =>
    letI : Fintype p.Control := hp
    letI : Fintype q.Control := hq
    exact inferInstanceAs (Fintype (p.Control ⊕ q.Control))
  | choose n w p hp =>
    letI (j : Fin n) : Fintype (p j).Control := hp j
    exact inferInstanceAs (Fintype (Option (Σ j : Fin n, (p j).Control)))
  | geometric b p hp =>
    letI : Fintype p.Control := hp
    exact inferInstanceAs (Fintype (Option p.Control))

private def firstControl {A : Type} {k : ℕ} : (p : ZoneProgram A k) → p.Control
  | .empty => ()
  | .emit _ => false
  | .sequence p _ => .inl (firstControl p)
  | .choose _ _ _ => none
  | .geometric _ _ => none

private def finishControl {A : Type} {k : ℕ} : (p : ZoneProgram A k) → p.Control → ℝ
  | .empty, _ => 1
  | .emit _, false => 0
  | .emit _, true => 1
  | .sequence _ _, .inl _ => 0
  | .sequence _ q, .inr y => finishControl q y
  | .choose _ _ _, none => 0
  | .choose _ _ p, some a => finishControl (p a.1) a.2
  | .geometric b _, none => 1-b
  | .geometric _ _, some _ => 0

private def stepControl {A : Type} {k : ℕ} :
    (p : ZoneProgram A k) → p.Control → p.Control → Column A k → ℝ
  | .empty, _, _, _ => 0
  | .emit d, false, true, c => if c = d then 1 else 0
  | .emit _, _, _, _ => 0
  | .sequence p _, .inl x, .inl y, c => stepControl p x y c
  | .sequence _ q, .inr x, .inr y, c => stepControl q x y c
  | .sequence p q, .inl x, .inr y, c => if y = firstControl q ∧ c = silence A k then finishControl p x else 0
  | .sequence _ _, .inr _, .inl _, _ => 0
  | .choose _ w p, none, some y, c => if y.2 = firstControl (p y.1) ∧ c = silence A k then w y.1 else 0
  | .choose _ _ _, none, none, _ => 0
  | .choose _ _ _, some _, none, _ => 0
  | .choose _ _ p, some x, some y, c =>
    if j : x.1 = y.1 then stepControl (p x.1) x.2 (j.symm ▸ y.2) c else 0
  | .geometric b p, none, some y, c => if y = firstControl p ∧ c = silence A k then b else 0
  | .geometric _ _, none, none, _ => 0
  | .geometric _ p, some x, none, c => if c = silence A k then finishControl p x else 0
  | .geometric _ p, some x, some y, c => stepControl p x y c

private theorem finishControl_nonnegative {A : Type} {k : ℕ} (p : ZoneProgram A k) (hp : p.Valid)
    (x : p.Control) : 0 ≤ finishControl p x := by
  induction p with
  | empty => exact zero_le_one
  | emit c =>
    change Bool at x
    cases x <;> norm_num [finishControl]
  | sequence p q ihp ihq =>
    change p.Control ⊕ q.Control at x
    cases x with
    | inl l => exact le_rfl
    | inr r => exact ihq hp.2 r
  | choose n w p ih =>
    change Option (Σ j : Fin n, (p j).Control) at x
    cases x with
    | none => exact le_rfl
    | some x => exact ih x.1 (hp.2.2 _) x.2
  | geometric b p ih =>
    change Option p.Control at x
    cases x with
    | none => exact sub_nonneg.mpr hp.1.2.le
    | some x => exact le_rfl

private theorem stepControl_nonnegative {A : Type} {k : ℕ} (p : ZoneProgram A k) (hp : p.Valid)
    (x y : p.Control) (c : Column A k) : 0 ≤ stepControl p x y c := by
  induction p with
  | empty => exact le_rfl
  | emit d =>
    change Bool at x y
    cases x <;> cases y <;> simp [stepControl]
    split <;> norm_num
  | sequence p q ihp ihq =>
    change p.Control ⊕ q.Control at x y
    cases x with
    | inl x =>
      cases y with
      | inl y => exact ihp hp.1 x y
      | inr y =>
        change 0 ≤ (if y = firstControl q ∧ c = silence A k then finishControl p x else 0)
        split
        · exact finishControl_nonnegative _ hp.1 _
        · exact le_rfl
    | inr x =>
      cases y with
      | inl y => exact le_rfl
      | inr y => exact ihq hp.2 x y
  | choose n w p ih =>
    change Option (Σ j : Fin n, (p j).Control) at x y
    cases x with
    | none =>
      cases y with
      | none => exact le_rfl
      | some y =>
        change 0 ≤ (if y.2 = firstControl (p y.1) ∧ c = silence A k then w y.1 else 0)
        split
        · exact hp.1 _
        · exact le_rfl
    | some x =>
      cases y with
      | none => exact le_rfl
      | some y =>
        change 0 ≤ (if h : x.1 = y.1 then stepControl (p x.1) x.2 (h.symm ▸ y.2) c else 0)
        split
        · exact ih _ (hp.2.2 _) _ _
        · exact le_rfl
  | geometric b p ih =>
    change Option p.Control at x y
    cases x with
    | none =>
      cases y with
      | none => exact le_rfl
      | some y =>
        change 0 ≤ (if y = firstControl p ∧ c = silence A k then b else 0)
        split
        · exact hp.1.1
        · exact le_rfl
    | some x =>
      cases y with
      | none =>
        change 0 ≤ (if c = silence A k then finishControl p x else 0)
        split
        · exact finishControl_nonnegative _ hp.2 _
        · exact le_rfl
      | some y => exact ih hp.2 x y

private def controlIndex {A : Type} {k : ℕ} (p : ZoneProgram A k) :
    p.Control ≃ Fin (@Fintype.card _ (controlFintype p)) :=
  @Fintype.equivFin _ (controlFintype p)

/-- Finite leaf-emitting control graph of the normalized program. -/
def compileZoneProgram {A : Type} {k : ℕ} (p : ZoneProgram A k) (hp : p.Valid) : SingleZoneHMM A k :=
  letI : Fintype p.Control := controlFintype p
  let E := controlIndex p
  { states := Fintype.card p.Control
    first := E (firstControl p)
    step := fun x y => stepControl p (E.symm x) (E.symm y)
    finish := fun x => finishControl p (E.symm x)
    step_nonnegative := fun x y c => stepControl_nonnegative p hp (E.symm x) (E.symm y) c
    finish_nonnegative := fun x => finishControl_nonnegative p hp (E.symm x) }

private abbrev ControlPath (S A : Type) (k : ℕ) := List (S × Column A k)

private def mapControls {A S T : Type} {k : ℕ} (f : S → T) (p : ControlPath S A k) : ControlPath T A k :=
  p.map fun (x,c) => (f x,c)

private def finalControl {A S : Type} {k : ℕ} : S → ControlPath S A k → S
  | x, [] => x
  | _, (y,_)::p => finalControl y p

private def transitionWeight {A S : Type} {k : ℕ} (step : S → S → Column A k → ℝ) :
    S → ControlPath S A k → ℝ
  | _, [] => 1
  | x, (y,c)::p => step x y c * transitionWeight step y p

private theorem finalControl_append {A S : Type} {k : ℕ} (x : S) (p q : ControlPath S A k) :
    finalControl x (p++q) = finalControl (finalControl x p) q := by
  induction p generalizing x with
  | nil => rfl
  | cons a p ih => exact ih a.1

private theorem transitionWeight_append {A S : Type} {k : ℕ}
    (step : S → S → Column A k → ℝ) (x : S) (p q : ControlPath S A k) :
    transitionWeight step x (p++q) = transitionWeight step x p * transitionWeight step (finalControl x p) q := by
  induction p generalizing x with
  | nil => simp only [List.nil_append,transitionWeight,finalControl,one_mul]
  | cons a p ih =>
    rcases a with ⟨y,c⟩
    simp only [List.cons_append,transitionWeight,finalControl,ih,mul_assoc]

private theorem finalControl_map {A S T : Type} {k : ℕ} (f : S → T) (x : S) (p : ControlPath S A k) :
    finalControl (f x) (mapControls f p) = f (finalControl x p) := by
  induction p generalizing x with
  | nil => rfl
  | cons a p ih => exact ih a.1

private theorem transitionWeight_map {A S T : Type} {k : ℕ} (f : S → T)
    (u : S → S → Column A k → ℝ) (v : T → T → Column A k → ℝ)
    (same : ∀ x y c, v (f x) (f y) c = u x y c) (x : S) (p : ControlPath S A k) :
    transitionWeight v (f x) (mapControls f p) = transitionWeight u x p := by
  induction p generalizing x with
  | nil => rfl
  | cons a p ih =>
    rcases a with ⟨y,c⟩
    change v (f x) (f y) c * transitionWeight v (f y) (mapControls f p) =
      u x y c * transitionWeight u y p
    rw [same,ih]

private def completeControlWeight {A : Type} {k : ℕ} (p : ZoneProgram A k) (x : p.Control)
    (r : ControlPath p.Control A k) : ℝ :=
  transitionWeight (stepControl p) x r * finishControl p (finalControl x r)

private def seqPath {A : Type} {k : ℕ} (p q : ZoneProgram A k)
    (l : ControlPath p.Control A k) (r : ControlPath q.Control A k) : ControlPath (p.sequence q).Control A k :=
  mapControls Sum.inl l ++ (Sum.inr (firstControl q),silence A k)::mapControls Sum.inr r

private def choicePath {A : Type} {k n : ℕ} (w : Fin n → ℝ) (p : Fin n → ZoneProgram A k) (j : Fin n)
    (r : ControlPath (p j).Control A k) : ControlPath (ZoneProgram.choose n w p).Control A k :=
  (some ⟨j,firstControl (p j)⟩,silence A k)::mapControls (fun x => some ⟨j,x⟩) r

private def loopPath {A : Type} {k : ℕ} (p : ZoneProgram A k)
    (r : ControlPath p.Control A k) : ControlPath (Option p.Control) A k :=
  (some (firstControl p),silence A k)::(mapControls some r ++ [(none,silence A k)])

private def encodeControlPath {A : Type} {k : ℕ} : (p : ZoneProgram A k) → p.Trace → ControlPath p.Control A k
  | .empty, _ => []
  | .emit c, _ => [(true,c)]
  | .sequence p q, x => seqPath p q (encodeControlPath p x.1) (encodeControlPath q x.2)
  | .choose _ w p, x => choicePath w p x.1 (encodeControlPath (p x.1) x.2)
  | .geometric _ p, x => x.flatMap (fun t => loopPath p (encodeControlPath p t))

private theorem seqPath_weight {A : Type} {k : ℕ} (p q : ZoneProgram A k)
    (l : ControlPath p.Control A k) (r : ControlPath q.Control A k) :
    completeControlWeight (p.sequence q) (firstControl (p.sequence q)) (seqPath p q l r) =
      completeControlWeight p (firstControl p) l * completeControlWeight q (firstControl q) r := by
  let step : (p.Control ⊕ q.Control) → (p.Control ⊕ q.Control) → Column A k → ℝ := stepControl (p.sequence q)
  let finish : (p.Control ⊕ q.Control) → ℝ := finishControl (p.sequence q)
  have stop (y : q.Control) : finish (.inr y) = finishControl q y := rfl
  have left (x : p.Control) (y : p.Control) (c : Column A k) : step (.inl x) (.inl y) c = stepControl p x y c := rfl
  have right (x : q.Control) (y : q.Control) (c : Column A k) : step (.inr x) (.inr y) c = stepControl q x y c := rfl
  unfold completeControlWeight seqPath
  change transitionWeight step (Sum.inl (firstControl p))
    (mapControls Sum.inl l ++ (Sum.inr (firstControl q),silence A k)::mapControls Sum.inr r) *
    finish (finalControl (Sum.inl (firstControl p))
      (mapControls Sum.inl l ++ (Sum.inr (firstControl q),silence A k)::mapControls Sum.inr r)) = _
  rw [transitionWeight_append,finalControl_append,transitionWeight_map Sum.inl _ step left,finalControl_map]
  simp only [transitionWeight,finalControl]
  rw [transitionWeight_map Sum.inr _ step right,finalControl_map]
  have transition (x : p.Control) : step (.inl x) (.inr (firstControl q)) (silence A k) = finishControl p x := by
    change (if firstControl q = firstControl q ∧ silence A k = silence A k then finishControl p x else 0) = _
    simp
  rw [transition,stop]
  ring

private theorem choicePath_weight {A : Type} {k n : ℕ} (w : Fin n → ℝ) (p : Fin n → ZoneProgram A k) (j : Fin n)
    (r : ControlPath (p j).Control A k) :
    completeControlWeight (.choose n w p) (firstControl (.choose n w p)) (choicePath w p j r) =
      w j * completeControlWeight (p j) (firstControl (p j)) r := by
  let pick := fun x : (p j).Control => (some (⟨j,x⟩ : Σ j, (p j).Control))
  let step : Option (Σ j : Fin n, (p j).Control) → Option (Σ j : Fin n, (p j).Control) → Column A k → ℝ :=
    stepControl (.choose n w p)
  let finish : Option (Σ j : Fin n, (p j).Control) → ℝ := finishControl (.choose n w p)
  have stop (y : (p j).Control) : finish (pick y) = finishControl (p j) y := rfl
  have stepLocal (x y : (p j).Control) (c : Column A k) : step (pick x) (pick y) c = stepControl (p j) x y c := by
    change (if e : j = j then stepControl (p j) x (e.symm ▸ y) c else 0) = _
    simp
  have start : step none (pick (firstControl (p j))) (silence A k) = w j := by
    change (if firstControl (p j) = firstControl (p j) ∧ silence A k = silence A k then w j else 0) = _
    simp
  unfold completeControlWeight choicePath
  change step none (pick (firstControl (p j))) (silence A k) *
    transitionWeight step (pick (firstControl (p j))) (mapControls pick r) *
      finish (finalControl (pick (firstControl (p j))) (mapControls pick r)) = _
  rw [start,transitionWeight_map pick _ step stepLocal,finalControl_map,stop]
  ring

private theorem loopPath_weight {A : Type} {k : ℕ} (b : ℝ) (p : ZoneProgram A k)
    (r : ControlPath p.Control A k) (tail : ControlPath (Option p.Control) A k) :
    completeControlWeight (.geometric b p) none (loopPath p r ++ tail) =
      b * completeControlWeight p (firstControl p) r * completeControlWeight (.geometric b p) none tail := by
  let step : Option p.Control → Option p.Control → Column A k → ℝ := stepControl (.geometric b p)
  let finish : Option p.Control → ℝ := finishControl (.geometric b p)
  have stepLocal (x y : p.Control) (c : Column A k) : step (some x) (some y) c = stepControl p x y c := rfl
  have inStep : step none (some (firstControl p)) (silence A k) = b := by
    change (if firstControl p = firstControl p ∧ silence A k = silence A k then b else 0) = _
    simp
  have outStep (x : p.Control) : step (some x) none (silence A k) = finishControl p x := by
    change (if silence A k = silence A k then finishControl p x else 0) = _
    simp
  unfold completeControlWeight loopPath
  simp only [List.cons_append,List.append_assoc]
  change step none (some (firstControl p)) (silence A k) *
    transitionWeight step (some (firstControl p)) (mapControls some r ++ (none,silence A k)::tail) *
      finish (finalControl (some (firstControl p))
        (mapControls some r ++ (none,silence A k)::tail)) =
    b * (transitionWeight (stepControl p) (firstControl p) r * finishControl p (finalControl (firstControl p) r)) *
      (transitionWeight step none tail * finish (finalControl none tail))
  rw [inStep,transitionWeight_append,finalControl_append,transitionWeight_map some _ step stepLocal,finalControl_map]
  simp only [transitionWeight,finalControl,outStep]
  ring

private theorem encodeControlPath_weight {A : Type} {k : ℕ} (p : ZoneProgram A k) (x : p.Trace) :
    completeControlWeight p (firstControl p) (encodeControlPath p x) = p.traceWeight x := by
  induction p with
  | empty => change (1:ℝ)*1=1; ring
  | emit c =>
    change ((if c = c then (1:ℝ) else 0)*1)*1 = 1
    simp
  | sequence p q ihp ihq =>
    change p.Trace × q.Trace at x
    change completeControlWeight (p.sequence q) (firstControl (p.sequence q))
      (seqPath p q (encodeControlPath p x.1) (encodeControlPath q x.2)) =
      p.traceWeight x.1*q.traceWeight x.2
    rw [seqPath_weight,ihp,ihq]
  | choose n w p ih =>
    change (Σ j : Fin n, (p j).Trace) at x
    change completeControlWeight (.choose n w p) (firstControl (.choose n w p))
      (choicePath w p x.1 (encodeControlPath (p x.1) x.2)) = w x.1*(p x.1).traceWeight x.2
    rw [choicePath_weight,ih]
  | geometric b p ih =>
    change List p.Trace at x
    induction x with
    | nil =>
      change 1*(1-b) = ((1-b)*b^0)*1
      ring
    | cons t ts tail =>
      change completeControlWeight (.geometric b p) none
        (loopPath p (encodeControlPath p t) ++ ts.flatMap (fun t => loopPath p (encodeControlPath p t))) =
          loopTraceWeight b p.traceWeight (t::ts)
      rw [loopPath_weight,ih,loopTraceWeight_cons]
      exact congrArg (b*p.traceWeight t * ·) tail

private def emittedAt {A S : Type} {k : ℕ} (i : Fin k) (p : ControlPath S A k) : Word A :=
  p.filterMap (fun a => a.2 i)

private theorem emittedAt_map {A S T : Type} {k : ℕ} (i : Fin k) (f : S → T) (p : ControlPath S A k) :
    emittedAt i (mapControls f p) = emittedAt i p := by
  simp [emittedAt,mapControls,List.filterMap_map]

private theorem emittedAt_append {A S : Type} {k : ℕ} (i : Fin k) (p q : ControlPath S A k) :
    emittedAt i (p++q) = emittedAt i p ++ emittedAt i q := by
  simp [emittedAt,List.filterMap_append]

private theorem emittedAt_silent {A S : Type} {k : ℕ} (i : Fin k) (x : S) (p : ControlPath S A k) :
    emittedAt i ((x,silence A k)::p) = emittedAt i p := by
  rfl

private theorem encodeControlPath_words {A : Type} {k : ℕ} (p : ZoneProgram A k) (x : p.Trace) (i : Fin k) :
    emittedAt i (encodeControlPath p x) = p.traceWords x i := by
  induction p with
  | empty => rfl
  | emit c => rfl
  | sequence p q ihp ihq =>
    change p.Trace × q.Trace at x
    change emittedAt (S := p.Control ⊕ q.Control) i (mapControls (T := p.Control ⊕ q.Control) Sum.inl (encodeControlPath p x.1) ++
      (Sum.inr (firstControl q),silence A k)::mapControls Sum.inr (encodeControlPath q x.2)) = _
    rw [emittedAt_append,emittedAt_silent,emittedAt_map,emittedAt_map,ihp,ihq]
    exact (traceWords_sequence p q x i).symm
  | choose n w p ih =>
    change (Σ j : Fin n, (p j).Trace) at x
    change emittedAt i ((some (⟨x.1,firstControl (p x.1)⟩ : Σ j : Fin n, (p j).Control),silence A k)::
      mapControls (fun y : (p x.1).Control => some (⟨x.1,y⟩ : Σ j : Fin n, (p j).Control))
        (encodeControlPath (p x.1) x.2)) = (p x.1).traceWords x.2 i
    rw [emittedAt_silent,emittedAt_map,ih]
  | geometric b p ih =>
    change List p.Trace at x
    induction x with
    | nil => rfl
    | cons t ts rest =>
      change emittedAt i (loopPath p (encodeControlPath p t) ++
          ts.flatMap (fun z => loopPath p (encodeControlPath p z))) =
        ((p.traceColumns t ++ ts.flatMap p.traceColumns).filterMap (· i))
      rw [emittedAt_append,List.filterMap_append]
      have one : emittedAt i (loopPath p (encodeControlPath p t)) = p.traceWords t i := by
        unfold loopPath
        rw [emittedAt_silent,emittedAt_append,emittedAt_map,ih]
        have silentSingleton : emittedAt i ([(none,silence A k)] : ControlPath (Option p.Control) A k) = [] :=
          emittedAt_silent i none []
        rw [silentSingleton,List.append_nil]
      change emittedAt i (ts.flatMap (fun z => loopPath p (encodeControlPath p z))) =
        (ts.flatMap p.traceColumns).filterMap (· i) at rest
      rw [one,rest]
      rfl

private theorem mapControls_injective {A S T : Type} {k : ℕ} (f : S → T) (hf : Function.Injective f) :
    Function.Injective (mapControls (A:=A) (k:=k) f) := by
  apply List.map_injective_iff.mpr
  rintro ⟨x,c⟩ ⟨y,d⟩ eq
  change (f x,c) = (f y,d) at eq
  exact Prod.ext (hf (congrArg Prod.fst eq)) (congrArg (fun z : T × Column A k => z.2) eq)

private def leftStep {A S T : Type} {k : ℕ} (a : (S ⊕ T) × Column A k) : Bool :=
  match a.1 with
  | .inl _ => true
  | .inr _ => false

private theorem seqPath_injective {A : Type} {k : ℕ} (p q : ZoneProgram A k) :
    Function.Injective (fun u : ControlPath p.Control A k × ControlPath q.Control A k => seqPath p q u.1 u.2) := by
  intro x y eq
  let left : (p.Control ⊕ q.Control) × Column A k → Bool := leftStep
  have lf (r : ControlPath p.Control A k) :
      (mapControls (T:=p.Control ⊕ q.Control) Sum.inl r).filter left = mapControls Sum.inl r := by
    simp [left,leftStep,mapControls,List.filter_map,Function.comp_def]
  have l0 (r : ControlPath q.Control A k) :
      (mapControls (T:=p.Control ⊕ q.Control) Sum.inr r).filter left = [] := by
    simp [left,leftStep,mapControls,List.filter_map,Function.comp_def]
  have rf (r : ControlPath q.Control A k) :
      (mapControls (T:=p.Control ⊕ q.Control) Sum.inr r).filter (fun x => !left x) = mapControls Sum.inr r := by
    simp [left,leftStep,mapControls,List.filter_map,Function.comp_def]
  have r0 (r : ControlPath p.Control A k) :
      (mapControls (T:=p.Control ⊕ q.Control) Sum.inl r).filter (fun x => !left x) = [] := by
    simp [left,leftStep,mapControls,List.filter_map,Function.comp_def]
  have leftSide (l : ControlPath p.Control A k) (r : ControlPath q.Control A k) :
      (seqPath p q l r : ControlPath (p.Control ⊕ q.Control) A k).filter left = mapControls Sum.inl l := by
    change (mapControls Sum.inl l ++ (Sum.inr (firstControl q),silence A k)::mapControls Sum.inr r).filter left = _
    simp only [List.filter_append,lf,List.filter_cons]
    have h : left (Sum.inr (firstControl q),silence A k) = false := rfl
    simp [h,l0]
  have rightSide (l : ControlPath p.Control A k) (r : ControlPath q.Control A k) :
      ((seqPath p q l r : ControlPath (p.Control ⊕ q.Control) A k).filter (fun x => !left x)).tail = mapControls Sum.inr r := by
    change ((mapControls Sum.inl l ++ (Sum.inr (firstControl q),silence A k)::mapControls Sum.inr r).filter
      (fun x => !left x)).tail = _
    simp only [List.filter_append,r0,List.filter_cons]
    have h : left (Sum.inr (firstControl q),silence A k) = false := rfl
    simp [h,rf]
  have e : seqPath p q x.1 x.2 = seqPath p q y.1 y.2 := eq
  apply Prod.ext
  · apply mapControls_injective (T:=p.Control ⊕ q.Control) Sum.inl Sum.inl_injective
    simpa only [leftSide] using congrArg (fun z : ControlPath (p.Control ⊕ q.Control) A k => z.filter left) e
  · apply mapControls_injective (T:=p.Control ⊕ q.Control) Sum.inr Sum.inr_injective
    simpa only [rightSide] using congrArg (fun z : ControlPath (p.Control ⊕ q.Control) A k =>
      (z.filter (fun x => !left x)).tail) e

private theorem choicePath_injective {A : Type} {k n : ℕ} (w : Fin n → ℝ) (p : Fin n → ZoneProgram A k) :
    Function.Injective (fun u : Σ j : Fin n, ControlPath (p j).Control A k => choicePath w p u.1 u.2) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ eq
  let pick (i : Fin n) (v : (p i).Control) := (some (⟨i,v⟩ : Σ j, (p j).Control))
  change (pick i (firstControl (p i)),silence A k)::mapControls (pick i) x =
    (pick j (firstControl (p j)),silence A k)::mapControls (pick j) y at eq
  obtain ⟨head,tail⟩ := List.cons.inj eq
  have select := congrArg Sigma.fst (Option.some.inj (congrArg Prod.fst head))
  have h : i = j := select
  subst j
  have pickInjective : Function.Injective (pick i) := by
    intro x y eq
    have e := Option.some.inj eq
    simpa only [Sigma.mk.injEq,heq_eq_eq,true_and] using e
  have xeq := mapControls_injective (pick i) pickInjective tail
  cases xeq
  rfl

private def insideLoop {A S : Type} {k : ℕ} (a : Option S × Column A k) : Bool := a.1.isSome

private theorem loop_take_prefix {A S : Type} {k : ℕ} (p : ControlPath S A k) (s : Column A k)
    (q : ControlPath (Option S) A k) :
    (mapControls some p ++ (none,s)::q).takeWhile insideLoop = mapControls some p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rcases a with ⟨x,c⟩
    change (some x,c)::(mapControls some p ++ (none,s)::q).takeWhile insideLoop = _
    rw [ih]
    rfl

private theorem loop_drop_prefix {A S : Type} {k : ℕ} (p : ControlPath S A k) (s : Column A k)
    (q : ControlPath (Option S) A k) :
    (mapControls some p ++ (none,s)::q).dropWhile insideLoop = (none,s)::q := by
  induction p with
  | nil => rfl
  | cons a p ih => exact ih

private theorem loopPaths_injective {A X : Type} {k : ℕ} (p : ZoneProgram A k)
    (encode : X → ControlPath p.Control A k) (hinj : Function.Injective encode) :
    Function.Injective (fun t : List X => t.flatMap (fun x => loopPath p (encode x))) := by
  intro x y eq
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => rfl
    | cons y ys => contradiction
  | cons x xs ih =>
    cases y with
    | nil => contradiction
    | cons y ys =>
      let rest (s : List X) := s.flatMap (fun x => loopPath p (encode x))
      change loopPath p (encode x) ++ rest xs = loopPath p (encode y) ++ rest ys at eq
      have moves : mapControls some (encode x) ++ (none,silence A k)::rest xs =
          mapControls some (encode y) ++ (none,silence A k)::rest ys := by
        have h := congrArg List.tail eq
        simp only [loopPath,List.cons_append,List.append_assoc,List.tail_cons] at h
        exact h
      have body := congrArg (fun t => t.takeWhile insideLoop) moves
      rw [loop_take_prefix,loop_take_prefix] at body
      have emitEq : encode x = encode y := mapControls_injective some (Option.some_injective _) body
      have head := hinj emitEq
      have restEq := congrArg (fun t => t.dropWhile insideLoop) moves
      rw [loop_drop_prefix,loop_drop_prefix] at restEq
      exact congrArg₂ List.cons head (ih (List.cons.inj restEq).2)

private theorem encodeControlPath_injective {A : Type} {k : ℕ} (p : ZoneProgram A k) :
    Function.Injective (encodeControlPath p) := by
  induction p with
  | empty => intro x y _; exact Subsingleton.elim (α:=Unit) x y
  | emit c => intro x y _; exact Subsingleton.elim (α:=Unit) x y
  | sequence p q ihp ihq =>
    intro x y eq
    change p.Trace × q.Trace at x y
    have shape : seqPath p q (encodeControlPath p x.1) (encodeControlPath q x.2) =
        seqPath p q (encodeControlPath p y.1) (encodeControlPath q y.2) := eq
    have h : (encodeControlPath p x.1,encodeControlPath q x.2) = (encodeControlPath p y.1,encodeControlPath q y.2) :=
      seqPath_injective p q shape
    exact Prod.ext (ihp (congrArg Prod.fst h)) (ihq (congrArg Prod.snd h))
  | choose n w p ih =>
    intro x y eq
    change (Σ j : Fin n, (p j).Trace) at x y
    rcases x with ⟨i,x⟩
    rcases y with ⟨j,y⟩
    have shape : choicePath w p i (encodeControlPath (p i) x) = choicePath w p j (encodeControlPath (p j) y) := eq
    have h : (⟨i,encodeControlPath (p i) x⟩ : Σ i : Fin n, ControlPath (p i).Control A k) =
        ⟨j,encodeControlPath (p j) y⟩ := choicePath_injective w p shape
    have indices : i = j := congrArg Sigma.fst h
    subst j
    have code : encodeControlPath (p i) x = encodeControlPath (p i) y := by
      simpa only [Sigma.mk.injEq,heq_eq_eq,true_and] using h
    cases ih i code
    rfl
  | geometric b p ih => exact loopPaths_injective p _ ih

private theorem completeControlWeight_cons {A : Type} {k : ℕ} (p : ZoneProgram A k) (x y : p.Control)
    (c : Column A k) (r : ControlPath p.Control A k) :
    completeControlWeight p x ((y,c)::r) = stepControl p x y c * completeControlWeight p y r := by
  simp only [completeControlWeight,transitionWeight,finalControl,mul_assoc]

private theorem completeControlWeight_nonnegative {A : Type} {k : ℕ} (p : ZoneProgram A k) (hp : p.Valid)
    (x : p.Control) (r : ControlPath p.Control A k) : 0 ≤ completeControlWeight p x r := by
  induction r generalizing x with
  | nil =>
    change 0 ≤ 1*finishControl p x
    rw [one_mul]
    exact finishControl_nonnegative p hp x
  | cons a r ih =>
    rcases a with ⟨y,c⟩
    rw [completeControlWeight_cons]
    exact mul_nonneg (stepControl_nonnegative p hp x y c) (ih y)

private theorem positiveControl_cons {A : Type} {k : ℕ} (p : ZoneProgram A k) (hp : p.Valid)
    (x y : p.Control) (c : Column A k) (r : ControlPath p.Control A k)
    (h : 0 < completeControlWeight p x ((y,c)::r)) :
    0 < stepControl p x y c ∧ 0 < completeControlWeight p y r := by
  rw [completeControlWeight_cons] at h
  exact ⟨pos_of_mul_pos_left h (completeControlWeight_nonnegative p hp y r),
    pos_of_mul_pos_right h (stepControl_nonnegative p hp x y c)⟩

private theorem positiveSeqRight {A : Type} {k : ℕ} (p q : ZoneProgram A k) (hp : p.Valid) (hq : q.Valid)
    (x : q.Control) (r : ControlPath (p.Control ⊕ q.Control) A k)
    (positive : 0 < completeControlWeight (p.sequence q) (Sum.inr x) r) :
    ∃ tail : ControlPath q.Control A k,
      r = mapControls Sum.inr tail ∧ 0 < completeControlWeight q x tail := by
  induction r generalizing x with
  | nil =>
    change 0 < 1*finishControl q x at positive
    exact ⟨[],rfl,positive⟩
  | cons a r ih =>
    rcases a with ⟨y,c⟩
    obtain ⟨step,rest⟩ := positiveControl_cons (p.sequence q) ⟨hp,hq⟩ (Sum.inr x) y c r positive
    cases y with
    | inl l => exact (lt_irrefl (0:ℝ) step).elim
    | inr y =>
      obtain ⟨tail,h,tailPos⟩ := ih y rest
      refine ⟨(y,c)::tail, congrArg ((Sum.inr y,c):: ·) h,?_⟩
      rw [completeControlWeight_cons]
      exact mul_pos step tailPos

private theorem positiveSeqLeft {A : Type} {k : ℕ} (p q : ZoneProgram A k) (hp : p.Valid) (hq : q.Valid)
    (x : p.Control) (r : ControlPath (p.Control ⊕ q.Control) A k)
    (positive : 0 < completeControlWeight (p.sequence q) (Sum.inl x) r) :
    ∃ left : ControlPath p.Control A k, ∃ right : ControlPath q.Control A k,
      r = seqPath p q left right ∧ 0 < completeControlWeight p x left ∧
        0 < completeControlWeight q (firstControl q) right := by
  induction r generalizing x with
  | nil =>
    change 0 < (1:ℝ)*0 at positive
    norm_num at positive
  | cons a r ih =>
    rcases a with ⟨y,c⟩
    obtain ⟨step,rest⟩ := positiveControl_cons (p.sequence q) ⟨hp,hq⟩ (Sum.inl x) y c r positive
    cases y with
    | inl y =>
      obtain ⟨left,right,h,leftPos,rightPos⟩ := ih y rest
      refine ⟨(y,c)::left,right,congrArg ((Sum.inl y,c):: ·) h,?_,rightPos⟩
      rw [completeControlWeight_cons]
      exact mul_pos step leftPos
    | inr y =>
      have edge : y = firstControl q ∧ c = silence A k := by
        by_contra no
        change 0 < (if y = firstControl q ∧ c = silence A k then finishControl p x else 0) at step
        simp [ite_eq_right no] at step
      rcases edge with ⟨rfl,rfl⟩
      have finish : 0 < finishControl p x := by
        change 0 < (if firstControl q = firstControl q ∧ silence A k = silence A k then finishControl p x else 0) at step
        simpa using step
      obtain ⟨right,hr,hp⟩ := positiveSeqRight p q hp hq (firstControl q) r rest
      exact ⟨[],right,congrArg ((Sum.inr (firstControl q),silence A k):: ·) hr,
        by simpa [completeControlWeight,transitionWeight,finalControl] using finish,hp⟩

private theorem positiveChoiceLocal {A : Type} {k n : ℕ} (w : Fin n → ℝ) (p : Fin n → ZoneProgram A k)
    (valid : (ZoneProgram.choose n w p).Valid) (j : Fin n) (x : (p j).Control)
    (r : ControlPath (Option (Σ j : Fin n, (p j).Control)) A k)
    (positive : 0 < completeControlWeight (.choose n w p) (some ⟨j,x⟩) r) :
    ∃ tail : ControlPath (p j).Control A k,
      r = mapControls (fun x => some (⟨j,x⟩ : Σ j, (p j).Control)) tail ∧
        0 < completeControlWeight (p j) x tail := by
  induction r generalizing x with
  | nil => exact ⟨[],rfl,positive⟩
  | cons a r ih =>
    rcases a with ⟨y,c⟩
    obtain ⟨step,rest⟩ := positiveControl_cons (.choose n w p) valid (some ⟨j,x⟩) y c r positive
    cases y with
    | none => exact (lt_irrefl (0:ℝ) step).elim
    | some y =>
      rcases y with ⟨i,z⟩
      have same : j = i := by
        by_contra no
        change 0 < (if e : j = i then stepControl (p j) x (e.symm ▸ z) c else 0) at step
        simp [dite_eq_right no] at step
      subst i
      have localStep : 0 < stepControl (p j) x z c := by
        change 0 < (if e : j = j then stepControl (p j) x (e.symm ▸ z) c else 0) at step
        simpa using step
      obtain ⟨tail,h,hp⟩ := ih z rest
      refine ⟨(z,c)::tail,congrArg ((some (⟨j,z⟩ : Σ j, (p j).Control),c):: ·) h,?_⟩
      rw [completeControlWeight_cons]
      exact mul_pos localStep hp

private theorem positiveChoiceStart {A : Type} {k n : ℕ} (w : Fin n → ℝ) (p : Fin n → ZoneProgram A k)
    (valid : (ZoneProgram.choose n w p).Valid)
    (r : ControlPath (Option (Σ j : Fin n, (p j).Control)) A k)
    (positive : 0 < completeControlWeight (.choose n w p) none r) :
    ∃ j : Fin n, ∃ tail : ControlPath (p j).Control A k,
      r = choicePath w p j tail ∧ 0 < completeControlWeight (p j) (firstControl (p j)) tail := by
  cases r with
  | nil =>
    change 0 < (1:ℝ)*0 at positive
    norm_num at positive
  | cons a r =>
    rcases a with ⟨y,c⟩
    obtain ⟨step,rest⟩ := positiveControl_cons (.choose n w p) valid none y c r positive
    cases y with
    | none => exact (lt_irrefl (0:ℝ) step).elim
    | some y =>
      rcases y with ⟨j,z⟩
      have first : z = firstControl (p j) ∧ c = silence A k := by
        by_contra no
        change 0 < (if z = firstControl (p j) ∧ c = silence A k then w j else 0) at step
        simp [ite_eq_right no] at step
      rcases first with ⟨rfl,rfl⟩
      obtain ⟨tail,h,hp⟩ := positiveChoiceLocal w p valid j (firstControl (p j)) r rest
      exact ⟨j,tail,congrArg ((some (⟨j,firstControl (p j)⟩ : Σ j : Fin n, (p j).Control),silence A k):: ·) h,hp⟩

private theorem positiveLoopInside {A : Type} {k : ℕ} (b : ℝ) (p : ZoneProgram A k)
    (valid : (ZoneProgram.geometric b p).Valid)
    (x : p.Control) (r : ControlPath (Option p.Control) A k)
    (positive : 0 < completeControlWeight (.geometric b p) (some x) r) :
    ∃ segment : ControlPath p.Control A k, ∃ tail : ControlPath (Option p.Control) A k,
      r = mapControls some segment ++ (none,silence A k)::tail ∧
        0 < completeControlWeight p x segment ∧ 0 < completeControlWeight (.geometric b p) none tail := by
  induction r generalizing x with
  | nil =>
    change 0 < (1:ℝ)*0 at positive
    norm_num at positive
  | cons a r ih =>
    rcases a with ⟨y,c⟩
    obtain ⟨step,rest⟩ := positiveControl_cons (.geometric b p) valid (some x) y c r positive
    cases y with
    | none =>
      have silent : c = silence A k := by
        by_contra no
        change 0 < (if c = silence A k then finishControl p x else 0) at step
        simp [ite_eq_right no] at step
      subst c
      have finish : 0 < finishControl p x := by
        change 0 < (if silence A k = silence A k then finishControl p x else 0) at step
        simpa using step
      exact ⟨[],r,rfl,by simpa [completeControlWeight,transitionWeight,finalControl] using finish,rest⟩
    | some y =>
      obtain ⟨segment,tail,h,hp,hs⟩ := ih y rest
      refine ⟨(y,c)::segment,tail,congrArg ((some y,c):: ·) h,?_,hs⟩
      rw [completeControlWeight_cons]
      exact mul_pos step hp

private theorem positiveLoopStart {A : Type} {k : ℕ} (b : ℝ) (p : ZoneProgram A k)
    (valid : (ZoneProgram.geometric b p).Valid) (a : Option p.Control × Column A k)
    (r : ControlPath (Option p.Control) A k)
    (positive : 0 < completeControlWeight (.geometric b p) none (a::r)) :
    ∃ segment : ControlPath p.Control A k, ∃ tail : ControlPath (Option p.Control) A k,
      a::r = loopPath p segment ++ tail ∧ tail.length < (a::r).length ∧
        0 < completeControlWeight p (firstControl p) segment ∧
        0 < completeControlWeight (.geometric b p) none tail := by
  rcases a with ⟨y,c⟩
  obtain ⟨step,rest⟩ := positiveControl_cons (.geometric b p) valid none y c r positive
  cases y with
  | none => exact (lt_irrefl (0:ℝ) step).elim
  | some y =>
    have start : y = firstControl p ∧ c = silence A k := by
      by_contra no
      change 0 < (if y = firstControl p ∧ c = silence A k then b else 0) at step
      simp [ite_eq_right no] at step
    rcases start with ⟨rfl,rfl⟩
    obtain ⟨segment,tail,h,hp,ht⟩ := positiveLoopInside b p valid (firstControl p) r rest
    have form : (some (firstControl p),silence A k)::r = loopPath p segment ++ tail := by
      unfold loopPath
      rw [h]
      simp only [List.cons_append,List.append_assoc,List.nil_append]
    refine ⟨segment,tail,form,?_,hp,ht⟩
    rw [form,List.length_append]
    simp [loopPath]

private theorem encodeControlPath_covers {A : Type} {k : ℕ} (p : ZoneProgram A k) (valid : p.Valid)
    (r : ControlPath p.Control A k) (positive : 0 < completeControlWeight p (firstControl p) r) :
    ∃ t : p.Trace, r = encodeControlPath p t := by
  induction p with
  | empty =>
    cases r with
    | nil => exact ⟨(),rfl⟩
    | cons a r =>
      rcases a with ⟨x,c⟩
      have zero := (positiveControl_cons .empty valid () x c r positive).1
      exact (lt_irrefl (0:ℝ) zero).elim
  | emit expected =>
    change ControlPath Bool A k at r
    cases r with
    | nil =>
      change 0 < (1:ℝ)*0 at positive
      norm_num at positive
    | cons a r =>
      rcases a with ⟨x,c⟩
      obtain ⟨step,rest⟩ := positiveControl_cons (.emit expected) valid false x c r positive
      cases x with
      | false => exact (lt_irrefl (0:ℝ) step).elim
      | true =>
        have same : c = expected := by
          by_contra no
          change 0 < (if c = expected then (1:ℝ) else 0) at step
          simp [ite_eq_right no] at step
        subst c
        cases r with
        | nil => exact ⟨(),rfl⟩
        | cons a r =>
          rcases a with ⟨x,c⟩
          have zero := (positiveControl_cons (.emit expected) valid true x c r rest).1
          cases x <;> exact (lt_irrefl (0:ℝ) zero).elim
  | sequence p q ihp ihq =>
    obtain ⟨l,r,h,hl,hr⟩ := positiveSeqLeft p q valid.1 valid.2 (firstControl p) r positive
    obtain ⟨x,ex⟩ := ihp valid.1 l hl
    obtain ⟨y,ey⟩ := ihq valid.2 r hr
    refine ⟨(x,y),?_⟩
    exact h.trans (congrArg₂ (seqPath p q) ex ey)
  | choose n w p ih =>
    obtain ⟨i,tail,h,hp⟩ := positiveChoiceStart w p valid r positive
    obtain ⟨x,ex⟩ := ih i (valid.2.2 i) tail hp
    exact ⟨⟨i,x⟩,h.trans (congrArg (choicePath w p i) ex)⟩
  | geometric b p ih =>
    change ControlPath (Option p.Control) A k at r
    have aux (n : ℕ) (r : ControlPath (Option p.Control) A k) (len : r.length = n)
        (h : 0 < completeControlWeight (.geometric b p) none r) :
        ∃ ts : List p.Trace, r = ts.flatMap (fun t => loopPath p (encodeControlPath p t)) := by
      induction n using Nat.strong_induction_on generalizing r with
      | ind n previous =>
        cases r with
        | nil => exact ⟨[],rfl⟩
        | cons x tail =>
          obtain ⟨inner,rest,hshape,hshort,hinner,hrest⟩ := positiveLoopStart b p valid x tail h
          obtain ⟨t,et⟩ := ih valid.2 inner hinner
          have shorter : rest.length < n := hshort.trans_le (le_of_eq len)
          obtain ⟨ts,ets⟩ := previous rest.length shorter rest rfl hrest
          refine ⟨t::ts,?_⟩
          exact hshape.trans (congrArg₂ (· ++ ·) (congrArg (loopPath p) et) ets)
    exact aux r.length r rfl positive

private theorem compiled_path_weight {A : Type} {k : ℕ} (p : ZoneProgram A k) (valid : p.Valid)
    (x : p.Control) (path : ControlPath p.Control A k) :
    (compileZoneProgram p valid).pathWeight (controlIndex p x) (mapControls (controlIndex p) path) =
      completeControlWeight p x path := by
  let E := controlIndex p
  induction path generalizing x with
  | nil =>
    change finishControl p (E.symm (E x)) = 1*finishControl p x
    rw [Equiv.symm_apply_apply,one_mul]
  | cons a path ih =>
    rcases a with ⟨y,c⟩
    have point : (compileZoneProgram p valid).step (E x) (E y) c = stepControl p x y c := by
      change stepControl p (E.symm (E x)) (E.symm (E y)) c = _
      rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    change (compileZoneProgram p valid).step (E x) (E y) c *
          (compileZoneProgram p valid).pathWeight (E y) (mapControls (controlIndex p) path) =
      completeControlWeight p x ((y,c)::path)
    rw [point,ih,completeControlWeight_cons]

private def compiledPath {A : Type} {k : ℕ} (p : ZoneProgram A k) (valid : p.Valid) (t : p.Trace) :
    MachinePath (compileZoneProgram p valid) := mapControls (controlIndex p) (encodeControlPath p t)

private theorem compiled_trace_weight {A : Type} {k : ℕ} (p : ZoneProgram A k) (valid : p.Valid)
    (t : p.Trace) :
    (compileZoneProgram p valid).pathWeight (compileZoneProgram p valid).first (compiledPath p valid t) =
      p.traceWeight t := by
  exact (compiled_path_weight p valid (firstControl p) (encodeControlPath p t)).trans (encodeControlPath_weight p t)

private theorem compiled_trace_words {A : Type} {k : ℕ} (p : ZoneProgram A k) (valid : p.Valid)
    (t : p.Trace) : (compileZoneProgram p valid).pathWords (compiledPath p valid t) = p.traceWords t := by
  funext i
  change emittedAt i (mapControls (controlIndex p) (encodeControlPath p t)) = _
  exact (emittedAt_map i (controlIndex p) _).trans (encodeControlPath_words p t i)

private theorem compiled_trace_covers {A : Type} {k : ℕ} (p : ZoneProgram A k) (valid : p.Valid)
    (r : MachinePath (compileZoneProgram p valid))
    (positive : 0 < (compileZoneProgram p valid).pathWeight (compileZoneProgram p valid).first r) :
    r ∈ Set.range (compiledPath p valid) := by
  let E := controlIndex p
  let unindexed := mapControls E.symm r
  have restore : mapControls E unindexed = r := by
    change ControlPath (Fin (@Fintype.card _ (controlFintype p))) A k at r
    change mapControls E (mapControls E.symm r) = r
    simp [mapControls,List.map_map,Function.comp_def]
  have within : 0 < completeControlWeight p (firstControl p) unindexed := by
    have eq := compiled_path_weight p valid (firstControl p) unindexed
    change (compileZoneProgram p valid).pathWeight (compileZoneProgram p valid).first (mapControls E unindexed) = _ at eq
    have substPath := congrArg (fun path : ControlPath (Fin (@Fintype.card _ (controlFintype p))) A k =>
      (compileZoneProgram p valid).pathWeight (compileZoneProgram p valid).first path) restore
    exact (substPath.symm.trans eq) ▸ positive
  obtain ⟨t,same⟩ := encodeControlPath_covers p valid unindexed within
  exact ⟨t,(congrArg (mapControls E) same).symm.trans restore⟩

/-- Compiling the finite program preserves its normalized law on the leaf words. -/
theorem compileZoneProgram_realizes {A : Type} [DecidableEq A] {k : ℕ}
    (p : ZoneProgram A k) (valid : p.Valid) : (compileZoneProgram p valid).Realizes p.emittedLaw := by
  let H := compileZoneProgram p valid
  let E := compiledPath p valid
  let weight := H.pathWeight H.first
  have injective : Function.Injective E :=
    (mapControls_injective (controlIndex p) (controlIndex p).injective).comp (encodeControlPath_injective p)
  have vanish (r : MachinePath H) (absent : r ∉ Set.range E) : weight r = 0 := by
    have nn := singlePath_nonnegative H H.first r
    by_contra nonzero
    have pos : 0 < weight r := lt_of_le_of_ne nn (fun eq => nonzero eq.symm)
    exact absent (compiled_trace_covers p valid r pos)
  have observed := (ZoneProgram.trace_probability p valid).2
  have massEq : weight ∘ E = p.traceWeight := funext (compiled_trace_weight p valid)
  refine ⟨(injective.hasSum_iff vanish).mp (massEq.symm ▸ observed),?_⟩
  funext v
  let counted (r : MachinePath H) := if H.pathWords r = v then weight r else 0
  have support : Function.support counted ⊆ Set.range E := by
    intro r hn
    by_contra absent
    have zero := vanish r absent
    exact hn (by simp [counted,zero])
  have usingAllPaths := injective.tsum_eq support
  have emitted (z : p.Trace) : counted (E z) = if p.traceWords z = v then p.traceWeight z else 0 := by
    unfold counted
    rw [show H.pathWords (E z) = p.traceWords z from compiled_trace_words p valid z,
      show weight (E z) = p.traceWeight z from compiled_trace_weight p valid z]
  simp_rw [emitted] at usingAllPaths
  exact usingAllPaths.symm

/-- The compiled finite single-zone machine has exactly the rooted TKF91 word law. -/
theorem existsSingleZoneHMM {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (t : Tree k) (p : Parameters A) (c : ℝ) (ht : t.Valid) (hp : p.Valid) (hc : 0 ≤ c) :
    ∃ h : SingleZoneHMM A k, h.Realizes (zoneMass t p c) := by
  let P := zoneProgram p c t
  have controlled := zoneProgram_valid p hp c hc t ht.2.2.2
  exact ⟨compileZoneProgram P controlled,
    zoneProgram_matches_zoneMass p hp c hc t ht ▸ compileZoneProgram_realizes P controlled⟩

end FastFlank
