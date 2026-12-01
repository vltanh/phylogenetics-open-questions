module
public import QuartetApprox.Relabeling
@[expose] public section
namespace QuartetApprox

def readUnary : List Bool → Option (Nat × List Bool)
  | [] => none
  | false::rest => some (0,rest)
  | true::rest =>
    match readUnary rest with
    | none => none
    | some (n,tail) => some (n+1,tail)

def parseOutputTree : Nat → List Bool → Option (Tree Nat × List Bool)
  | 0, _ => none
  | _+1, [] => none
  | _+1, true::rest =>
    match readUnary rest with
    | none => none
    | some (x,tail) => some (.tip x,tail)
  | fuel+1, false::rest =>
    match parseOutputTree fuel rest with
    | none => none
    | some (l,tail) =>
      match parseOutputTree fuel tail with
      | none => none
      | some (r,remaining) => some (.fork l r,remaining)

def decodeOutput (input : List Bool) : Option (Tree Nat) :=
  match parseOutputTree input.length input with
  | none => none
  | some (t,rest) => if rest=[] then some t else none

theorem readUnary_code (n : Nat) (rest : List Bool) :
    readUnary (List.replicate n true++false::rest)=some (n,rest) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ,List.cons_append,readUnary,ih]

/-- The parser consumes exactly one original outputCode and preserves every
remaining bit of a caller's stream. -/
theorem parseOutputTree_code (t : Tree Nat) (rest : List Bool) (fuel : Nat)
    (enough : (outputCode t).length≤ fuel) : parseOutputTree fuel (outputCode t++rest)=some (t,rest) := by
  induction t generalizing fuel rest with
  | tip x =>
    cases fuel with
    | zero => simp [outputCode] at enough
    | succ fuel => simp only [outputCode,List.cons_append,List.append_assoc,parseOutputTree,readUnary_code,List.nil_append]
  | fork l r hl hr =>
    cases fuel with
    | zero => simp [outputCode] at enough
    | succ fuel =>
      have hlen : (outputCode l).length+(outputCode r).length+1≤ fuel+1 := by simpa [outputCode] using enough
      have hlens : (outputCode l).length≤ fuel ∧ (outputCode r).length≤ fuel := by omega
      simp only [outputCode,List.cons_append,List.append_assoc,parseOutputTree,
        hl (outputCode r++rest) fuel hlens.1,hr rest fuel hlens.2]

@[simp] theorem decodeOutput_code (t : Tree Nat) : decodeOutput (outputCode t)=some t := by
  unfold decodeOutput
  have h : parseOutputTree (outputCode t).length (outputCode t)=some (t,[]) := by
    simpa using parseOutputTree_code t [] (outputCode t).length le_rfl
  rw [h]
  rfl

theorem outputCode_length_add_one (n : Nat) (t : Tree Nat)
    (cover : ∀ x∈labels t, x< n) : (outputCode t).length+1≤(labels t).length*(n+3) := by
  induction t with
  | tip x =>
    have hx := cover x (by simp [labels])
    simp only [outputCode,labels,List.length_cons,List.length_nil,List.length_append,List.length_replicate]
    omega
  | fork l r hl hr =>
    have hleft := hl (fun x hx => cover x (List.mem_append_left _ hx))
    have hright := hr (fun x hx => cover x (List.mem_append_right _ hx))
    simp only [outputCode,labels,List.length_cons,List.length_append]
    nlinarith

/-- Original onLabels outputs have a quadratic bound in the explicit unary
leaf-set size, including every unary leaf label and every fork marker. -/
theorem outputCode_polynomial (n : Nat) (t : Tree Nat) (valid : onLabels n t) :
    (outputCode t).length≤3*(n+1)^2 := by
  have hbound := outputCode_length_add_one n t (fun x hx => List.mem_range.mp (valid.mem_iff.mp hx))
  have hlen : (labels t).length=n := by simpa using valid.length_eq
  rw [hlen] at hbound
  nlinarith

end QuartetApprox
