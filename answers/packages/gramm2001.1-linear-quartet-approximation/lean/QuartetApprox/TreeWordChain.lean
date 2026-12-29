module
public import QuartetApprox.MachineWordRuns
@[expose] public section
namespace QuartetApprox.WordProgram

def ChainControl (Q : Type) : Nat → Type
  | 0 => Unit
  | n+1 => SequenceState Q (ChainControl Q n)

theorem chainControl_finite {Q : Type} [Finite Q] (n : Nat) : Finite (ChainControl Q n) := by
  induction n with
  | zero => exact inferInstanceAs (Finite Unit)
  | succ n ih =>
      letI : Finite (ChainControl Q n) := ih
      letI : Fintype Q := Fintype.ofFinite Q
      letI : Fintype (ChainControl Q n) := Fintype.ofFinite (ChainControl Q n)
      exact inferInstanceAs (Finite (SequenceState Q (ChainControl Q n)))

instance {Q : Type} [Finite Q] (n : Nat) : Finite (ChainControl Q n) := chainControl_finite n

noncomputable instance {Q : Type} [Finite Q] (n : Nat) : Fintype (ChainControl Q n) :=
  Fintype.ofFinite (ChainControl Q n)

def chain {K : Nat} {A Q : Type} (P : A → WordProgram K Q) :
    (xs : List A) → WordProgram K (ChainControl Q xs.length)
  | [] => {start := (),code := fun _ => .halt}
  | x::xs => sequence (P x) (chain P xs)

theorem chain_runs {K : Nat} {A Q X : Type} (P : A → WordProgram K Q)
    (next : A → X → X) (Code : X → RegisterFile K → Prop) (budget : Nat)
    (step : ∀ a x r,Code x r → (P a).Runs budget r (Code (next a x)))
    (xs : List A) (x : X) (r : RegisterFile K) (hx : Code x r) :
    (chain P xs).Runs (xs.length*(budget+1)+1) r
      (Code (xs.foldl (fun x a => next a x) x)) := by
  induction xs generalizing x r with
  | nil => exact ⟨⟨(),r⟩,rfl,hx⟩
  | cons a xs ih =>
      have hfirst := step a x r hx
      have hj := runs_sequence (P a) (chain P xs) budget (xs.length*(budget+1)+1) r
        (Code (xs.foldl (fun x a => next a x) (next a x)))
        (hfirst.post (fun middle hm => ih _ middle hm))
      simpa only [chain,List.length_cons,List.foldl_cons,ChainControl,
        show (xs.length+1)*(budget+1)+1=budget+(xs.length*(budget+1)+1)+1 by ring] using hj

theorem chain_runs_mem {K : Nat} {A Q X : Type} (P : A → WordProgram K Q)
    (next : A → X → X) (Code : X → RegisterFile K → Prop) (budget : Nat)
    (xs : List A) (step : ∀ a∈xs,∀ x r,Code x r → (P a).Runs budget r (Code (next a x)))
    (x : X) (r : RegisterFile K) (hx : Code x r) :
    (chain P xs).Runs (xs.length*(budget+1)+1) r
      (Code (xs.foldl (fun x a => next a x) x)) := by
  induction xs generalizing x r with
  | nil => exact ⟨⟨(),r⟩,rfl,hx⟩
  | cons a xs ih =>
      have hfirst := step a (List.mem_cons_self) x r hx
      have hj := runs_sequence (P a) (chain P xs) budget (xs.length*(budget+1)+1) r
        (Code (xs.foldl (fun x a => next a x) (next a x)))
        (hfirst.post (fun middle hm => ih (by
          intro a ha; exact step a (List.mem_cons_of_mem _ ha)) _ middle hm))
      simpa only [chain,List.length_cons,List.foldl_cons,ChainControl,
        show (xs.length+1)*(budget+1)+1=budget+(xs.length*(budget+1)+1)+1 by ring] using hj

end QuartetApprox.WordProgram
