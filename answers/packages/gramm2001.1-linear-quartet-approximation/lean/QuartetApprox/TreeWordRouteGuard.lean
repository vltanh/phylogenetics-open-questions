module
public import QuartetApprox.TreeWordRouteReady
public import QuartetApprox.TreeWordScoreGuard
@[expose] public section
namespace QuartetApprox.TreeWordRouteGuard
open WordProgram TreeWordScoreGuard
open TreeWordRelabel (unary)
open TreeWordTripleData (StrictTriple)
set_option maxRecDepth 6000
set_option synthInstance.maxSize 20000

structure Environment (classes : List (Fin 3)) (values : Fin 3 → Nat) (reference : Registers) : Prop where
  bound : ∀ i,values i<classes.length
  array : reference 15=encodeWords (TreeWordClassAt.words classes)
  saved : ∀ i,reference (TreeWordRouteBody.coordinateSlots i)=unary (values i)

def writes := TreeWordRouteBody.writes ∪ ({29,30,31} : Finset (Fin 32))
def Result (S : Nat) (reference : Registers) (source acc : List Bool) (r : Registers) : Prop :=
  StreamFrame writes r reference ∧ StreamSmall S (18 : Fin 32) 20 r ∧ r 18=source ∧ r 20=acc

def inner := compareGuard (comparisonSlots 2 3) .lt TreeWordRouteReady.program (haltProgram 31)
def program := compareGuard (comparisonSlots 1 2) .lt inner (haltProgram 31)

theorem good_small (S : Nat) (reference r : Registers) (small : StreamSmall S (18 : Fin 32) 20 reference)
    (h : Good S reference r) : StreamSmall S (18 : Fin 32) 20 r := by
  intro j h18 h20
  by_cases h29 : j=29
  · simpa only [h29] using h.2.1
  by_cases h30 : j=30
  · simpa only [h30] using h.2.2.1
  by_cases h31 : j=31
  · simpa only [h31] using h.2.2.2
  rw [h.1 j h29 h30 h31]
  exact small j h18 h20

theorem good_frame (S : Nat) (reference r : Registers) (h : Good S reference r) :
    StreamFrame writes r reference := by
  intro j hout
  have hn : j≠29 ∧ j≠30 ∧ j≠31 := by
    refine ⟨?_,?_,?_⟩
    all_goals intro he; subst j; exact hout (by decide)
  exact h.1 j hn.1 hn.2.1 hn.2.2

theorem body_runs (classes : List (Fin 3)) (values : Fin 3 → Nat) (reference r : Registers)
    (env : Environment classes values reference) (S : Nat) (small : StreamSmall S (18 : Fin 32) 20 reference)
    (h : Good S reference r) (value : Fin 3) (tail : List Bool)
    (source : reference 18=tagBits value++tail) :
    TreeWordRouteReady.program.Runs (330*(S+1)) r
      (Result S reference tail ((TreeWordRouteBody.emits classes values env.bound value).reverse++reference 20)) := by
  have hf (j : Fin 32) (hj : j.val<29) : r j=reference j :=
    h.1 j (by intro he; subst j; simp at hj) (by intro he; subst j; simp at hj)
      (by intro he; subst j; simp at hj)
  have saved (i : Fin 3) : r (TreeWordRouteBody.coordinateSlots i)=unary (values i) := by
    have hi : (TreeWordRouteBody.coordinateSlots i).val<29 := by fin_cases i <;> decide
    exact (hf _ hi).trans (env.saved i)
  have hr := TreeWordRouteReady.runs classes values env.bound value tail r S
    (good_small S reference r small h) ((hf 15 (by decide)).trans env.array) saved
    ((hf 18 (by decide)).trans source)
  exact hr.post (by
    intro final hp
    refine ⟨?_,hp.2.1,hp.2.2.1,?_⟩
    · intro j hout
      have hb : j∉TreeWordRouteBody.writes := fun hj => hout (Finset.mem_union_left _ hj)
      exact (hp.1 j hb).trans (good_frame S reference r h j hout)
    · simpa only [hf 20 (by decide)] using hp.2.2.2)

theorem halt_runs (S : Nat) (reference r : Registers) (small : StreamSmall S (18 : Fin 32) 20 reference)
    (h : Good S reference r) (budget : Nat) (positive : 1 ≤ budget) :
    (haltProgram 31).Runs budget r (Result S reference (reference 18) (reference 20)) := by
  have hh : (haltProgram 31).Runs 1 r (Result S reference (reference 18) (reference 20)) :=
    ⟨⟨(),r⟩,rfl,good_frame S reference r h,good_small S reference r small h,
      h.1 18 (by decide) (by decide) (by decide),h.1 20 (by decide) (by decide) (by decide)⟩
  exact hh.mono positive

theorem values_small (classes : List (Fin 3)) (values : Fin 3 → Nat) (reference : Registers)
    (env : Environment classes values reference) (S : Nat) (small : StreamSmall S (18 : Fin 32) 20 reference)
    (i : Fin 3) : values i ≤ S := by
  have hi18 : TreeWordRouteBody.coordinateSlots i≠18 := by fin_cases i <;> decide
  have hi20 : TreeWordRouteBody.coordinateSlots i≠20 := by fin_cases i <;> decide
  have hs := small _ hi18 hi20
  rw [env.saved i,TreeWordRelabel.unary_length] at hs
  exact hs

theorem inner_runs (classes : List (Fin 3)) (values : Fin 3 → Nat) (reference r : Registers)
    (env : Environment classes values reference) (S : Nat) (small : StreamSmall S (18 : Fin 32) 20 reference)
    (h : Good S reference r) (value : Fin 3) (tail : List Bool)
    (source : values 1<values 2 → reference 18=tagBits value++tail) :
    inner.Runs (356*(S+1)) r
      (Result S reference (if values 1<values 2 then tail else reference 18)
        (if values 1<values 2 then (TreeWordRouteBody.emits classes values env.bound value).reverse++reference 20 else reference 20)) := by
  have he := values_small classes values reference env S small
  have hy : r 2=unary (values 1) := (h.1 2 (by decide) (by decide) (by decide)).trans (env.saved 1)
  have hz : r 3=unary (values 2) := (h.1 3 (by decide) (by decide) (by decide)).trans (env.saved 2)
  have hr : inner.Runs (26*(S+1)+330*(S+1)) r
      (Result S reference (if values 1<values 2 then tail else reference 18)
        (if values 1<values 2 then (TreeWordRouteBody.emits classes values env.bound value).reverse++reference 20 else reference 20)) := by
    refine guard_runs S (values 1) (values 2) 2 3 comparisonSlots_indices.2.1 reference r h hy hz
      (he 1) (he 2) .lt _ _ (330*(S+1)) _ ?_ ?_
    · intro hf r' hg
      have hl := (compareTerminal_lt _ (values 1) (values 2)).mp hf
      simpa only [hl,ite_true] using body_runs classes values reference r' env S small hg value tail (source hl)
    · intro hf r' hg
      have hl : ¬values 1<values 2 := fun hl => hf ((compareTerminal_lt _ _ _).mpr hl)
      simpa only [hl,ite_false] using halt_runs S reference r' small hg (330*(S+1)) (by omega)
  exact hr.mono (by omega)

theorem triple_runs (classes : List (Fin 3)) (values : Fin 3 → Nat) (reference r : Registers)
    (env : Environment classes values reference) (S : Nat) (small : StreamSmall S (18 : Fin 32) 20 reference)
    (h : Good S reference r) (value : Fin 3) (tail : List Bool)
    (source : StrictTriple (values 0) (values 1) (values 2) → reference 18=tagBits value++tail) :
    program.Runs (400*(S+1)) r
      (Result S reference (if StrictTriple (values 0) (values 1) (values 2) then tail else reference 18)
        (if StrictTriple (values 0) (values 1) (values 2) then
          (TreeWordRouteBody.emits classes values env.bound value).reverse++reference 20 else reference 20)) := by
  have he := values_small classes values reference env S small
  have hx : r 1=unary (values 0) := (h.1 1 (by decide) (by decide) (by decide)).trans (env.saved 0)
  have hy : r 2=unary (values 1) := (h.1 2 (by decide) (by decide) (by decide)).trans (env.saved 1)
  have hr : program.Runs (26*(S+1)+356*(S+1)) r
      (Result S reference (if StrictTriple (values 0) (values 1) (values 2) then tail else reference 18)
        (if StrictTriple (values 0) (values 1) (values 2) then
          (TreeWordRouteBody.emits classes values env.bound value).reverse++reference 20 else reference 20)) := by
    refine guard_runs S (values 0) (values 1) 1 2 comparisonSlots_indices.1 reference r h hx hy
      (he 0) (he 1) .lt _ _ (356*(S+1)) _ ?_ ?_
    · intro hf r' hg
      have hl := (compareTerminal_lt _ (values 0) (values 1)).mp hf
      have hi := inner_runs classes values reference r' env S small hg value tail (fun last => source ⟨hl,last⟩)
      simpa only [StrictTriple,hl,true_and,inner] using hi
    · intro hf r' hg
      have hl : ¬values 0<values 1 := fun hl => hf ((compareTerminal_lt _ _ _).mpr hl)
      simpa only [StrictTriple,hl,false_and,ite_false] using halt_runs S reference r' small hg (356*(S+1)) (by omega)
  exact hr.mono (by omega)

theorem program_finite : Finite (Control program) := by infer_instance

end QuartetApprox.TreeWordRouteGuard
