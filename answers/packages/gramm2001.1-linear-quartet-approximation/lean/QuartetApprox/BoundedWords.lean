module
public import QuartetApprox.FiniteControl
public import QuartetApprox.MachineLemmas
@[expose] public section
namespace QuartetApprox
noncomputable section

abbrev BoundedWord (N : Nat) := {xs : List Bool // xs.length ≤ N}

noncomputable instance (N : Nat) : Fintype (BoundedWord N) :=
  Fintype.ofSurjective
    (fun p : (Σ n : Fin (N+1), Fin n.val → Bool) =>
      (⟨List.ofFn p.2, by simpa using Nat.le_of_lt_succ p.1.isLt⟩ : BoundedWord N))
    (by
      rintro ⟨xs, hxs⟩
      refine ⟨⟨⟨xs.length, by omega⟩, fun i => xs[i]⟩, ?_⟩
      apply Subtype.ext
      simp)

inductive WordState (N L : Nat) where
  | read (acc : BoundedWord N)
  | emit (remaining : BoundedWord L) (total : Fin (L+1))
  | rewind (remaining : Fin (L+1))
  deriving DecidableEq, Fintype

/-- A finite lookup table is implemented by real tape transitions. The input
is scanned without mutation; output is written after it and the head returns
to the first output symbol. This handles the finite exact exceptions in the
approximation construction. -/
noncomputable def wordLookup (N L : Nat) (f : BoundedWord N → BoundedWord L) :
    FiniteControl (WordState N L) where
  start := .read ⟨[], by simp⟩
  transition q symbol := match q with
    | .read acc => match symbol with
      | .bit b =>
        if h : acc.val.length < N then
          some (.read ⟨acc.val++[b], by simpa using h⟩, .bit b, true)
        else none
      | .blank =>
        let out := f acc
        some (.emit out ⟨out.val.length, by omega⟩, .blank, true)
    | .emit remaining total => match hrem : remaining.val with
      | [] =>
        if h : total.val=0 then none
        else some (.rewind ⟨total.val-1, by omega⟩, .blank, false)
      | b::bs =>
        some (.emit ⟨bs, by have hh := remaining.property; rw [hrem] at hh; simp only [List.length_cons] at hh; omega⟩ total, .bit b, true)
    | .rewind remaining =>
      if h : remaining.val=0 then none
      else some (.rewind ⟨remaining.val-1, by omega⟩, symbol, false)

namespace wordLookup

/-- Scanning a finite input has exactly one tape step per input bit. -/
theorem scan (N L : Nat) (f : BoundedWord N → BoundedWord L)
    (acc : BoundedWord N) (rest : List Bool) (bound : acc.val.length+rest.length ≤ N)
    (fuel : Nat) (left : List Symbol) :
    (wordLookup N L f).run (rest.length+fuel)
      ⟨.read acc, left, (rest.map Symbol.bit).headD .blank, (rest.map Symbol.bit).tail⟩ =
    (wordLookup N L f).run fuel
      ⟨.read ⟨acc.val++rest, by simpa using bound⟩,
        rest.reverse.map Symbol.bit++left, .blank, []⟩ := by
  induction rest generalizing acc left with
  | nil => simp
  | cons b bs ih =>
    have hlt : acc.val.length < N := by simp only [List.length_cons] at bound; omega
    have hbound : (acc.val++[b]).length+bs.length ≤ N := by simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using bound
    simpa [List.length_cons, Nat.succ_add, FiniteControl.run, wordLookup, hlt,
      List.reverse_cons, List.map_append, List.append_assoc] using
      ih ⟨acc.val++[b], by simp; omega⟩ hbound (Symbol.bit b::left)

/-- Writing a bounded output takes one step per emitted bit. -/
theorem emit (N L : Nat) (f : BoundedWord N → BoundedWord L)
    (remaining : BoundedWord L) (total : Fin (L+1))
    (fuel : Nat) (left : List Symbol) :
    (wordLookup N L f).run (remaining.val.length+fuel)
      ⟨.emit remaining total, left, .blank, []⟩ =
    (wordLookup N L f).run fuel
      ⟨.emit ⟨[], by simp⟩ total, remaining.val.reverse.map Symbol.bit++left, .blank, []⟩ := by
  rcases remaining with ⟨xs, hxs⟩
  induction xs generalizing left with
  | nil => simp
  | cons b bs ih =>
    have hbs : bs.length ≤ L := by simp only [List.length_cons] at hxs; omega
    simpa [List.length_cons, Nat.succ_add, FiniteControl.run, wordLookup,
      List.reverse_cons, List.map_append, List.append_assoc] using
      ih (Symbol.bit b::left) hbs

/-- Moving left over a fixed word restores its order in the output. -/
theorem rewind (N L : Nat) (f : BoundedWord N → BoundedWord L)
    (pre : List Bool) (bound : pre.length ≤ L) (b : Bool)
    (left right : List Symbol) :
    (wordLookup N L f).run (pre.length+1)
      ⟨.rewind ⟨pre.length, by omega⟩,
        pre.reverse.map Symbol.bit++left, .bit b, right⟩ =
      some (pre++b::bits right) := by
  induction pre using List.reverseRecOn generalizing b right with
  | nil => simp [FiniteControl.run, wordLookup, bits]
  | append_singleton pre a ih =>
    have hpre : pre.length ≤ L := by simp only [List.length_append, List.length_singleton] at bound; omega
    have hp : pre.length+1 ≠ 0 := by omega
    simpa [List.length_append, List.length_singleton, List.reverse_append,
      List.map_append, FiniteControl.run, wordLookup, bits, List.append_assoc] using
      ih hpre a (Symbol.bit b::right)

/-- Returning from the end of the emitted word takes exactly its length
plus one halting test. -/
theorem finish (N L : Nat) (f : BoundedWord N → BoundedWord L)
    (out : BoundedWord L) (left : List Symbol) :
    (wordLookup N L f).run (out.val.length+1)
      ⟨.emit ⟨[], by simp⟩ ⟨out.val.length, by omega⟩,
        out.val.reverse.map Symbol.bit++left, .blank, []⟩ = some out.val := by
  rcases out with ⟨xs, hxs⟩
  cases xs using List.reverseRecOn with
  | nil => simp [FiniteControl.run, wordLookup, bits]
  | append_singleton pre b =>
    have hpre : pre.length ≤ L := by simp at hxs; omega
    simpa [List.length_append, List.length_singleton, List.reverse_append,
      FiniteControl.run, wordLookup, bits, List.map_append, List.append_assoc] using
      rewind N L f pre hpre b left [Symbol.blank]

/-- Exact runtime of bounded lookup, including output-head restoration. -/
theorem complete (N L : Nat) (f : BoundedWord N → BoundedWord L)
    (input : BoundedWord N) :
    (wordLookup N L f).run (input.val.length+2*(f input).val.length+2)
      ⟨(wordLookup N L f).start, [], (input.val.map Symbol.bit).headD .blank,
        (input.val.map Symbol.bit).tail⟩ = some (f input).val := by
  have hs := scan N L f ⟨[], by simp⟩ input.val (by simpa using input.property)
    (2*(f input).val.length+2) []
  simp only [List.nil_append, List.append_nil] at hs
  change (wordLookup N L f).run (input.val.length+(2*(f input).val.length+2))
    ⟨.read ⟨[], by simp⟩, [], (input.val.map Symbol.bit).headD .blank, (input.val.map Symbol.bit).tail⟩ = _
  rw [hs]
  change (wordLookup N L f).run (2*(f input).val.length+2)
    ⟨.read input, input.val.reverse.map Symbol.bit, .blank, []⟩ = _
  let out := f input
  have he := emit N L f out ⟨out.val.length, by omega⟩
    (out.val.length+1) (Symbol.blank::input.val.reverse.map Symbol.bit)
  have hsum : 2*out.val.length+1 = out.val.length+(out.val.length+1) := by omega
  change (wordLookup N L f).run ((2*out.val.length+1)+1) _ = _
  simp only [FiniteControl.run, wordLookup]
  change (wordLookup N L f).run (2*out.val.length+1)
    ⟨.emit out ⟨out.val.length, by omega⟩, .blank::input.val.reverse.map Symbol.bit,
      .blank, []⟩ = _
  rw [hsum, he]
  exact finish N L f out (Symbol.blank::input.val.reverse.map Symbol.bit)

/-- Finite tables are realized by the original finite-state tape model, with
one uniform constant bound for all bounded input words. -/
theorem executes (N L : Nat) (f : BoundedWord N → BoundedWord L)
    (input : BoundedWord N) :
    QuartetApprox.executes (wordLookup N L f).compile input.val (f input).val (N+2*L+2) := by
  have h := complete N L f input
  have hc : QuartetApprox.executes (wordLookup N L f).compile input.val (f input).val
      (input.val.length+2*(f input).val.length+2) :=
    FiniteControl.executes_of_run _ _ _ _ h
  apply run_add_fuel (extra := N+2*L+2-(input.val.length+2*(f input).val.length+2)) at hc
  simpa only [QuartetApprox.executes, Nat.add_sub_of_le (by have hi := input.property; have ho := (f input).property; omega :
    input.val.length+2*(f input).val.length+2 ≤ N+2*L+2)] using hc

end wordLookup
end
end QuartetApprox
