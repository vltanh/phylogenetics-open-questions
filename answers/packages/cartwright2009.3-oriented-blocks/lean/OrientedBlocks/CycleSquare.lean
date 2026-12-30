module

public import OrientedBlocks.Square

set_option autoImplicit false

@[expose] public section

noncomputable section
namespace OrientedBlocks
open Finset
open scoped Classical
open Filter Topology

variable {σ : Type} {b : Parameters} {m : ℕ}

theorem ancestor_decomp (em : Emissions σ) (hm : minSupport b.deletion m) :
    decomposes em m (b.p 0*b.p 1*b.deletion m) (ancestorWeight b em) := by
  refine ⟨fun i j => if i = 0 then
      if j = 0 then (1-b.p 0)*(1-b.p 1) else (1-b.p 0)*b.p 1*b.deletion j
    else if j = 0 then b.p 0*(1-b.p 1)*b.deletion i else 0,?_⟩
  have h0 : 0 ≠ m := hm.1.ne
  rintro ⟨_|⟨x,xs⟩,_|⟨y,ys⟩⟩ hx hy <;>
    simp [ancestorWeight,residual,independentWord,diagonal,wordWeight,h0,sharedWord]
  change xs.length + 1 ≤ m at hx
  by_cases h : xs.length = ys.length
  · rcases hx.eq_or_lt with h' | h'
    · simp [←h,h']
    · simp [←h,h'.ne,hm.2.2 _ h']
  · have hn : ¬ (xs.length + 1 = m ∧ ys.length + 1 = m) := by omega
    simp [h,hn]

theorem first_decomp (b : Parameters) (em : Emissions σ) (m : ℕ) :
    decomposes em m 0 (firstInsertWeight b em) := by
  refine ⟨fun i j => if j = 0 then
    if i = 0 then 1-b.u 0 else b.u 0*b.insertion i else 0,?_⟩
  rintro ⟨_|_,_|_⟩ _ _ <;> simp [firstInsertWeight,insertWeight,residual,independentWord,
    diagonal,wordWeight]

theorem second_decomp (b : Parameters) (em : Emissions σ) (m : ℕ) :
    decomposes em m 0 (secondInsertWeight b em) := by
  refine ⟨fun i j => if i = 0 then
    if j = 0 then 1-b.u 1 else b.u 1*b.insertion j else 0,?_⟩
  rintro ⟨_|_,_|_⟩ _ _ <;> simp [secondInsertWeight,insertWeight,residual,independentWord,
    diagonal,wordWeight]

theorem cycle_decomp (em : Emissions σ) (hm : minSupport b.deletion m) :
    decomposes em m (sharedCycle b m) (cycleWeight b em) := by
  have hs := convolve_decomp hm.1 (convolve_decomp hm.1 (ancestor_decomp em hm)
    (first_decomp b em m)) (second_decomp b em m)
  simpa [sharedCycle,cycleWeight,firstInsertWeight,secondInsertWeight,insertWeight] using hs

theorem empty_decomp (em : Emissions σ) (m : ℕ) : decomposes em m 0 emptyWeight := by
  refine ⟨fun i j => if i + j = 0 then 1 else 0,?_⟩
  rintro ⟨_|_,_|_⟩ _ _ <;> simp [emptyWeight,residual,independentWord,diagonal,wordWeight]

theorem cycle_silent (b : Parameters) (em : Emissions σ) :
    cycleWeight b em ([],[]) = bothSilent b := by
  simp [cycleWeight,convolve_empty,ancestorWeight,firstInsertWeight,secondInsertWeight,
    insertWeight,bothSilent]

theorem repeat_silent (b : Parameters) (em : Emissions σ) (n : ℕ) :
    repeatedCycles (cycleWeight b em) n ([],[]) = bothSilent b ^ n := by
  induction n with
  | zero => simp [repeatedCycles,emptyWeight]
  | succ n ih => rw [repeatedCycles,convolve_empty,cycle_silent,ih,pow_succ]

theorem repeat_decomp (em : Emissions σ) (hm : minSupport b.deletion m) (n : ℕ) :
    decomposes em m (sharedCoeff b m n) (repeatedCycles (cycleWeight b em) n) := by
  induction n with
  | zero => simpa [sharedCoeff,repeatedCycles] using empty_decomp em m
  | succ n ih =>
    have h := convolve_decomp hm.1 ih (cycle_decomp em hm)
    rw [repeat_silent,cycle_silent] at h
    have e : sharedCoeff b m (n+1) =
        bothSilent b ^ n * sharedCycle b m + sharedCoeff b m n * bothSilent b := by
      cases n <;> simp [sharedCoeff,pow_succ]
      ring
    rw [e,repeatedCycles]
    exact h
end OrientedBlocks
