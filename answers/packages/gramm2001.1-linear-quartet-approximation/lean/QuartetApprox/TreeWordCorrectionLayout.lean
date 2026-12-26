module
public import QuartetApprox.TreeWordCorrectionData
@[expose] public section
namespace QuartetApprox.TreeWordCorrection
open WordProgram
variable {K : Nat}

theorem compareSlots_injective {l : Layout K} {source : EditSource K}
    (h : WellFormed l [source]) (different : l.query≠source.1) : Function.Injective (compareSlots l source) := by
  have xclean := (h.sources_clean source (by simp)).1
  have q0 := clean_ne_scratch h.query_clean 0
  have q1 := clean_ne_scratch h.query_clean 1
  have q2 := clean_ne_scratch h.query_clean 2
  have x0 := clean_ne_scratch xclean 0
  have x1 := clean_ne_scratch xclean 1
  have x2 := clean_ne_scratch xclean 2
  have s01 := h.scratch_injective.ne (show (0 : Fin 3)≠1 by decide)
  have s02 := h.scratch_injective.ne (show (0 : Fin 3)≠2 by decide)
  have s12 := h.scratch_injective.ne (show (1 : Fin 3)≠2 by decide)
  intro i j he
  fin_cases i <;> fin_cases j <;> simp_all [compareSlots]

theorem copySlots_injective {l : Layout K} {source : EditSource K}
    (h : WellFormed l [source]) : Function.Injective (copySlots l source) := by
  have eclean := (h.sources_clean source (by simp)).2
  have el := clean_ne_location eclean
  have et := clean_ne_scratch eclean 2
  have lt := h.location_scratch 2
  intro i j he
  fin_cases i <;> fin_cases j <;> simp_all [copySlots]

theorem copy_bound (slot : Fin 3 → Fin (K+1)) (r : RegisterFile K) (S : Nat)
    (small : WordBound S r) : WordBound S (copyRegisters slot r) := by
  exact (small.update _ _ _ [] (by simp)).update _ _ _ (r (slot 0)) (small (slot 0))

theorem output_frame (l : Layout K) (source : EditSource K) (x y : Nat) (r : RegisterFile K) :
    StreamFrame (writes l) (output l source x y r) r := by
  intro j hj
  have loc := clean_ne_location hj
  have s0 := clean_ne_scratch hj 0
  have s1 := clean_ne_scratch hj 1
  have s2 := clean_ne_scratch hj 2
  unfold output
  split_ifs
  · exact copyRegisters_frame (copySlots l source) r j loc s2
  · exact (copyRegisters_frame (copySlots l source) _ j loc s2).trans
      (UnaryCompare.compareRegisters_frame (compareSlots l source) x y r j s0 s1 s2)
  · exact UnaryCompare.compareRegisters_frame (compareSlots l source) x y r j s0 s1 s2

theorem output_bound (l : Layout K) (source : EditSource K) (x y S : Nat) (r : RegisterFile K)
    (small : WordBound S r) (query : r l.query=List.replicate x true)
    (sourceX : r source.1=List.replicate y true) : WordBound S (output l source x y r) := by
  have hx : x≤S := by simpa only [query,List.length_replicate] using small l.query
  have hy : y≤S := by simpa only [sourceX,List.length_replicate] using small source.1
  have comp := compareRegisters_size (compareSlots l source) x y S r small hx hy
  unfold output
  split_ifs
  · exact copy_bound (copySlots l source) r S small
  · exact copy_bound (copySlots l source) _ S comp
  · exact comp

theorem output_location {l : Layout K} {source : EditSource K}
    (h : WellFormed l [source]) (x y e old : Nat) (r : RegisterFile K)
    (query : r l.query=List.replicate x true) (sourceX : r source.1=List.replicate y true)
    (edge : r source.2=List.replicate e true) (location : r l.location=List.replicate old true) :
    output l source x y r l.location=List.replicate (if x=y then e else old) true := by
  have eclean := (h.sources_clean source (by simp)).2
  by_cases sameRegister : l.query=source.1
  · have same : r l.query=List.replicate y true := by simpa only [sameRegister] using sourceX
    have xy : x=y := by
      have he := congrArg List.length (query.symm.trans same)
      simpa only [List.length_replicate] using he
    simpa [output,sameRegister,xy,copyRegisters,copySlots] using edge
  · by_cases equal : x=y
    · have selected : output l source x y r l.location=
          UnaryCompare.compareRegisters (compareSlots l source) x y r source.2 := by
        simp [output,sameRegister,equal,copyRegisters,copySlots]
      rw [selected,UnaryCompare.compareRegisters_frame (compareSlots l source) x y r source.2
        (clean_ne_scratch eclean 0) (clean_ne_scratch eclean 1) (clean_ne_scratch eclean 2)]
      simpa only [equal,ite_true] using edge
    · have selected : output l source x y r l.location=
          UnaryCompare.compareRegisters (compareSlots l source) x y r l.location := by simp [output,sameRegister,equal]
      rw [selected,UnaryCompare.compareRegisters_frame (compareSlots l source) x y r l.location
        (h.location_scratch 0) (h.location_scratch 1) (h.location_scratch 2)]
      simpa only [equal,ite_false] using location

end QuartetApprox.TreeWordCorrection
