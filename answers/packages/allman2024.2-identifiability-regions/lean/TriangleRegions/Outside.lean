module

public import TriangleRegions.Surface

@[expose] public section

noncomputable section
namespace TriangleRegions
open scoped Classical

namespace Barrier

theorem Y0 (j : Face) (e : .hybrid .zeroH ≠ j) :
    equation (1/21,-1/9,-1/21) (3/8) (7/16) (3/8) (.hybrid .zeroH) j ≠ 0 := by
  rcases j with (_|_|_|_)|_|_|_ <;> first
    | exact (e rfl).elim
    | norm_num [equation,rank,det,coefficients,Ratio.a,Ratio.b,Ratio.u]

theorem Y1 (j : Face) (e : .hybrid .oneH ≠ j) :
    equation (1/21,-1/9,-1/21) (3/8) (7/16) (3/8) (.hybrid .oneH) j ≠ 0 := by
  rcases j with (_|_|_|_)|_|_|_ <;> first
    | exact (e rfl).elim
    | norm_num [equation,rank,det,coefficients,Ratio.a,Ratio.b,Ratio.u]

theorem Y2 (j : Face) (e : .hybrid .zeroK ≠ j) :
    equation (1/21,-1/9,-1/21) (3/8) (7/16) (3/8) (.hybrid .zeroK) j ≠ 0 := by
  rcases j with (_|_|_|_)|_|_|_ <;> first
    | exact (e rfl).elim
    | norm_num [equation,rank,det,coefficients,Ratio.a,Ratio.b,Ratio.u]

theorem Y3 (j : Face) (e : .hybrid .oneK ≠ j) :
    equation (1/21,-1/9,-1/21) (3/8) (7/16) (3/8) (.hybrid .oneK) j ≠ 0 := by
  rcases j with (_|_|_|_)|_|_|_ <;> first
    | exact (e rfl).elim
    | norm_num [equation,rank,det,coefficients,Ratio.a,Ratio.b,Ratio.u]

theorem Y4 (j : Face) (e : .stemX ≠ j) :
    equation (1/21,-1/9,-1/21) (3/8) (7/16) (3/8) (.stemX) j ≠ 0 := by
  rcases j with (_|_|_|_)|_|_|_ <;> first
    | exact (e rfl).elim
    | norm_num [equation,rank,det,coefficients,Ratio.a,Ratio.b,Ratio.u]

theorem Y5 (j : Face) (e : .stemY ≠ j) :
    equation (1/21,-1/9,-1/21) (3/8) (7/16) (3/8) (.stemY) j ≠ 0 := by
  rcases j with (_|_|_|_)|_|_|_ <;> first
    | exact (e rfl).elim
    | norm_num [equation,rank,det,coefficients,Ratio.a,Ratio.b,Ratio.u]

theorem Y6 (j : Face) (e : .stemZ ≠ j) :
    equation (1/21,-1/9,-1/21) (3/8) (7/16) (3/8) (.stemZ) j ≠ 0 := by
  rcases j with (_|_|_|_)|_|_|_ <;> first
    | exact (e rfl).elim
    | norm_num [equation,rank,det,coefficients,Ratio.a,Ratio.b,Ratio.u]

theorem Z0 (j : Face) (e : .hybrid .zeroH ≠ j) :
    equation (-1/9,1/21,-1/21) (3/8) (3/8) (7/16) (.hybrid .zeroH) j ≠ 0 := by
  rcases j with (_|_|_|_)|_|_|_ <;> first
    | exact (e rfl).elim
    | norm_num [equation,rank,det,coefficients,Ratio.a,Ratio.b,Ratio.u]

theorem Z1 (j : Face) (e : .hybrid .oneH ≠ j) :
    equation (-1/9,1/21,-1/21) (3/8) (3/8) (7/16) (.hybrid .oneH) j ≠ 0 := by
  rcases j with (_|_|_|_)|_|_|_ <;> first
    | exact (e rfl).elim
    | norm_num [equation,rank,det,coefficients,Ratio.a,Ratio.b,Ratio.u]

theorem Z2 (j : Face) (e : .hybrid .zeroK ≠ j) :
    equation (-1/9,1/21,-1/21) (3/8) (3/8) (7/16) (.hybrid .zeroK) j ≠ 0 := by
  rcases j with (_|_|_|_)|_|_|_ <;> first
    | exact (e rfl).elim
    | norm_num [equation,rank,det,coefficients,Ratio.a,Ratio.b,Ratio.u]

theorem Z3 (j : Face) (e : .hybrid .oneK ≠ j) :
    equation (-1/9,1/21,-1/21) (3/8) (3/8) (7/16) (.hybrid .oneK) j ≠ 0 := by
  rcases j with (_|_|_|_)|_|_|_ <;> first
    | exact (e rfl).elim
    | norm_num [equation,rank,det,coefficients,Ratio.a,Ratio.b,Ratio.u]

theorem Z4 (j : Face) (e : .stemX ≠ j) :
    equation (-1/9,1/21,-1/21) (3/8) (3/8) (7/16) (.stemX) j ≠ 0 := by
  rcases j with (_|_|_|_)|_|_|_ <;> first
    | exact (e rfl).elim
    | norm_num [equation,rank,det,coefficients,Ratio.a,Ratio.b,Ratio.u]

theorem Z5 (j : Face) (e : .stemY ≠ j) :
    equation (-1/9,1/21,-1/21) (3/8) (3/8) (7/16) (.stemY) j ≠ 0 := by
  rcases j with (_|_|_|_)|_|_|_ <;> first
    | exact (e rfl).elim
    | norm_num [equation,rank,det,coefficients,Ratio.a,Ratio.b,Ratio.u]

theorem Z6 (j : Face) (e : .stemZ ≠ j) :
    equation (-1/9,1/21,-1/21) (3/8) (3/8) (7/16) (.stemZ) j ≠ 0 := by
  rcases j with (_|_|_|_)|_|_|_ <;> first
    | exact (e rfl).elim
    | norm_num [equation,rank,det,coefficients,Ratio.a,Ratio.b,Ratio.u]

theorem proper :
    ∃ p : Params, p.valid .strict ∧ ¬surface p.observe.swapY ∧ ¬surface p.observe.swapZ := by
  let p : Params := ((1/2,1/2,1/2,1/2),1/2,1/2,1/2)
  let d : Values := (7/16,3/8,3/8,11/64,11/64,1/8)
  have v : p.valid .strict := by
    norm_num [p,Params.valid,Params.cycle,Params.stem,Params.x,Params.y,Params.z,Cycle.valid,
      Cycle.proper,Cycle.g,Cycle.x,Cycle.h,Cycle.k,Mode.lower,Mode.upper]
  have eq : p.observe = d := by
    norm_num [p,d,Params.observe,Params.cycle,Params.x,Params.y,Params.z,
      Cycle.K,Cycle.P,Cycle.Q,Cycle.M,Cycle.N,Cycle.U,Cycle.V,Cycle.mix,
      Cycle.g,Cycle.x,Cycle.h,Cycle.k]
  have x : d.ratios = (1/21,1/21,1/9) := by
    norm_num [d,Values.ratios,Values.x,Values.y,Values.z,Values.xy,Values.xz,Values.yz]
  refine ⟨p,v,?_,?_⟩
  · have a : d.swapY.ratios = (1/21,-1/9,-1/21) := by
      rw [d.swappedY,x]
      norm_num [Ratio.a,Ratio.b,Ratio.u]
    rintro ⟨i,j,e,w⟩
    rw [eq,a] at w
    rcases i with (_|_|_|_)|_|_|_
    · exact Y0 j e w
    · exact Y1 j e w
    · exact Y2 j e w
    · exact Y3 j e w
    · exact Y4 j e w
    · exact Y5 j e w
    exact Y6 j e w
  have a : d.swapZ.ratios = (-1/9,1/21,-1/21) := by
    rw [d.swappedZ,x]
    norm_num [Ratio.a,Ratio.b,Ratio.u]
  rintro ⟨i,j,e,w⟩
  rw [eq,a] at w
  rcases i with (_|_|_|_)|_|_|_
  · exact Z0 j e w
  · exact Z1 j e w
  · exact Z2 j e w
  · exact Z3 j e w
  · exact Z4 j e w
  · exact Z5 j e w
  exact Z6 j e w

end Barrier

end TriangleRegions
