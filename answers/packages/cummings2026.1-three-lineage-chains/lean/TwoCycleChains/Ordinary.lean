module

public import TwoCycleChains.Probes

@[expose] public noncomputable section
namespace TwoCycleChains
open scoped BigOperators

theorem cycle_identity (g x y : ℝ) :
    let r := g*(1-x)
    let s := (1-g)*(1-y)
    survive3 g x y - (survive2 g x y)^3 + 3/2*offset4 g x y =
      -g*(1-g)*(r-s)^2*((1+g)*r+(2-g)*s) := by
  dsimp only
  unfold survive3 survive2 offset4
  ring

theorem single_obstruction (g x y : ℝ) (hg : interior g) (hx : interior x)
    (hy : interior y) (hB : survive3 g x y = (survive2 g x y)^3) :
    offset4 g x y < 0 := by
  let r := g*(1-x)
  let s := (1-g)*(1-y)
  have hg0 := hg.1
  have hh : 0 < 1-g := sub_pos.mpr hg.2
  have hu := sub_pos.mpr hx.2
  have hv := sub_pos.mpr hy.2
  have hr : 0 < r := mul_pos hg0 hu
  have hs : 0 < s := mul_pos hh hv
  have he : survive3 g x y - (survive2 g x y)^3 + 3/2*offset4 g x y =
      -g*(1-g)*(r-s)^2*((1+g)*r+(2-g)*s) := cycle_identity g x y
  have h2 : 0 < 2-g := by linarith
  have hne : r ≠ s := by
    intro h
    have hf : offset4 g x y = 2/3*(g*(1-g)) *
        (r^2*(1-x) + s^2*(1-y) - 3*(r-s)^2) := by
      unfold offset4 r s
      ring
    rw [h,sub_self] at he hf
    have hp : 0 < offset4 g x y := by
      rw [hf,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero]
      positivity
    rw [hB] at he
    nlinarith
  have hsq : 0 < (r-s)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have hneg : -g*(1-g)*(r-s)^2*((1+g)*r+(2-g)*s) < 0 := by
    rw [neg_mul,neg_mul,neg_mul]
    exact neg_neg_of_pos (by positivity)
  linarith

theorem single_not_edge (g x y z : ℝ) (hg : interior g) (hx : interior x)
    (hy : interior y) : ¬ Equivalent [.cycle g x y] [.edge z] := by
  rw [replace_by_edge]
  simp [summary,signature,combine]
  rintro h h' _ hz
  exact (single_obstruction g x y hg hx hy (h' ▸ by rw [h])).ne hz

theorem separated_swap (before after : List Segment) (p q : Segment) (z u : ℝ) :
    read4 (summary (before ++ [p,.edge z,q] ++ after)) u -
    read4 (summary (before ++ [q,.edge z,p] ++ after)) u =
      summary before 2 *
        ((1-signature q 2*z^6)*signature p 3 - (1-signature p 2*z^6)*signature q 3) := by
  simp [read4,summary_append,summary,combine,signature]
  ring

end TwoCycleChains
