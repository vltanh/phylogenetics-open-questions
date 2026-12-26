module
public import GroupElimination.Finite
import Mathlib.Tactic

public section
namespace GroupElimination

set_option maxHeartbeats 5000000

/- Polynomial elimination certificate over the reals for four root-split tests. -/
private theorem eliminate (u v w : ℝ) (lo : 0 ≤ u) (hi : u ≤ 1/3)
    (a : -25 * u^4 + 17 * u^3 + 14 * u^2 * v - 2 * u^2 - 3 * u * v + u - 5 * v = 0)
    (b : 90 * u^5 - 20 * u^4 * v - 19 * u^4 - 156 * u^3 * v - 10 * u^3 + 24 * u^2 * v^2 + 100 * u^2 * v + 7 * u^2 + 20 * u * v^2 - 52 * u * v - 2 * u + 4 * v^2 + 12 * v = 0)
    (d : 346 * u^5 - 179 * u^4 * v + 50 * u^4 * w - 43 * u^4 - 118 * u^3 * v^2 - 50 * u^3 * v * w - 1178 * u^3 * v + 106 * u^3 * w - 48 * u^3 + 98 * u^2 * v^3 + 984 * u^2 * v^2 - 11 * u^2 * v * w + 636 * u^2 * v - 129 * u^2 * w + 22 * u^2 - 294 * u * v^3 + 14 * u * v^2 * w + 72 * u * v^2 - 107 * u * v * w - 182 * u * v + 71 * u * w - 4 * u - 84 * v^3 + 42 * v^2 * w - 56 * v^2 + 28 * v * w + 28 * v - 14 * w = 0)
    (e : -20790 * u^6 + 61635 * u^5 * v + 15120 * u^5 * w + 22401 * u^5 - 71260 * u^4 * v^2 - 10920 * u^4 * v * w - 39033 * u^4 * v - 35478 * u^4 * w - 10953 * u^4 + 30660 * u^3 * v^3 + 1680 * u^3 * v^2 * w + 32798 * u^3 * v^2 + 27012 * u^3 * v * w + 12936 * u^3 * v + 25884 * u^3 * w + 2322 * u^3 - 3920 * u^2 * v^4 - 9740 * u^2 * v^3 - 6696 * u^2 * v^2 * w - 28184 * u^2 * v^2 - 17817 * u^2 * v * w + 90 * u^2 * v - 4131 * u^2 * w - 198 * u^2 + 1848 * u * v^4 + 336 * u * v^3 * w + 30396 * u * v^3 + 2574 * u * v^2 * w + 2806 * u * v^2 + 4521 * u * v * w + 102 * u * v - 2781 * u * w + 36 * u - 10696 * v^4 + 1008 * v^3 * w - 3772 * v^3 - 1254 * v^2 * w + 840 * v^2 + 60 * v * w - 324 * v + 882 * w = 0)
    : u = 0 ∨ u = 1/5 ∨ u = 1/8 := by
  have seven : u * (u - 2) * (u - 1) * (2 * u - 1) * (2 * u + 1) * (5 * u - 1) * (8 * u - 1) * (10 * u^3 - 15 * u^2 + 8 * u - 1) = 0 := by
    linear_combination ((2 * u + 1)^2 * (7 * u - 5)^2/5) * b - (4 * (16 * u^6 - 508 * u^5/5 + 444 * u^4/5 - 15 * u^3 - 47 * u^2/5 + 11 * u + v * (84 * u^4 + 52 * u^3 - 31 * u^2 - 28 * u - 5)/5 - 3)) * a
  simp only [mul_eq_zero, or_assoc] at seven
  have roots : u = 0 ∨ u = 1/5 ∨ u = 1/8 ∨ 10 * u^3 - 15 * u^2 + 8 * u - 1 = 0 := by
    rcases seven with h | h | h | h | h | h | h | h <;> first | (left; linarith only [h]) | (right; left; linarith only [h]) | (right; right; left; linarith only [h]) | (right; right; right; linarith only [h]) | exfalso; linarith only [h,lo,hi]
  rcases roots with h | h | h | hc
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  exfalso
  have hv₁ : u^2 * (56 * v - 51)/4 + u * (149 - 30 * v)/10 - 5 * v - 41/20 = 0 := by
    linear_combination a - (-(50 * u + 41)/20) * hc
  have hv : v = (175 * u^2 + 22 * u - 3)/176 := by
    linear_combination ((-1080 * u^2 + 935 * u - 369)/1210) * hv₁ - ((1080 * u * (51 - 56 * v) - 25400 * v - 29433)/48400) * hc
  rw [hv] at d e
  have hw₁ : 7 * (u^2 * (758512567 - 672904320 * w) + 22 * u * (21940864 * w - 29501195) - 176136576 * w + 91827997)/174456832 = 0 := by
    linear_combination d - (7 * (240100000 * u^5 - 560350000 * u^4 + 396871000 * u^3 - 20 * u^2 * (4470400 * w + 16499591) + 2 * u * (29912960 * w + 56392603) + 184367744 * w + 104117917)/174456832) * hc
  have hw : w = (5728685 * u^2 - 751894 * u - 24897)/2686816 := by
    linear_combination ((854920 * u^2 + 2583810 * u - 2565769)/9350425) * hw₁ - ((85492 * u * (758512567 - 672904320 * w) - 218890691702144 * w + 237768814556293)/233035074764800) * hc
  rw [hw] at e
  have remnant : 245 * (826111206705 * u^2 - 667539010622 * u + 92132516059)/6893138345984 = 0 := by
    linear_combination e - (35 * (-1282878310000000 * u^7 + 9548134357160000 * u^6 - 22438684274020000 * u^5 + 22405941430651600 * u^4 - 8343347920042280 * u^3 - 697745565556620 * u^2 + 840673164161430 * u + 18917048974541)/117183351881728) * hc
  have impossible : (1 : ℝ) = 0 := by
    linear_combination ((512232405890 * u^2 - 677937162605 * u + 290098701477)/106728125) * remnant - (361 * (117219094444097853045 * u - 74029142518373352463)/3002823391969280000) * hc
  norm_num at impossible

theorem four_tests_trichotomy (W : Weights) (h₆ : RootTest W 2 2 2)
    (h₇ : RootTest W 3 2 2) (h₈ : RootTest W 4 2 2) (g₈ : RootTest W 2 2 4) :
    W.q 1 1 = 0 ∨ W.q 1 1 = 1/5 ∨ W.q 1 1 = 1/8 :=
  eliminate _ _ _ (moment_bounds W).1 (moment_bounds W).2 (test_six W h₆) (test_seven W h₇)
    (test_eight_quartet W h₈) (test_eight_six W g₈)

theorem moment_trichotomy (W : Weights) (he : Elimination W) :
    W.q 1 1 = 0 ∨ W.q 1 1 = 1/5 ∨ W.q 1 1 = 1/8 := by
  have h := (elimination_iff_root W).mp he
  exact four_tests_trichotomy W (h 2 2 2 (by decide) (by decide) (by decide))
    (h 3 2 2 (by decide) (by decide) (by decide)) (h 4 2 2 (by decide) (by decide) (by decide))
    (h 2 2 4 (by decide) (by decide) (by decide))

end GroupElimination
