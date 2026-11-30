import NJConeCounts.Main

namespace NJConeCountsChallenge
open NJConeCounts

section
variable {α : Type*} [DecidableEq α]

/-- Theorem 1: peel/growth reversal. -/
theorem peel_iff_reverse_growth (B : Finset α) (xs : List (α × α)) :
    Peel B xs ↔ Grow B xs.reverse := by
  exact NJConeCounts.peel_iff_reverse_growth B xs
end

section
variable {α : Type*} [DecidableEq α]

/-- Theorem 1: actual degree-one deletion. -/
theorem peel_head_is_leaf (a b v p : α) (xs : List (α × α))
    (h : Peel {a, b} ((v, p) :: xs)) (z : α) :
    (v, z) ∈ edgeSet a b ((v, p) :: xs) ↔ z = p := by
  exact NJConeCounts.peel_head_is_leaf a b v p xs h z
end

section

/-- Theorem 1: degree-three vertex has two active boughs. -/
theorem leaf_has_two_boughs (internal external : ℕ)
    (hdegree : internal + external = 3) (hleaf : internal = 1) : external = 2 := by
  exact NJConeCounts.leaf_has_two_boughs internal external hdegree hleaf
end

section
variable {α : Type*} [DecidableEq α]
variable [LinearOrder α] [Fintype α] (k : ℕ) (E : Finset (α × α))

/-- Theorem 1: explicit final-pair quotient. -/
theorem terminal_pair_bijection :
    Nonempty (RawTrace k E ≃ ConeTrace k E × Bool) := by
  exact NJConeCounts.terminal_pair_bijection k E
end

section
variable {α : Type*} [DecidableEq α]
variable [LinearOrder α] [Fintype α] (k : ℕ) (E : Finset (α × α))

/-- Theorem 1: every final-pair fibre has size two. -/
theorem raw_card_twice_cone_card :
    Fintype.card (RawTrace k E) = 2 * Fintype.card (ConeTrace k E) := by
  exact NJConeCounts.raw_card_twice_cone_card k E
end

section

/-- Theorem 2: rooted branch hook formula. -/
theorem schedule_hook_formula (t : Branch) :
    Fintype.card t.Schedule * t.hook = t.size.factorial := by
  exact NJConeCounts.schedule_hook_formula t
end

section

/-- Theorem 2: rooted three-branch shuffle count. -/
theorem root_schedule_card (a b c : Branch) :
    Fintype.card (RootSchedule a b c) = rootCount a b c := by
  exact NJConeCounts.root_schedule_card a b c
end

section

/-- Theorem 2: rational root hook formula. -/
theorem root_count_division (a b c : Branch) :
    (rootCount a b c : ℚ) = ((a.size + b.size + c.size).factorial : ℚ) /
      ((a.hook : ℚ) * b.hook * c.hook) := by
  exact NJConeCounts.root_count_division a b c
end

section

/-- Theorem 2: disjoint union over all roots. -/
theorem all_roots_count {ι : Type*} [Fintype ι] (a b c : ι → Branch) :
    Fintype.card (Σ i, RootSchedule (a i) (b i) (c i)) =
      ∑ i, rootCount (a i) (b i) (c i) := by
  exact NJConeCounts.all_roots_count a b c
end

section

/-- Theorem 2 and Section 6: conditional formal cone-count contract. -/
theorem fixed_topology_cone_count {α : Type*} [LinearOrder α] [Fintype α]
    {ι : Type*} [Fintype ι] (k : ℕ) (E : Finset (α × α)) (a b c : ι → Branch)
    (root_decomposition : RawTrace k E ≃ Σ r, RootSchedule (a r) (b r) (c r)) :
    (Fintype.card (ConeTrace k E) : ℚ) = (1 / 2 : ℚ) *
      ∑ r, (((a r).size + (b r).size + (c r).size).factorial : ℚ) /
        (((a r).hook : ℚ) * (b r).hook * (c r).hook) := by
  exact NJConeCounts.fixed_topology_cone_count k E a b c root_decomposition
end

section

/-- Theorem 2: adjacent-root identity. -/
theorem reroot_identity (a b c d : Branch) :
    rootCount a b (.node c d) * (c.size + d.size + 1) =
      rootCount c d (.node a b) * (a.size + b.size + 1) := by
  exact NJConeCounts.reroot_identity a b c d
end

section

/-- Theorem 2: terminal-edge distribution. -/
theorem terminal_edge_identity (a b c d : Branch) :
    edgeCount a b c d * (a.size + b.size + c.size + d.size + 1) =
      rootCount a b (.node c d) * (c.size + d.size + 1) := by
  exact NJConeCounts.terminal_edge_identity a b c d
end

section

/-- Equation (3): subcubic degree-product algebra. -/
theorem subcubic_degree_bound (b k : ℕ) : 2 ^ (k + 2 * b) ≤ 6 ^ b * 2 ^ k := by
  exact NJConeCounts.subcubic_degree_bound b k
end

section

/-- Equation (3): strictness if a degree-three core vertex exists. -/
theorem subcubic_degree_bound_strict (b k : ℕ) (hb : 0 < b) :
    2 ^ (k + 2 * b) < 6 ^ b * 2 ^ k := by
  exact NJConeCounts.subcubic_degree_bound_strict b k hb
end

section

/-- Proposition 3: exact shuffle probability numerator. -/
theorem shuffle_numerator {a b : ℕ} (w : Shuffle a b) :
    w.numerator = a.factorial * b.factorial := by
  exact NJConeCounts.shuffle_numerator w
end

section

/-- Proposition 3: uniform binary interleaving. -/
theorem shuffle_uniform {a b : ℕ} (w : Shuffle a b) :
    (w.numerator : ℚ) / ((a + b).factorial : ℚ) =
      1 / ((a + b).choose a : ℚ) := by
  exact NJConeCounts.shuffle_uniform w
end

section

/-- Proposition 3: root-weighted mixture. -/
theorem root_mixture_uniform (r total : ℚ) (hr : r ≠ 0) (ht : total ≠ 0) :
    (r / total) * (1 / r) = 1 / total := by
  exact NJConeCounts.root_mixture_uniform r total hr ht
end

section

/-- Proposition 3: two-to-one pushforward probability. -/
theorem terminal_quotient_uniform (cones : ℚ) (hc : cones ≠ 0) :
    1 / (2 * cones) + 1 / (2 * cones) = 1 / cones := by
  exact NJConeCounts.terminal_quotient_uniform cones hc
end

section

/-- Proposition 4: selected-pair Q slope. -/
theorem lift_ab_slope (n t M S : ℚ) :
    qLiftAB n t M S = qLiftAB n t 0 S - 2 * n * M := by
  exact NJConeCounts.lift_ab_slope n t M S
end

section

/-- Proposition 4: sharing-pair Q slope. -/
theorem lift_share_slope (n t M S z R : ℚ) :
    qLiftAK n t M S z R = qLiftAK n t 0 S z R - 2 * M := by
  exact NJConeCounts.lift_share_slope n t M S z R
end

section

/-- Proposition 4: disjoint-pair Q slope. -/
theorem lift_disjoint_slope (n t M z z' R R' d : ℚ) :
    qLiftKL n t M z z' R R' d = qLiftKL n t 0 z z' R R' d - 4 * M := by
  exact NJConeCounts.lift_disjoint_slope n t M z z' R R' d
end

section

/-- Proposition 4: literal NJ reduction. -/
theorem lift_reduction (z t M : ℚ) :
    ((z + t + M) + (z + t + M) - 2 * t) / 2 = z + M := by
  exact NJConeCounts.lift_reduction z t M
end

section

/-- Proposition 4: pendant-shift invariance. -/
theorem q_shift (r d rowi rowj si sj total : ℚ) :
    (r - 2) * (d + si + sj) - (rowi + (r - 2) * si + total) -
      (rowj + (r - 2) * sj + total) =
        (r - 2) * d - rowi - rowj - 2 * total := by
  exact NJConeCounts.q_shift r d rowi rowj si sj total
end

section

/-- Proposition 4: strict finite gap. -/
theorem lift_positive_gap (chosen other B slope : ℚ)
    (hc : |chosen| ≤ B) (ho : |other| ≤ B) (hs : 2 ≤ slope) :
    0 < other - chosen + slope * (1 + B) := by
  exact NJConeCounts.lift_positive_gap chosen other B slope hc ho hs
end

section

/-- Proposition 4: forced unique Q minimum above four boughs. -/
theorem lift_unique_ab (n t S z R z' R' d B : ℚ) (hn : 3 ≤ n)
    (hab : |qLiftAB n t 0 S| ≤ B)
    (hak : |qLiftAK n t 0 S z R| ≤ B)
    (hkl : |qLiftKL n t 0 z z' R R' d| ≤ B) :
    qLiftAB n t (1 + B) S < qLiftAK n t (1 + B) S z R ∧
    qLiftAB n t (1 + B) S < qLiftKL n t (1 + B) z z' R R' d := by
  exact NJConeCounts.lift_unique_ab n t S z R z' R' d B hn hab hak hkl
end

section

/-- Proposition 4: complementary-pair identity at four boughs. -/
theorem four_pair_tie (ab ac ad bc bd cd : ℚ) :
    2 * ab - (ab + ac + ad) - (ab + bc + bd) =
      2 * cd - (ac + bc + cd) - (ad + bd + cd) := by
  exact NJConeCounts.four_pair_tie ab ac ad bc bd cd
end

section

/-- Proposition 4: strict metric lift. -/
theorem lift_triangles (zi zj dij t M : ℚ)
    (hzi : 0 < zi) (hzj : 0 < zj) (ht : 0 < t) (hM : 0 ≤ M)
    (h1 : dij < zi + zj) (h2 : zj < zi + dij) (h3 : zi < zj + dij) :
    0 < zi + t + M ∧
    dij < (zi + t + M) + (zj + t + M) ∧
    zj + t + M < (zi + t + M) + dij ∧
    zi + t + M < (zj + t + M) + dij ∧
    2 * t < (zi + t + M) + (zi + t + M) ∧
    zi + t + M < 2 * t + (zi + t + M) := by
  exact NJConeCounts.lift_triangles zi zj dij t M hzi hzj ht hM h1 h2 h3
end

end NJConeCountsChallenge
