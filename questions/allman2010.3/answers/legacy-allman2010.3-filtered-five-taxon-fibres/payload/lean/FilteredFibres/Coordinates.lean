module

public import FilteredFibres.Pruning

@[expose] public section

namespace FilteredFibres

theorem coords_admissible {p : Params} (hp : Interior p) : Admissible (coords p) := by
  rcases hp with ⟨ha, ha', hb, hb', hc, hc', hd, hd', he, he', hu, hu', hv, hv'⟩
  have ha2 : 0 < p.a ^ 2 := sq_pos_of_pos ha
  have hd2 : 0 < p.d ^ 2 := sq_pos_of_pos hd
  have hc2 : p.c ^ 2 < 1 := by nlinarith
  have hu2 : p.u ^ 2 < 1 := by nlinarith
  have hv2 : p.v ^ 2 < 1 := by nlinarith
  have hA : 0 < p.a * p.u * p.c := by positivity
  have hB : 0 < p.d * p.v * p.c := by positivity
  have hC : 0 < p.a * p.d * p.u * p.v := by positivity
  refine ⟨ha2, by change p.a ^ 2 < 1; nlinarith,
    hd2, by change p.d ^ 2 < 1; nlinarith, hA, hB, hC, ?_, ?_, ?_⟩
  · change p.a * p.u * p.c * (p.d * p.v * p.c) < p.a * p.d * p.u * p.v
    calc
      _ = (p.a * p.d * p.u * p.v) * p.c ^ 2 := by ring
      _ < (p.a * p.d * p.u * p.v) * 1 := mul_lt_mul_of_pos_left hc2 hC
      _ = _ := mul_one _
  · change (p.a * p.u * p.c) * (p.a * p.d * p.u * p.v) <
      p.a ^ 2 * (p.d * p.v * p.c)
    calc
      _ = (p.a ^ 2 * (p.d * p.v * p.c)) * p.u ^ 2 := by ring
      _ < (p.a ^ 2 * (p.d * p.v * p.c)) * 1 :=
        mul_lt_mul_of_pos_left hu2 (mul_pos ha2 hB)
      _ = _ := mul_one _
  · change (p.d * p.v * p.c) * (p.a * p.d * p.u * p.v) <
      p.d ^ 2 * (p.a * p.u * p.c)
    calc
      _ = (p.d ^ 2 * (p.a * p.u * p.c)) * p.v ^ 2 := by ring
      _ < (p.d ^ 2 * (p.a * p.u * p.c)) * 1 :=
        mul_lt_mul_of_pos_left hv2 (mul_pos hd2 hA)
      _ = _ := mul_one _

theorem realize_symmetric (q : Coords) : Symmetric (realize q) := ⟨rfl, rfl⟩

theorem coords_realize {q : Coords} (hq : Admissible q) : coords (realize q) = q := by
  rcases hq with ⟨hX, hX', hY, hY', hA, hB, hC, hAB, hAC, hBC⟩
  have hK : 0 < q.A * q.C / q.B := div_pos (mul_pos hA hC) hB
  have hsX := Real.sqrt_pos.mpr hX
  have hsY := Real.sqrt_pos.mpr hY
  have hsK := Real.sqrt_pos.mpr hK
  have hX0 := ne_of_gt hsX
  have hY0 := ne_of_gt hsY
  have hK0 := ne_of_gt hsK
  have hk2 : (Real.sqrt (q.A * q.C / q.B)) ^ 2 * q.B = q.A * q.C := by
    rw [Real.sq_sqrt (le_of_lt hK)]
    exact div_mul_cancel₀ _ (ne_of_gt hB)
  cases q
  simp only [coords, realize, Coords.mk.injEq]
  dsimp at *
  refine ⟨Real.sq_sqrt (le_of_lt hX), Real.sq_sqrt (le_of_lt hY), ?_, ?_, ?_⟩
  · field_simp
  · field_simp
    simpa only [mul_comm] using hk2.symm
  · field_simp

theorem realize_interior {q : Coords} (hq : Admissible q) : Interior (realize q) := by
  rcases hq with ⟨hX, hX', hY, hY', hA, hB, hC, hAB, hAC, hBC⟩
  let k := Real.sqrt (q.A * q.C / q.B)
  have hK : 0 < q.A * q.C / q.B := div_pos (mul_pos hA hC) hB
  have hsX := Real.sqrt_pos.mpr hX
  have hsY := Real.sqrt_pos.mpr hY
  have hk : 0 < k := Real.sqrt_pos.mpr hK
  have hsX2 : (Real.sqrt q.X) ^ 2 = q.X := Real.sq_sqrt (le_of_lt hX)
  have hsY2 : (Real.sqrt q.Y) ^ 2 = q.Y := Real.sq_sqrt (le_of_lt hY)
  have hk2 : k ^ 2 * q.B = q.A * q.C := by
    dsimp [k]
    rw [Real.sq_sqrt (le_of_lt hK)]
    exact div_mul_cancel₀ _ (ne_of_gt hB)
  have hA2 : q.A ^ 2 < k ^ 2 := by
    apply (mul_lt_mul_iff_left₀ hB).mp
    nlinarith [mul_lt_mul_of_pos_left hAB hA]
  have hA_lt : q.A < k := by nlinarith
  have hkX2 : k ^ 2 < q.X := by
    apply (mul_lt_mul_iff_left₀ hB).mp
    nlinarith
  have hkX : k < Real.sqrt q.X := by nlinarith
  have hC2 : q.C ^ 2 < (k * Real.sqrt q.Y) ^ 2 := by
    apply (mul_lt_mul_iff_left₀ hB).mp
    have hy : (k * Real.sqrt q.Y) ^ 2 * q.B = q.A * q.C * q.Y := by
      calc
        _ = (k ^ 2 * q.B) * (Real.sqrt q.Y) ^ 2 := by ring
        _ = _ := by rw [hk2, hsY2]
    nlinarith [mul_lt_mul_of_pos_left hBC hC]
  have hC_lt : q.C < k * Real.sqrt q.Y := by
    have hksY := mul_pos hk hsY
    nlinarith
  have hsX1 : Real.sqrt q.X < 1 := by nlinarith
  have hsY1 : Real.sqrt q.Y < 1 := by nlinarith
  change 0 < Real.sqrt q.X ∧ Real.sqrt q.X < 1 ∧
    0 < Real.sqrt q.X ∧ Real.sqrt q.X < 1 ∧
    0 < q.A / k ∧ q.A / k < 1 ∧
    0 < Real.sqrt q.Y ∧ Real.sqrt q.Y < 1 ∧
    0 < Real.sqrt q.Y ∧ Real.sqrt q.Y < 1 ∧
    0 < k / Real.sqrt q.X ∧ k / Real.sqrt q.X < 1 ∧
    0 < q.C / (k * Real.sqrt q.Y) ∧ q.C / (k * Real.sqrt q.Y) < 1
  exact ⟨hsX, hsX1, hsX, hsX1, div_pos hA hk, (div_lt_one hk).mpr hA_lt,
    hsY, hsY1, hsY, hsY1, div_pos hk hsX, (div_lt_one hsX).mpr hkX,
    div_pos hC (mul_pos hk hsY), (div_lt_one (mul_pos hk hsY)).mpr hC_lt⟩

theorem realize_coords {p : Params} (hp : Interior p) (hs : Symmetric p) :
    realize (coords p) = p := by
  rcases hp with ⟨ha, ha', hb, hb', hc, hc', hd, hd', he, he', hu, hu', hv, hv'⟩
  have ha0 := ne_of_gt ha
  have hc0 := ne_of_gt hc
  have hd0 := ne_of_gt hd
  have hu0 := ne_of_gt hu
  have hv0 := ne_of_gt hv
  have hk : (coords p).A * (coords p).C / (coords p).B = (p.a * p.u) ^ 2 := by
    dsimp [coords]
    field_simp <;> ring
  unfold realize
  rw [hk, Real.sqrt_sq (le_of_lt (mul_pos ha hu))]
  simp only [coords, Real.sqrt_sq (le_of_lt ha), Real.sqrt_sq (le_of_lt hd)]
  rcases hs with ⟨hab, hde⟩
  cases p
  simp only [Params.mk.injEq]
  dsimp at *
  refine ⟨trivial, hab, ?_, trivial, hde, ?_, ?_⟩ <;> field_simp <;> ring

theorem coords_injective {p q : Params} (hp : Interior p) (hq : Interior q)
    (hps : Symmetric p) (hqs : Symmetric q) (heq : coords p = coords q) : p = q := by
  rw [← realize_coords hp hps, ← realize_coords hq hqs, heq]

theorem U_gt_one {q : Coords} (hq : Admissible q) : 1 < U q := by
  unfold U
  apply (lt_div_iff₀ (sub_pos.mpr hq.2.1)).mpr
  linarith [hq.1]

theorem V_gt_one {q : Coords} (hq : Admissible q) : 1 < V q := by
  unfold V
  apply (lt_div_iff₀ (sub_pos.mpr hq.2.2.2.1)).mpr
  linarith [hq.2.2.1]

theorem data_R_pos {q : Coords} (hq : Admissible q) : 0 < (data q).R := by
  let p := realize q
  have hp := realize_interior hq
  have hh := amplitude_pos hp (realize_symmetric q) 1
  rw [coords_realize hq] at hh
  exact div_pos hh (cross_pos hq)

theorem data_S_pos {q : Coords} (hq : Admissible q) : 0 < (data q).S := by
  have hp := realize_interior hq
  have hh := amplitude_pos hp (realize_symmetric q) 3
  rw [coords_realize hq] at hh
  exact div_pos hh (cross_pos hq)

end FilteredFibres
