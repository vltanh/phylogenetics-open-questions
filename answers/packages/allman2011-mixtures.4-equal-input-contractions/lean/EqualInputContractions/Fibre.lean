import EqualInputContractions.Laws

namespace EqualInputContractions

theorem admissible_intervals {m : Mass} (hm : Good m) :
    0 < m.A*m.B/m.E ∧ m.A*m.B/m.E < m.D-m.A*m.C/m.E ∧
      m.D-m.A*m.C/m.E < m.D := by
  rcases hm with ⟨hA,hB,hC,hD,hE,_,hgap⟩
  have hl : 0 < m.A*m.B/m.E := div_pos (mul_pos hA hB) hE
  have hr : 0 < m.A*m.C/m.E := div_pos (mul_pos hA hC) hE
  have hs : m.A*m.B/m.E + m.A*m.C/m.E < m.D := by
    rw [← add_div]
    apply (div_lt_iff₀ hE).2
    nlinarith [hgap]
  exact ⟨hl, by linarith, by linarith⟩

lemma admissible_range {m : Mass} (hm : Good m) {u : ℝ} (hu : Admissible m u) :
    0 < u ∧ u < m.D := by
  rcases admissible_intervals hm with ⟨hl,hlr,hr⟩
  rcases hu with ⟨hu,hul⟩ | ⟨hru,hu⟩ <;> constructor <;> linarith

lemma scalar_gap {m : Mass} (hm : Good m) {u : ℝ} (hu : 0 < u) (hv : 0 < m.D-u) :
    ¬ (m.E ≤ m.A*(m.B/u) ∧ m.E ≤ m.A*(m.C/(m.D-u))) := by
  rcases hm with ⟨hA,hB,hC,hD,hE,_,hgap⟩
  intro h
  have h1 := (le_div_iff₀ hu).1 (show m.E ≤ (m.A*m.B)/u by
    simpa only [mul_div_assoc] using h.1)
  have h2 := (le_div_iff₀ hv).1 (show m.E ≤ (m.A*m.C)/(m.D-u) by
    simpa only [mul_div_assoc] using h.2)
  nlinarith

lemma scalar_den_ne {m : Mass} (hm : Good m) {u α : ℝ} (hs : Split m u α) :
    m.B*(m.D-u)-m.C*u ≠ 0 := by
  rcases hs with ⟨hu,huD,hα,hαA,he⟩
  have hv : 0 < m.D-u := sub_pos.mpr huD
  intro hd
  have hpq : m.B/u = m.C/(m.D-u) := by
    apply (div_eq_div_iff hu.ne' hv.ne').2
    linarith
  have he' : m.E = m.A*(m.B/u) := by
    have hh : m.E = α*(m.B/u)+(m.A-α)*(m.C/(m.D-u)) := by
      simpa only [mul_div_assoc] using he
    rw [hpq] at hh ⊢
    nlinarith [hh]
  apply scalar_gap hm hu hv
  exact ⟨le_of_eq he', by simpa only [hpq] using le_of_eq he'⟩

lemma split_unique {m : Mass} (hm : Good m) {u α : ℝ} (hs : Split m u α) :
    α = splitAlpha m u := by
  have hd := scalar_den_ne hm hs
  rcases hs with ⟨hu,huD,hα,hαA,he⟩
  have hv : 0 < m.D-u := sub_pos.mpr huD
  apply (eq_div_iff hd).2
  have he' : m.E*u*(m.D-u) = α*m.B*(m.D-u)+(m.A-α)*m.C*u := by
    field_simp [hu.ne', hv.ne'] at he
    nlinarith [he]
  nlinarith [he']

lemma split_admissible {m : Mass} (hm : Good m) {u α : ℝ} (hs : Split m u α) :
    Admissible m u := by
  rcases hm with ⟨hA,hB,hC,hD,hE,hn,hgap⟩
  have hm : Good m := ⟨hA,hB,hC,hD,hE,hn,hgap⟩
  rcases hs with ⟨hu,huD,hα,hαA,he⟩
  have hv : 0 < m.D-u := sub_pos.mpr huD
  have he' : m.E = α*(m.B/u)+(m.A-α)*(m.C/(m.D-u)) := by
    simpa only [mul_div_assoc] using he
  rcases lt_trichotomy (m.B/u) (m.C/(m.D-u)) with hpq | hpq | hqp
  · have hprod := mul_pos hα (sub_pos.mpr hpq)
    have hbound : m.E < m.A*(m.C/(m.D-u)) := by nlinarith [he']
    have hclear : m.E*(m.D-u) < m.A*m.C :=
      (lt_div_iff₀ hv).1 (by simpa only [mul_div_assoc] using hbound)
    right
    refine ⟨?_,huD⟩
    have : m.D-u < m.A*m.C/m.E := (lt_div_iff₀ hE).2 (by nlinarith)
    linarith
  · have hbound : m.E = m.A*(m.B/u) := by rw [hpq] at he' ⊢; nlinarith [he']
    exact False.elim (scalar_gap hm hu hv ⟨le_of_eq hbound,
      by simpa only [hpq] using le_of_eq hbound⟩)
  · have hprod := mul_pos (sub_pos.mpr hαA) (sub_pos.mpr hqp)
    have hbound : m.E < m.A*(m.B/u) := by nlinarith [he']
    have hclear : m.E*u < m.A*m.B :=
      (lt_div_iff₀ hu).1 (by simpa only [mul_div_assoc] using hbound)
    left
    exact ⟨hu,(lt_div_iff₀ hE).2 (by nlinarith)⟩

/- A one-dimensional affine interpolation, with no division by an unknown sign. -/
lemma blend_exists {A E p q : ℝ} (hA : 0 < A)
    (hb : (A*p < E ∧ E < A*q) ∨ (A*q < E ∧ E < A*p)) :
    ∃ α : ℝ, 0 < α ∧ α < A ∧ E = α*p+(A-α)*q := by
  rcases hb with ⟨hp,hq⟩ | ⟨hq,hp⟩
  · have hpq : p < q := (mul_lt_mul_iff_right₀ hA).1 (lt_trans hp hq)
    let β := (E-A*p)/(q-p)
    have hd : 0 < q-p := sub_pos.mpr hpq
    have hβ : 0 < β := div_pos (sub_pos.mpr hp) hd
    have hβA : β < A := by
      apply (div_lt_iff₀ hd).2
      nlinarith [hq]
    refine ⟨A-β,sub_pos.mpr hβA,by linarith,?_⟩
    have hid : β*(q-p) = E-A*p := by
      dsimp [β]
      exact div_mul_cancel₀ _ hd.ne'
    nlinarith [hid]
  · have hqp : q < p := (mul_lt_mul_iff_right₀ hA).1 (lt_trans hq hp)
    let α := (E-A*q)/(p-q)
    have hd : 0 < p-q := sub_pos.mpr hqp
    have hα : 0 < α := div_pos (sub_pos.mpr hq) hd
    have hαA : α < A := by
      apply (div_lt_iff₀ hd).2
      nlinarith [hp]
    refine ⟨α,hα,hαA,?_⟩
    have hid : α*(p-q) = E-A*q := by
      dsimp [α]
      exact div_mul_cancel₀ _ hd.ne'
    nlinarith [hid]

lemma admissible_split {m : Mass} (hm : Good m) {u : ℝ} (hu : Admissible m u) :
    Split m u (splitAlpha m u) := by
  have ⟨hu0,huD⟩ := admissible_range hm hu
  have hv : 0 < m.D-u := sub_pos.mpr huD
  rcases hm with ⟨hA,hB,hC,hD,hE,hn,hgap⟩
  have hm : Good m := ⟨hA,hB,hC,hD,hE,hn,hgap⟩
  have hnot := scalar_gap hm hu0 hv
  have hb : (m.A*(m.B/u) < m.E ∧ m.E < m.A*(m.C/(m.D-u))) ∨
      (m.A*(m.C/(m.D-u)) < m.E ∧ m.E < m.A*(m.B/u)) := by
    rcases hu with ⟨_,huL⟩ | ⟨hRu,_⟩
    · have h1 : m.E < m.A*(m.B/u) := by
        rw [← mul_div_assoc]
        apply (lt_div_iff₀ hu0).2
        have h' := (lt_div_iff₀ hE).1 huL
        nlinarith
      have h2 : m.A*(m.C/(m.D-u)) < m.E := by
        by_contra h2
        exact hnot ⟨h1.le,le_of_not_gt h2⟩
      exact Or.inr ⟨h2,h1⟩
    · have h1 : m.E < m.A*(m.C/(m.D-u)) := by
        rw [← mul_div_assoc]
        apply (lt_div_iff₀ hv).2
        have h' : m.D-u < m.A*m.C/m.E := by linarith
        have h'' := (lt_div_iff₀ hE).1 h'
        nlinarith
      have h2 : m.A*(m.B/u) < m.E := by
        by_contra h2
        exact hnot ⟨le_of_not_gt h2,h1.le⟩
      exact Or.inl ⟨h2,h1⟩
  obtain ⟨α,hα,hαA,he⟩ := blend_exists hA hb
  have hs : Split m u α := ⟨hu0,huD,hα,hαA,by simpa only [mul_div_assoc] using he⟩
  have hαeq := split_unique hm hs
  simpa only [hαeq] using hs

theorem split_iff_admissible {m : Mass} (hm : Good m) (u α : ℝ) :
    Split m u α ↔ Admissible m u ∧ α = splitAlpha m u := by
  constructor
  · intro hs
    exact ⟨split_admissible hm hs,split_unique hm hs⟩
  · rintro ⟨hu,rfl⟩
    exact admissible_split hm hu

lemma component_id (u α B : ℝ) (hu : u ≠ 0) (hα : u+α ≠ 0) (hB : u+B ≠ 0) :
    let t := (u+α)*(u+B)/u
    let x := u/(u+B)
    let y := u/(u+α)
    t*x*y = u ∧ t*x*(1-y) = α ∧ t*(1-x)*y = B ∧
      t*(1-x)*(1-y) = α*B/u := by
  dsimp
  constructor
  · field_simp [hu,hα,hB]
    <;> ring
  constructor
  · field_simp [hu,hα,hB]
    <;> ring
  constructor
  · field_simp [hu,hα,hB]
    <;> ring
  · field_simp [hu,hα,hB]
    <;> ring

lemma split_weights {m : Mass} (hm : Good m) {u α : ℝ} (hs : Split m u α) :
    (u+α)*(u+m.B)/u +
      (m.D-u+(m.A-α))*(m.D-u+m.C)/(m.D-u) = 1 := by
  rcases hm with ⟨hA,hB,hC,hD,hE,hn,hgap⟩
  rcases hs with ⟨hu,huD,hα,hαA,he⟩
  have hv : 0 < m.D-u := sub_pos.mpr huD
  have h1 : (u+α)*(u+m.B)/u = u+α+m.B+α*m.B/u := by
    field_simp [hu.ne']
    <;> ring
  have h2 : (m.D-u+(m.A-α))*(m.D-u+m.C)/(m.D-u) =
      (m.D-u)+(m.A-α)+m.C+(m.A-α)*m.C/(m.D-u) := by
    field_simp [hv.ne']
    <;> ring
  rw [h1,h2]
  linarith

theorem reconstruction_correct {m : Mass} (hm : Good m) {u α : ℝ} (hs : Split m u α) :
    Interior (reconstruct m u α) ∧ mixMass (reconstruct m u α) = m ∧
      extractU (reconstruct m u α) = u ∧ extractAlpha (reconstruct m u α) = α := by
  have hw := split_weights hm hs
  rcases hm with ⟨hA,hB,hC,hD,hE,hn,hgap⟩
  rcases hs with ⟨hu,huD,hα,hαA,he⟩
  have hv : 0 < m.D-u := sub_pos.mpr huD
  have hβ : 0 < m.A-α := sub_pos.mpr hαA
  have huα : 0 < u+α := add_pos hu hα
  have huB : 0 < u+m.B := add_pos hu hB
  have hvβ : 0 < m.D-u+(m.A-α) := add_pos hv hβ
  have hvC : 0 < m.D-u+m.C := add_pos hv hC
  have hWeight : 0 < (u+α)*(u+m.B)/u := div_pos (mul_pos huα huB) hu
  have hμ : 0 < (m.D-u+(m.A-α))*(m.D-u+m.C)/(m.D-u) :=
    div_pos (mul_pos hvβ hvC) hv
  have hcomp : 1-(u+α)*(u+m.B)/u =
      (m.D-u+(m.A-α))*(m.D-u+m.C)/(m.D-u) := by linarith
  have hx : u/(u+m.B) ∈ Set.Ioo 0 1 :=
    ⟨div_pos hu huB,(div_lt_iff₀ huB).2 (by linarith)⟩
  have hy : u/(u+α) ∈ Set.Ioo 0 1 :=
    ⟨div_pos hu huα,(div_lt_iff₀ huα).2 (by linarith)⟩
  have hz : (m.D-u)/(m.D-u+m.C) ∈ Set.Ioo 0 1 :=
    ⟨div_pos hv hvC,(div_lt_iff₀ hvC).2 (by linarith)⟩
  have hww : (m.D-u)/(m.D-u+(m.A-α)) ∈ Set.Ioo 0 1 :=
    ⟨div_pos hv hvβ,(div_lt_iff₀ hvβ).2 (by linarith)⟩
  rcases component_id u α m.B hu.ne' huα.ne' huB.ne' with ⟨h1,h2,h3,h4⟩
  rcases component_id (m.D-u) (m.A-α) m.C hv.ne' hvβ.ne' hvC.ne'
    with ⟨h5,h6,h7,h8⟩
  have hWeightLt : (u+α)*(u+m.B)/u < 1 := by linarith only [hcomp, hμ]
  refine ⟨⟨⟨hWeight,hWeightLt⟩,hx,hy,hz,hww⟩,?_,h1,h2⟩
  apply Mass.ext
  · dsimp [mixMass,reconstruct]
    rw [hcomp,h2,h6]
    ring
  · exact h3
  · dsimp [mixMass,reconstruct]
    rw [hcomp]
    exact h7
  · dsimp [mixMass,reconstruct]
    rw [hcomp,h1,h5]
    ring
  · dsimp [mixMass,reconstruct]
    rw [hcomp,h4,h8]
    exact he.symm

lemma extract_split (p : Mix) (hp : Interior p) :
    Split (mixMass p) (extractU p) (extractAlpha p) := by
  rcases hp with ⟨hWeight,hx,hy,hz,hw⟩
  have hμ : 0 < 1-p.wt := sub_pos.mpr hWeight.2
  have hnx : 0 < 1-p.x := sub_pos.mpr hx.2
  have hny : 0 < 1-p.y := sub_pos.mpr hy.2
  have hnz : 0 < 1-p.z := sub_pos.mpr hz.2
  have hnw : 0 < 1-p.w := sub_pos.mpr hw.2
  have hu : 0 < p.wt*p.x*p.y := mul_pos (mul_pos hWeight.1 hx.1) hy.1
  have hv : 0 < (1-p.wt)*p.z*p.w := mul_pos (mul_pos hμ hz.1) hw.1
  have hα : 0 < p.wt*p.x*(1-p.y) := mul_pos (mul_pos hWeight.1 hx.1) hny
  have hβ : 0 < (1-p.wt)*p.z*(1-p.w) := mul_pos (mul_pos hμ hz.1) hnw
  refine ⟨hu,by dsimp [mixMass,extractU]; linarith,hα,
    by dsimp [mixMass,extractAlpha]; linarith,?_⟩
  dsimp [mixMass,extractU,extractAlpha]
  have hv' : p.wt*p.x*p.y+(1-p.wt)*p.z*p.w-p.wt*p.x*p.y =
      (1-p.wt)*p.z*p.w := by ring
  rw [hv']
  field_simp [hWeight.1.ne',hx.1.ne',hy.1.ne',hμ.ne',hz.1.ne',hw.1.ne']
  <;> ring

theorem reconstruction_inverse (p : Mix) (hp : Interior p) :
    reconstruct (mixMass p) (extractU p) (extractAlpha p) = p := by
  rcases hp with ⟨hWeight,hx,hy,hz,hw⟩
  have hμ : 0 < 1-p.wt := sub_pos.mpr hWeight.2
  have hny : 0 < 1-p.y := sub_pos.mpr hy.2
  have hnw : 0 < 1-p.w := sub_pos.mpr hw.2
  have hu : 0 < p.wt*p.x*p.y := mul_pos (mul_pos hWeight.1 hx.1) hy.1
  have hv : 0 < (1-p.wt)*p.z*p.w := mul_pos (mul_pos hμ hz.1) hw.1
  have huA : p.wt*p.x*p.y+p.wt*p.x*(1-p.y) = p.wt*p.x := by ring
  have huB : p.wt*p.x*p.y+p.wt*(1-p.x)*p.y = p.wt*p.y := by ring
  have hvId : p.wt*p.x*p.y+(1-p.wt)*p.z*p.w-p.wt*p.x*p.y =
      (1-p.wt)*p.z*p.w := by ring
  have hβId : p.wt*p.x*(1-p.y)+(1-p.wt)*p.z*(1-p.w)-p.wt*p.x*(1-p.y) =
      (1-p.wt)*p.z*(1-p.w) := by ring
  have hvC : (1-p.wt)*p.z*p.w+(1-p.wt)*(1-p.z)*p.w = (1-p.wt)*p.w := by ring
  have hvA : (1-p.wt)*p.z*p.w+(1-p.wt)*p.z*(1-p.w) = (1-p.wt)*p.z := by ring
  apply Mix.ext <;> dsimp [reconstruct,mixMass,extractU,extractAlpha]
  · rw [huA,huB]
    field_simp [hWeight.1.ne',hx.1.ne',hy.1.ne']
    <;> ring
  · rw [huB]
    field_simp [hWeight.1.ne',hy.1.ne']
    <;> ring
  · rw [huA]
    field_simp [hWeight.1.ne',hx.1.ne']
    <;> ring
  · rw [hvId,hvC]
    field_simp [hμ.ne',hw.1.ne']
    <;> ring
  · rw [hvId,hβId,hvA]
    field_simp [hμ.ne',hz.1.ne']
    <;> ring

end EqualInputContractions
