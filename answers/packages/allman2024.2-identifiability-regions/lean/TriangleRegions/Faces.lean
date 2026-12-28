module

public import TriangleRegions.FaceDefs
public import TriangleRegions.Perturb

@[expose] public section

noncomputable section
namespace TriangleRegions
open scoped Classical

open Filter Set Topology

theorem separate_faces {ι : Type} [Finite ι] {r : ℝ} {f : ι → ℝ → ℝ}
    (cont : ∀ i, ContinuousAt (f i) r)
    (weak : ∀ i, 0 ≤ f i r)
    (rise : ∀ i, f i r = 0 → ∃ᶠ t in 𝓝 r, 0 < f i t)
    (sep : ¬ collision f r) :
    ∃ᶠ t in 𝓝 r, ∀ i, 0 < f i t := by
  by_cases active : ∃ i, f i r = 0
  · obtain ⟨i,hi⟩ := active
    have others : ∀ᶠ t in 𝓝 r, ∀ j, j ≠ i → 0 < f j t := by
      rw [eventually_all]
      intro j
      by_cases hji : j = i
      · simp [hji]
      have hj := (weak j).lt_of_ne (fun h => sep ⟨j,i,hji,h.symm,hi⟩)
      exact (positive_near hj (cont j)).mono (fun _ h _ => h)
    apply ((rise i hi).and_eventually others).mono
    rintro t ⟨h,k⟩ j
    by_cases e : j = i
    · exact e.symm ▸ h
    exact k j e
  exact frequently_iff.mpr fun hu => ⟨r,mem_of_mem_nhds hu,
    fun i => (weak i).lt_of_ne fun h => active ⟨i,h.symm⟩⟩

variable {v : Ratio} {r : ℝ} {d : Values} {m : Mode}

namespace Ratio

theorem regular.near (h : v.regular r) : ∀ᶠ t in 𝓝 r, v.regular t := by
  have p := positive_near h.2.1 continuousAt_id
  have q := positive_near h.2.2 (show ContinuousAt (D v) r by unfold D A; fun_prop)
  exact (p.and q).mono fun _ h' => ⟨h.1,h'⟩

theorem edge_cont (v : Ratio) (r : ℝ) (i : Edge) : ContinuousAt (v.edge i) r := by
  cases i
  · unfold edge N₁ D F A; fun_prop
  · unfold edge E₁ D A; fun_prop
  · unfold edge N₂ D F A; fun_prop
  unfold edge E₂ D A; fun_prop

theorem feasible.nonneg (h : v.feasible r m) (i : Edge) : 0 ≤ v.edge i r := by
  cases i
  · exact Mode.lower_nonneg h.2.1
  · exact Mode.upper_nonneg h.2.2.1
  · exact Mode.lower_nonneg h.2.2.2.1
  exact Mode.upper_nonneg h.2.2.2.2

theorem edge_rise (s : v.regular r) (i : Edge) :
    v.edge i r = 0 → ∃ᶠ t in 𝓝 r, 0 < v.edge i t := by
  cases i
  · exact N₁_rise s
  · exact E₁_rise s
  · exact N₂_rise s
  exact E₂_rise s

theorem feasible.perturb (h : v.feasible r m) (sep : ¬ collision v.edge r) :
    ∃ᶠ t in 𝓝 r, v.feasible t .strict := by
  have s := separate_faces (v.edge_cont r) h.nonneg (edge_rise h.1) sep
  exact (s.and_eventually h.1.near).mono fun _ z =>
    ⟨z.2,z.1 .zeroH,z.1 .oneH,z.1 .zeroK,z.1 .oneK⟩

theorem regular.unmixed (s : v.regular r) (e : v.a*v.u*r^2 = v.b) : ¬ v.mixed := by
  have u := s.1.1
  have p := s.2.1
  have cert : v.D r = v.a*(r*v.A r + v.u*r^2*(1+r)) := by
    unfold D
    rw [← e]
    ring
  have a := s.1.A_pos p
  have b := pos_of_mul_pos_left (cert ▸ s.2.2 :
    0 < v.a*(r*v.A r + v.u*r^2*(1+r))) (by positivity)
  exact not_or.mpr ⟨not_lt_of_ge b.le,not_lt_of_ge (e ▸ (by positivity : 0 ≤ v.a*v.u*r^2))⟩

end Ratio

namespace Values

theorem face_cont (d : Values) (r : ℝ) (i : Face) : ContinuousAt (d.face i) r := by
  cases i with
  | hybrid e => exact d.ratios.edge_cont r e
  | stemX => unfold face J Ratio.D Ratio.A; fun_prop
  | stemY => unfold face Y; fun_prop
  | stemZ => unfold face Z Ratio.A; fun_prop

theorem feasible.nonneg (h : d.feasible r m) (i : Face) : 0 ≤ d.face i r := by
  cases i with
  | hybrid e => exact h.2.1.nonneg e
  | stemX => exact Mode.lower_nonneg h.2.2.1
  | stemY => exact Mode.lower_nonneg h.2.2.2.1
  | stemZ => exact Mode.lower_nonneg h.2.2.2.2

theorem feasible.rise (s : d.feasible r m) (fold : ¬ d.foldX r) (i : Face) :
    d.face i r = 0 → ∃ᶠ t in 𝓝 r, 0 < d.face i t := by
  cases i with
  | hybrid e => exact Ratio.edge_rise s.2.1.1 e
  | stemX =>
    intro z
    change d.J r = 0 at z
    apply cubic_rise (k:=0) (c:=-d.x*d.ratios.a*d.ratios.u)
      (l:=d.ratios.u-d.x*(d.ratios.a+d.ratios.b+2*d.ratios.a*d.ratios.u*r)) _ z
    · intro turn
      exfalso
      apply fold
      refine ⟨z,mul_left_cancel₀ s.1.1.ne' ?_⟩
      unfold J Ratio.D Ratio.A at z
      linear_combination z - r * turn
    intro δ
    unfold J Ratio.D Ratio.A
    ring
  | stemY =>
    intro z
    change d.Y r = 0 at z
    apply cubic_rise (k:=0) (c:=0) (l:=1-d.y) _ z
    · intro turn
      unfold Y at z
      linarith [congrArg (fun t : ℝ => r*t) turn]
    intro δ
    unfold Y
    ring
  | stemZ =>
    intro z
    change d.Z r = 0 at z
    apply cubic_rise (k:=0) (c:=0) (l:=-d.z*d.ratios.u) _ z
    · exact fun turn => ((mul_neg_of_neg_of_pos (neg_neg_of_pos s.1.2.2.1)
        s.2.1.1.1.1).ne turn).elim
    intro δ
    unfold Z Ratio.A
    ring

theorem feasible.perturb (h : d.feasible r m) (sep : ¬ collision d.face r)
    (fold : ¬ d.foldX r) : ∃ᶠ t in 𝓝 r, d.feasible t .strict := by
  have s := separate_faces (d.face_cont r) h.nonneg (h.rise fold) sep
  exact (s.and_eventually h.2.1.1.near).mono fun _ z =>
    ⟨h.1,⟨z.2,z.1 (.hybrid .zeroH),z.1 (.hybrid .oneH),z.1 (.hybrid .zeroK),
      z.1 (.hybrid .oneK)⟩,z.1 .stemX,z.1 .stemY,z.1 .stemZ⟩

end Values

theorem Ratio.regular.unmixed_ones (s : v.regular r) (i : v.E₁ r = 0) (j : v.E₂ r = 0) :
    ¬ v.mixed := by
  apply s.unmixed
  unfold E₁ at i
  unfold E₂ at j
  linear_combination j-i

theorem Values.feasible.allowed_sep (h : d.feasible r .allowed) (mix : d.ratios.mixed) :
    ¬ collision d.face r := by
  have e : d.ratios.E₁ r = 0 → d.ratios.E₂ r = 0 → False :=
    fun i j => h.2.1.1.unmixed_ones i j mix
  have up : ∀ i, d.face i r = 0 → i = .hybrid .oneH ∨ i = .hybrid .oneK := by
    rintro (i|_|_|_)
    · cases i
      · exact fun z => (ne_of_gt (show 0 < d.ratios.N₁ r from h.2.1.2.1) z).elim
      · exact fun _ => .inl rfl
      · exact fun z => (ne_of_gt (show 0 < d.ratios.N₂ r from h.2.1.2.2.2.1) z).elim
      exact fun _ => .inr rfl
    · exact fun z => (ne_of_gt (show 0 < d.J r from h.2.2.1) z).elim
    · exact fun z => (ne_of_gt (show 0 < d.Y r from h.2.2.2.1) z).elim
    exact fun z => (ne_of_gt (show 0 < d.Z r from h.2.2.2.2) z).elim
  rintro ⟨i,j,ne,a,b⟩
  rcases up i a with rfl|rfl <;> rcases up j b with rfl|rfl
  · exact ne rfl
  · exact e a b
  · exact e b a
  exact ne rfl

theorem Values.feasible.allowed_rise (h : d.feasible r .allowed) (mix : d.ratios.mixed) :
    ∃ᶠ t in 𝓝 r, d.feasible t .strict :=
  h.perturb (h.allowed_sep mix) fun f => h.2.1.1.unmixed f.2 mix

theorem Values.feasible.allowed (h : d.feasible r .strict) : d.feasible r .allowed :=
  ⟨h.1,⟨h.2.1.1,h.2.1.2.1,le_of_lt h.2.1.2.2.1,h.2.1.2.2.2.1,le_of_lt h.2.1.2.2.2.2⟩,
    h.2.2⟩

theorem Values.attainable.near (h : d.attainable .allowed) (mix : d.ratios.mixed) :
    ∀ᶠ e in 𝓝 d, e.attainable .allowed := by
  obtain ⟨_,k⟩ := (Values.chart d .allowed).mp h
  obtain ⟨r,w⟩ := (k.allowed_rise mix).exists
  exact w.near.mono fun e p => (Values.chart e .allowed).mpr ⟨r,p.allowed⟩

end TriangleRegions
