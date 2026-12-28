module

public import LinkedNetwork.Mesh

set_option autoImplicit false

@[expose] public section

namespace LinkedNetwork
noncomputable section
open Finset
open scoped Classical

open Filter Topology

variable {n b v : ℕ}

/-- `thm:prune` A certified lower bound above the upper bound of a box strictly excludes all its candidates. -/
theorem Proof.prune {n : ℕ} (B : Box n) (Y : Data n) (m k : ℕ) (w : Candidate n)
    (h : B.estimate Y m k + B.width m k < w.fit Y m k - w.error m k)
    (c : Candidate n) (hc : B.contains c) : c.value Y < w.value Y := by
  obtain ⟨x,e,rfl⟩ := hc
  have l := (abs_le.mp (Proof.certificate w.N w.w Y m k).2.1).1
  have r := (abs_le.mp (Proof.enclosure B.N e Y m k)).2
  simp only [Box.estimate,Box.width,Candidate.fit,Candidate.error,Candidate.value] at h ⊢
  linarith

lemma base_limit (N : Network n v) (R : Rectangle n b v) :
    Tendsto (fun m => base N R m m) atTop (𝓝 0) := by
  have a : R.l.dna.refresh ≤ clock R.u.dna := R.refresh.trans (clock_ge _)
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one
    (sub_nonneg.mpr ((div_le_one (clock_pos _)).mpr a))
    (sub_lt_self 1 (div_pos R.l.dna.positive (clock_pos R.u.dna)))
  simpa only [base,mul_zero,add_zero] using
    (Proof.budget_limit (plan N R.u)).add (h.const_mul (n:ℝ))

lemma tolerance_limit (N : Network n v) (R : Rectangle n b v) (m k : ℕ) :
    Tendsto (tolerance N R m k) atTop (𝓝 (base N R m k)) := by
  have h : Tendsto mesh atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have e := (h.mul_const (cost N R m k)).const_add (base N R m k)
  rw [zero_mul, add_zero] at e
  exact e

/-- `thm:precision` A finite family of parameter rectangles admits common truncation and grid tolerances. -/
theorem Proof.precision {n : ℕ} (S : Finset (Domain n)) {ε : ℝ} (hε : 0 < ε) :
    ∃ m r : ℕ, ∀ D ∈ S, D.bound m m r < ε := by
  have h : ∀ᶠ m : ℕ in atTop, ∀ D ∈ S, base D.network D.bounds m m < ε :=
    (eventually_all_finset S).mpr fun D _ =>
      (base_limit D.network D.bounds).eventually_lt_const hε
  obtain ⟨m,g⟩ := h.exists
  have u : ∀ᶠ r : ℕ in atTop, ∀ D ∈ S, D.bound m m r < ε :=
    (eventually_all_finset S).mpr fun D hD =>
      (tolerance_limit D.network D.bounds m m).eventually_lt_const (g D hD)
  exact ⟨m,u.exists⟩

lemma grid_trial (D : Domain n) (z : Point D.b D.v) (Y : Data n) (m k r : ℕ) :
    ∃ c ∈ D.grid r, |(D.candidate z).value Y - c.fit Y m k| ≤ D.bound m k r := by
  obtain ⟨j,h⟩ := Proof.grid_cover D.bounds z r
  exact ⟨D.candidate (node ∘ j),mem_image.mpr ⟨j,mem_univ _,rfl⟩,
    (Proof.enclosure D.network h Y m k).trans
      (Proof.mesh_bound D.network D.bounds j m k)⟩

lemma grid_hit (D : Domain n) (Y : Data n) (m k r : ℕ) {c : Candidate n}
    (hc : c ∈ D.grid r) : |c.value Y - c.fit Y m k| ≤ D.bound m k r := by
  obtain ⟨j,_,rfl⟩ := mem_image.mp hc
  exact (Proof.enclosure D.network (right_order D.bounds j) Y m k).trans
    (Proof.mesh_bound D.network D.bounds j m k)

/-- `thm:fit` Every grid maximizer competes with every continuous point of every candidate topology. -/
theorem Proof.fit {n : ℕ} (S : Finset (Domain n)) (Y : Data n) (m k r : ℕ)
    (ε : ℝ) (h : ∀ D ∈ S, D.bound m k r < ε)
    (c : Candidate n) (hc : c ∈ S.biUnion (Domain.grid r))
    (best : ∀ d ∈ S.biUnion (Domain.grid r), d.fit Y m k ≤ c.fit Y m k) :
    ∀ D ∈ S, ∀ z, (D.candidate z).value Y < c.value Y + 2*ε := by
  intro D hD z
  obtain ⟨d,hd,g⟩ := grid_trial D z Y m k r
  have e := best d (mem_biUnion.mpr ⟨D,hD,hd⟩)
  obtain ⟨A,hA,a⟩ := mem_biUnion.mp hc
  have lo := (abs_le.mp (grid_hit A Y m k r a)).1
  linarith [(abs_le.mp g).2,h A hA,h D hD]

/-- `thm:global` Finite grid trials suffice for any positive absolute likelihood deficit. -/
theorem Proof.global_search {n : ℕ} (S : Finset (Domain n)) (hS : S.Nonempty) (Y : Data n)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ m r : ℕ, (∀ D ∈ S, D.bound m m r < δ/2) ∧
    ∃ c ∈ S.biUnion (Domain.grid r),
      (∀ d ∈ S.biUnion (Domain.grid r), d.fit Y m m ≤ c.fit Y m m) ∧
      ∀ D ∈ S, ∀ z, (D.candidate z).value Y < c.value Y + δ := by
  obtain ⟨m,r,g⟩ := Proof.precision S (half_pos hδ)
  have h : (S.biUnion (Domain.grid r)).Nonempty := hS.biUnion fun _ _ =>
    univ_nonempty.image _
  obtain ⟨c,hc,p⟩ := exists_max_image _ (Candidate.fit Y m m) h
  refine ⟨m,r,g,c,hc,p,?_⟩
  simpa only [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] using
    Proof.fit S Y m m r (δ/2) g c hc p

end
end LinkedNetwork
