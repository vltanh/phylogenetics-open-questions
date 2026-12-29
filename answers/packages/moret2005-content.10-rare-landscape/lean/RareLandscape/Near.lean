module

public import RareLandscape.Bound

@[expose] public noncomputable section

open RareLandscape Finset Filter Asymptotics
open scoped Topology

namespace RareLandscapeProof

variable {S X V I : Type*} [Fintype S] [Fintype V] [DecidableEq V] [DecidableEq S]
variable [Fintype X] [DecidableEq X]
variable (P : Truth S X V) (F : Fit S P.pi) (T : Tree X V)
variable {l : Filter I} {ε β : I → ℝ} {r : ℝ}
open Real

def ProfileTerm (ε : ℝ) : ℝ := (Profile P F T ε - Center P F T ε) / ε

/-- Nonvacuity of the family of near-optimal times. -/
theorem near_exists : ∃ t : ℝ → Times V, NearOptimal P F T t := by
  have h : ∀ᶠ u in RightZero, ∀ y, 0 < Residue P F T u (fun _ => 1) y :=
    eventually_all.mpr fun y => (residue_limit P F T (fun _ => fun _ => 1)
      (fun _ => 1) rightRay (fun _ _ => tendsto_const_nhds) y).eventually_const_lt
      (poly_pos P F T _ (fun _ _ => zero_lt_one) y)
  obtain ⟨u,hu,hpos⟩ := (right_pos.and h).exists
  have hv (x : ℝ) : ValidTime P F T x (scaled u (fun _ => 1)) :=
    ⟨fun _ _ => (mul_pos hu zero_lt_one).le,
      fun y _ => (div_pos_iff_of_pos_right (pow_pos hu _)).mp (hpos y)⟩
  have hx (x : ℝ) : ∃ t, ValidTime P F T x t ∧
      (0 < x → Profile P F T x - x ^ 2 < FitScore P F T x t) := by
    by_cases h : 0 < x
    · have hn : {r | ∃ t, ValidTime P F T x t ∧ r = FitScore P F T x t}.Nonempty :=
        ⟨_,_,hv x,rfl⟩
      obtain ⟨_,⟨t,ht,rfl⟩,hb⟩ := exists_lt_of_lt_csSup hn
        (sub_lt_self (Profile P F T x) (pow_pos h 2))
      exact ⟨t,ht,fun _ => hb⟩
    exact ⟨_,hv x,fun hp => False.elim (h hp)⟩
  choose t ht hg using hx
  refine ⟨t,fun x _ => ht x,tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds right_tends ?_ ?_⟩
  · filter_upwards [right_pos] with x h using div_nonneg
      (sub_nonneg.mpr (below_profile P F T _ h.le _ (ht x))) h.le
  filter_upwards [right_pos] with x h
  rw [div_le_iff₀ h,id_eq]
  linarith [hg x h]

lemma near_bound (hs : 2 ≤ Fintype.card S) (t : ℝ → Times V) (ht : NearOptimal P F T t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x in RightZero, ∀ e ∈ T.arcs,
      0 ≤ ratio x (t x) e ∧ ratio x (t x) e ≤ C := by
  obtain ⟨C,δ,hδ,hC,h⟩ := competitive_lengths P F T hs
  refine ⟨C,hC,?_⟩
  filter_upwards [right_pos, right_tends.eventually_lt_const hδ,
    ht.2.eventually_lt_const zero_lt_one,
    trial_valid P F T (fun _ => 1) (fun _ _ => zero_lt_one) rightRay] with x hx hx' h₀ hv
  refine ratio_bound T x hx (t x) (ht.1 x hx).1 C (h x _ hx hx' (ht.1 x hx) ?_)
  have hu := below_profile P F T _ hx.le _ hv
  rw [show scaled (id x) (fun _ : V × V => 1) = fun _ => x by funext e; simp [scaled]] at hu
  rw [div_lt_iff₀ hx] at h₀
  linarith

lemma trial_below (he : Ray l ε) (v : Times V) (hv : ∀ e ∈ T.arcs, 0 < v e) :
    ∀ᶠ i in l, Reduced P F T (ε i) (scaled (ε i) v) ≤ ProfileTerm P F T (ε i) := by
  filter_upwards [he.pos,trial_valid P F T v hv he] with i hi h
  exact div_le_div_of_nonneg_right (sub_le_sub_right (below_profile P F T _ hi.le _ h) _) hi.le


def Approaching (l : Filter I) (ε : I → ℝ) (t : I → Times V) : Prop :=
  (∀ᶠ i in l, ValidTime P F T (ε i) (t i)) ∧
  Tendsto (fun i => (Profile P F T (ε i) - FitScore P F T (ε i) (t i)) / ε i) l (𝓝 0)

lemma near_family (t : ℝ → Times V) (ht : NearOptimal P F T t) (he : Ray l ε) :
    Approaching P F T l ε (t ∘ ε) :=
  ⟨he.pos.mono fun i hi => ht.1 (ε i) hi, ht.2.comp he.right⟩

lemma near_proxy (t : I → Times V) (ht : Approaching P F T l ε t)
    (he : Ray l ε) (w : Times V) (hw : NonnegTimes T w)
    (hz : ∀ e ∈ T.arcs, Tendsto (fun i => ratio (ε i) (t i) e) l (𝓝 (w e)))
    (u : Pattern X S → ℝ) (hu : ∀ y, LeadingPoly T P.pi F.Q w y < u y) :
    ∃ G : I → ℝ, Tendsto G l
      (𝓝 (C1 P + LogCoeff P u - ExitRate P.pi F.Q * Length T w)) ∧
      ∀ᶠ i in l, ProfileTerm P F T (ε i) ≤ G i := by
  have hr : Tendsto (fun i => ε i / ε i) l (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [he.pos] with i hi using (div_self hi.ne').symm
  obtain ⟨G,hG,hg⟩ := ratio_proxy P F T t w he he hr (by simp) hz ht.1 hw u hu
  have h := hG.add ht.2
  rw [one_mul,add_zero] at h
  refine ⟨_,h,?_⟩
  filter_upwards [hg] with i hi
  simp only [ProfileTerm] at hi ⊢
  simp only [div_eq_mul_inv,sub_mul] at hi ⊢
  linarith

end RareLandscapeProof
