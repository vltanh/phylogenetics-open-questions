module

public import OrderedDisplays.Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section

namespace OrderedDisplays

namespace Network

variable {X V W : Type} {N : Net X V} {M : Net X W}
  {u w : Node X} {a b : Arc X} {p q r : Route X} {i j : Key X} {x : X} {d : ℝ}

lemma attenuation_order {d t : ℝ} : attenuation d ≤ attenuation t ↔ t ≤ d := by
  rw [attenuation,attenuation,Real.exp_le_exp]
  constructor <;> intro h <;> linarith

lemma attenuation_eq {d t : ℝ} : attenuation d = attenuation t ↔ d = t := by
  constructor
  · intro h
    exact le_antisymm (attenuation_order.mp h.ge) (attenuation_order.mp h.le)
  · exact congrArg attenuation

variable [Fintype X] [DecidableEq X]

def decoder (k : ℝ) (e : Column X → ℝ) : Display X := fun i j d =>
  corrRoot e i.1 = k * attenuation i.2 ∧ corrRoot e j.1 = k * attenuation j.2 ∧
    attenuation i.2 * attenuation j.2 ≤ corr e i.1 j.1 * attenuation d ^ 2

namespace Net

variable [Fintype V] [DecidableEq V] {R : N.Space → X → Route X}

theorem read_display (h : N.Sound) (hr : N.Tracks R) {k : ℝ} (hk : 0 < k) (s : N.Space) :
    decoder k (N.emission k R s) = N.view s := by
  funext i j d
  obtain ⟨S⟩ := h.2.2.1
  obtain ⟨r,hp,hq,hmax,he⟩ := common_route h (hr s i.1) (hr s j.1)
  have eq := taxa_moment h hr k s i.1 j.1 hp he
  have pos : 0 < corr (N.emission k R s) i.1 j.1 := by
    have ha := mul_pos (attenuation_pos (length (R s i.1))) (attenuation_pos (length (R s j.1)))
    rw [← eq] at ha
    exact pos_of_mul_pos_left ha (sq_nonneg _)
  have hd : Common (R s i.1) (R s j.1) d ↔ d ≤ length r := by
    constructor
    · rintro ⟨t,ht,ht',hl⟩
      obtain ⟨_,hu⟩ := ((hr s i.1).mono (selected_graph s)).suffix hp
      exact hl.trans (hu.dist S (hmax t ht ht'))
    · exact fun h' => ⟨r,hp,hq,h'⟩
  have aux : N.view s i j d ↔ length (R s i.1) = i.2 ∧ length (R s j.1) = j.2 ∧ d ≤ length r := by
    constructor
    · rintro ⟨p,q,hi,hj,hm⟩
      have hp := selected_unique h hi.1 (hr s i.1)
      have hq := selected_unique h hj.1 (hr s j.1)
      subst p q
      exact ⟨hi.2,hj.2,hd.mp hm⟩
    · rintro ⟨hi,hj,hm⟩
      exact ⟨_,_,⟨hr _ _,hi⟩,⟨hr _ _,hj⟩,hd.mpr hm⟩
  apply propext
  rw [decoder,reference_moment h hr,reference_moment h hr,
    mul_right_inj' hk.ne',mul_right_inj' hk.ne',attenuation_eq,attenuation_eq,aux]
  refine and_congr_right fun hx => and_congr_right fun hy => ?_
  rw [← hx,← hy,← eq,mul_le_mul_iff_right₀ pos,sq_le_sq₀ (attenuation_pos _).le
    (attenuation_pos _).le,attenuation_order]

/-- Pointwise recovery from a finite alignment law under symmetric mutations. -/
theorem symmetric_network_sites [Fintype W] [DecidableEq W]
    (N : Net X V) (M : Net X W) (h : N.Sound) (h' : M.Sound)
    (R : N.Space → X → Route X) (T : M.Space → X → Route X)
    (hr : N.Tracks R) (ht : M.Tracks T) (k : ℝ) (hk : 0 < k) (hu : k < 1)
    (hw : ∀ word : List (Column X),
      word.length < 2^(∑ i, ((labels (N.tree i)).length - 1)) +
        2^(∑ i, ((labels (M.tree i)).length - 1)) →
      N.siteData k R word = M.siteData k T word) :
    N.graph = M.graph ∧
    ∃ e : V ≃ W, ∀ i, N.tag i = M.tag (e i) ∧ Same (N.tree i) (M.tree (e i)) :=
  network_sites N M h h' (N.emission k R) (M.emission k T)
    (emission_probability h R hk.le hu) (emission_probability h' T hk.le hu)
    (decoder k) (read_display h hr hk) (read_display h' ht hk) hw

end Net

end Network

end OrderedDisplays
