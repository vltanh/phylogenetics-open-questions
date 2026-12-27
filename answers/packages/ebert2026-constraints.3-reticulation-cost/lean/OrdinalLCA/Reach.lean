module

public import OrdinalLCA.Normal

open scoped Classical Topology

@[expose] public noncomputable section

namespace OrdinalLCA

open Finset

namespace Cell

variable {W : ℕ → ℕ} {k i l x : ℕ} {a b : Node W k}

def hub (W : ℕ → ℕ) {k i : ℕ} (h : i ≤ k) : Node W k :=
  ⟨start W i, Nat.lt_succ_of_le (start_mono W h)⟩

lemma from_hub (hw : 0 < W i) (hi : i < k) (hx : x ≤ span (W i))
    (ha : a.val = start W i + x) : Below (graph W k) a (hub W hi.le) := by
  induction x using Nat.strong_induction_on generalizing a with
  | ind x ih =>
    by_cases hx0 : x = 0
    · have he : a = hub W hi.le := Fin.ext (by simpa [hub, hx0] using ha)
      rw [he]
      exact Below.refl _
    have ex : ∃ y, arc (W i) y x := by
      rcases parents hw (Nat.pos_of_ne_zero hx0) hx with hh | hh
      · obtain ⟨b, hb⟩ := hh.2
        exact ⟨b, (hb b).mpr rfl⟩
      · obtain ⟨b, c, _, hb⟩ := hh.2
        exact ⟨b, (hb b).mpr (.inl rfl)⟩
    obtain ⟨y, hy⟩ := ex
    have hyx := (arc_info hy).1
    let b := atCell W hi y (hyx.le.trans hx)
    have he : graph W k b a = true := graph_iff.mpr ⟨_, hi, y, x, rfl, ha, hy⟩
    exact (Below.edge he).trans (ih y hyx (hyx.le.trans hx) rfl)

lemma to_hub (hw : 0 < W i) (hi : i < k) (hx : x < boundary (W i))
    (ha : a.val = start W i + x) : Below (graph W k) (hub W hi) a := by
  induction a using (wellFounded_gt (α := Node W k)).induction generalizing x with
  | h a ih =>
    obtain ⟨y, he, hy⟩ := internal_next hw hx
    let b := atCell W hi y (arc_info he).2.2
    have hab : graph W k a b = true := graph_iff.mpr ⟨_, hi, x, y, ha, rfl, he⟩
    rcases hy with hy | hy
    · exact (ih b (graph_order W k _ _ hab) hy rfl).trans (Below.edge hab)
    · have hb : b = hub W hi := by
        apply Fin.ext
        change start W i + y = start W (i+1)
        rw [hy, start_succ]
      exact hb ▸ Below.edge hab

lemma chain (hp : ∀ j, 0 < W j) (hi : i ≤ k) (hl : l ≤ k) (hil : i ≤ l) :
    Below (graph W k) (hub W hl) (hub W hi) := by
  induction l, hil using Nat.le_induction with
  | base => exact Below.refl _
  | succ l _ ih =>
    have h : l < k := hl
    have hstep : Below (graph W k) (hub W hl) (hub W h.le) :=
      from_hub (hp l) h le_rfl (start_succ W l)
    exact hstep.trans (ih h.le)

def marker (W : ℕ → ℕ) {k i j : ℕ} (hi : i < k) (hj : j < W i) : Node W k :=
  atCell W hi (mark (W i) j)
    ((marker_tip hj).1.trans (boundaries ((Nat.zero_le _).trans_lt hj)).2).le

def token (W : ℕ → ℕ) {k i j : ℕ} (hi : i < k) (hj : j < W i) : Node W k :=
  atCell W hi (tip (W i) j) (marker_tip hj).2.2.1.le

def spare (W : ℕ → ℕ) {k i j : ℕ} (hi : i < k) (hj : j < W i - 2) : Node W k :=
  atCell W hi (guard (W i) j) (guard_tip hj).2.le

variable {j t : ℕ}

lemma marker_to (hp : ∀ j, 0 < W j) (hi : i < k) (hj : j < W i) :
    Below (graph W k) (hub W hi) (marker W hi hj) :=
  to_hub (hp i) hi (marker_tip hj).1 rfl

lemma compare (hp : ∀ j, 0 < W j) (hi : i < k) (hl : l < k)
    (hj : j < W i) (ht : t < W l) (hil : i < l) :
    Below (graph W k) (marker W hl ht) (marker W hi hj) ∧
      marker W hl ht ≠ marker W hi hj := by
  have hx := ((marker_tip ht).1.trans (boundaries (hp l)).2).le
  have ha := from_hub (hp l) hl hx (a := marker W hl ht) rfl
  refine ⟨(ha.trans (chain hp hi hl.le hil)).trans (marker_to hp hi hj), ?_⟩
  intro he
  have eq := congrArg Fin.val he
  exact (ne_of_lt hil) (unique_cell W ((marker_tip hj).1.trans (boundaries (hp i)).2)
    ((marker_tip ht).1.trans (boundaries (hp l)).2) eq.symm)

lemma private_edge (hi : i < k) (hj : j < W i) :
    graph W k (marker W hi hj) (token W hi hj) = true ∧
      indegree (graph W k) (token W hi hj) = 1 ∧
      outdegree (graph W k) (token W hi hj) = 0 := by
  obtain ⟨hx, htip, hb, he, hn⟩ := marker_tip hj
  have hw := (Nat.zero_le _).trans_lt hj
  refine ⟨graph_iff.mpr ⟨i, hi, mark (W i) j, tip (W i) j, rfl, rfl, he⟩,
    ?_, dead_degree hi htip hb rfl⟩
  rw [in_degree hw hi ((Nat.zero_le _).trans_lt (hx.trans_le htip)) hb.le rfl, ite_eq_right hn]

lemma lca (hp : ∀ j, 0 < W j) (hi : i < k) (hj : j < W i) :
    LCA (graph W k) (finish W k) (token W hi hj) (marker W hi hj) := by
  obtain ⟨he, hone, hleaf⟩ := private_edge hi hj
  refine ⟨(chain hp hi (le_refl _) hi).trans (marker_to hp hi hj), Below.edge he, ?_⟩
  intro v hx hv
  have hn : token W hi hj ≠ v := by
    intro he
    have hfinish := hx.leaf (he ▸ hleaf)
    have hlt : (token W hi hj).val < (finish W k).val :=
      earlier W hi (marker_tip hj).2.2.1
    exact hlt.ne (congrArg Fin.val (he.trans hfinish.symm))
  exact hv.lift hn he hone

lemma forbid (hi : i < k) (hj : j < W i) (ht : t < W i) (hne : j ≠ t) :
    ¬ Below (graph W k) (token W hi hj) (marker W hi ht) := by
  have hw := (Nat.zero_le _).trans_lt hj
  have hbound := (boundaries hw).2
  have hlt : (marker W hi ht).val < (token W hi hj).val :=
    Nat.add_lt_add_left ((marker_tip ht).1.trans_le (marker_tip hj).2.1) _
  intro h
  obtain ⟨he, hone, _⟩ := private_edge hi hj
  have hm := h.lift (fun hh => hlt.ne (congrArg Fin.val hh.symm)) he hone
  have hdiff : marker W hi ht ≠ marker W hi hj := by
    intro hh
    have := congrArg Fin.val hh
    simp only [marker, atCell, mark] at this
    omega
  obtain ⟨v, ev, hv⟩ := hm.first hdiff
  obtain ⟨y, hy, ey⟩ := (graph_out hi ((marker_tip ht).1.trans hbound) rfl).mp ev
  by_cases hn : y = tip (W i) t
  · have hvt : v = token W hi ht := Fin.ext (by rw [hy, hn]; rfl)
    have hleaf := hv.leaf (hvt.symm ▸ (private_edge hi ht).2.2)
    have heq := congrArg Fin.val (hleaf.trans hvt)
    exact ((Nat.add_lt_add_left ((marker_tip hj).1.trans_le (marker_tip ht).2.1)
      (start W i)).ne heq)
  have hle : v.val ≤ start W i + mark (W i) j := hv.le (graph_order W k)
  rw [hy] at hle
  exact (marker_next ht ey hn j hj).not_ge (Nat.le_of_add_le_add_left hle)

end Cell
end OrdinalLCA
