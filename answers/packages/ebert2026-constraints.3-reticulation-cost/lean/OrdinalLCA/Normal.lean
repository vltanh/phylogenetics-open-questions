module

public import OrdinalLCA.Degrees

open scoped Classical Topology

@[expose] public noncomputable section

namespace OrdinalLCA

open Finset

namespace Cell

variable {W : ℕ → ℕ} {k i x : ℕ} {a : Node W k}

lemma start_degree (hp : ∀ j, 0 < W j) (hi : i < k) (ha : a.val = start W i) :
    outdegree (graph W k) a = 2 := by
  have hd := (active_degree (hp i) hi (boundaries (hp i)).1
    (a := a) (by simpa using ha)).1
  simpa [hybrid] using hd

lemma out_safe (hp : ∀ j, 0 < W j) (a : Node W k) (ho : 0 < outdegree (graph W k) a) :
    safe (graph W k) a := by
  have hx : a.val < start W k := by
    by_contra hn
    have he : a = finish W k := Fin.ext (by change a.val = start W k; omega)
    exact (ho.ne') (he.symm ▸ end_degree W k)
  obtain ⟨i, hi, x, hx', ha⟩ := partition W k _ hx
  by_cases h : x < boundary (W i)
  · exact (active_degree (hp i) hi h ha).2
  · exact False.elim (ho.ne' (dead_degree hi (le_of_not_gt h) hx' ha))

lemma hybrid_info (hx : hybrid (W i) x) : x < boundary (W i) ∧ x < span (W i) := by
  unfold hybrid at hx
  unfold boundary span
  split <;> omega

lemma nonroot (hp : ∀ j, 0 < W j) (a : Node W k) (hne : a ≠ entrance W k) :
    (indegree (graph W k) a = 1 ∧
        (outdegree (graph W k) a = 0 ∨ outdegree (graph W k) a = 2)) ∨
      (indegree (graph W k) a = 2 ∧ outdegree (graph W k) a = 1) := by
  obtain ⟨i, hi, x, hx, hx', ha⟩ := incoming a hne
  rw [in_degree (hp i) hi hx hx' ha]
  by_cases he : hybrid (W i) x
  · rw [ite_eq_left he, (active_degree (hp i) hi (hybrid_info he).1 ha).1, ite_eq_left he]
    exact .inr ⟨rfl, rfl⟩
  rw [ite_eq_right he]
  refine .inl ⟨rfl, ?_⟩
  rcases eq_or_lt_of_le hx' with h | h
  · have ha' : a.val = start W (i+1) := by rw [start_succ, ha, h]
    by_cases hn : i+1 < k
    · exact .inr (start_degree hp hn ha')
    have hlast : i+1 = k := by omega
    have hfin : a = finish W k := Fin.ext (ha'.trans (congrArg _ hlast))
    exact .inl (hfin.symm ▸ end_degree W k)
  by_cases h' : x < boundary (W i)
  · exact .inr ((active_degree (hp i) hi h' ha).1.trans (ite_eq_right he))
  exact .inl (dead_degree hi (le_of_not_gt h') h ha)

lemma normal (hp : ∀ j, 0 < W j) (hk : 0 < k) :
    BinaryNormal (graph W k) (entrance W k) := by
  refine ⟨graph_order W k, entry_degree W k, start_degree hp hk (start_zero W).symm,
    nonroot hp, fun a ha => (out_safe hp a ha).1, ?_⟩
  intro a b c hne hab hac hbc
  have hpos : 0 < outdegree (graph W k) a :=
    card_pos.mpr ⟨b, mem_filter.mpr ⟨mem_univ b, hab⟩⟩
  have ht := graph_order W k
  rcases (out_safe hp a hpos).2 b c hne hab hac with h | h
  · exact (ht a c hac).not_ge ((hbc.lift hne hab h).le ht)
  · exact hne (hbc.leaf h)

def merge (w j : ℕ) := 2*(w-2)+3+2*j

lemma merge_info {w j : ℕ} (hj : j < w-1) : 0 < merge w j ∧ hybrid w (merge w j) := by
  unfold merge hybrid
  omega

lemma merge_onto {w : ℕ} (hx : hybrid w x) : ∃ j < w-1, x = merge w j := by
  refine ⟨(x - (2*(w-2)+3))/2, ?_⟩
  unfold hybrid at hx
  unfold merge
  omega

def merge_node (W : ℕ → ℕ) {k : ℕ} (p : Σ i : Fin k, Fin (W i.val-1)) : Node W k :=
  atCell W p.1.isLt (merge (W p.1.val) p.2.val)
    (hybrid_info (W := W) (i := p.1.val) (merge_info p.2.isLt).2).2.le

lemma merge_injective (W : ℕ → ℕ) (k : ℕ) :
    Function.Injective (merge_node W (k := k)) := by
  rintro ⟨i, j⟩ ⟨l, t⟩ he
  have hj := (hybrid_info (W := W) (i := i.val) (merge_info j.isLt).2).2
  have ht := (hybrid_info (W := W) (i := l.val) (merge_info t.isLt).2).2
  have he' := congrArg Fin.val he
  change start W i.val + merge (W i.val) j.val = start W l.val + merge (W l.val) t.val at he'
  have hil := Fin.ext (unique_cell W hj ht he')
  subst l
  have heq : j = t := by unfold merge at he'; omega
  subst t
  rfl

lemma merge_count (hp : ∀ j, 0 < W j) (k : ℕ) :
    (hybrids (graph W k)).card = ∑ i : Fin k, (W i.val - 1) := by
  have he : hybrids (graph W k) = univ.image (merge_node W (k := k)) := by
    ext a
    simp only [hybrids, mem_filter, mem_univ, true_and, mem_image, true_and]
    constructor
    · intro ha
      have hn : a ≠ entrance W k := by
        rintro rfl
        rw [entry_degree] at ha
        omega
      obtain ⟨i, hi, x, hx, hx', he⟩ := incoming a hn
      rw [in_degree (hp i) hi hx hx' he] at ha
      have hh : hybrid (W i) x := by split at ha <;> first | assumption | omega
      obtain ⟨j, hj, rfl⟩ := merge_onto hh
      exact ⟨⟨⟨i, hi⟩, ⟨j, hj⟩⟩, Fin.ext he.symm⟩
    · rintro ⟨⟨i, j⟩, rfl⟩
      have hm := merge_info j.isLt
      rw [in_degree (hp i.val) i.isLt hm.1 (hybrid_info (W := W) (i := i.val) hm.2).2.le rfl,
          ite_eq_left hm.2]
  rw [he, card_image_of_injective _ (merge_injective W k), card_univ, Fintype.card_sigma]
  simp

end Cell
end OrdinalLCA
