module

public import OrdinalLCA.Reach

open scoped Classical Topology

@[expose] public noncomputable section

namespace OrdinalLCA

open Finset

theorem binary_balance {n : ℕ} (E : Edges n) (root : Fin n) (h : BinaryNormal E root) :
    2 * (univ.filter (fun v => outdegree E v = 0)).card + 2 * (hybrids E).card = n+1 := by
  have hand : ∑ v, indegree E v = ∑ v, outdegree E v := by
    simp only [indegree, outdegree, card_filter]
    rw [sum_comm]
  have local_eq (v : Fin n) :
      outdegree E v + 2 * (if outdegree E v = 0 then 1 else 0) +
        2 * (if 2 ≤ indegree E v then 1 else 0) =
        indegree E v + 1 + (if v = root then 1 else 0) := by
    by_cases he : v = root
    · simp [he, h.2.1, h.2.2.1]
    have := h.2.2.2.1 v he
    split_ifs <;> omega
  have hsum := sum_congr (s₁ := univ) rfl (fun v _ => local_eq v)
  simp only [sum_add_distrib, ← mul_sum, ← card_filter, hand, sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one, filter_eq', mem_univ, ite_true, card_singleton] at hsum
  unfold hybrids
  omega

namespace Cell

lemma span_size {w : ℕ} (hw : 0 < w) : span w = 2 * (w + (w-2) + (w-1)) := by
  unfold span
  split <;> omega

def extend {h : ℕ} (width : Fin h → ℕ) (i : ℕ) : ℕ :=
  if hi : i < h then width ⟨i, hi⟩ else 1

lemma extend_pos {h : ℕ} {width : Fin h → ℕ} (hp : ∀ i, 0 < width i) :
    ∀ i, 0 < extend width i := by
  intro i
  unfold extend
  split
  · exact hp _
  · exact one_pos

@[simp] lemma extend_old {h : ℕ} (width : Fin h → ℕ) (i : Fin h) :
    extend width i.val = width i := by simp [extend, i.isLt]

lemma extension_sum {h : ℕ} (width : Fin h → ℕ) (s : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ range (h+s), f (extend width i) = (∑ i, f (width i)) + s * f 1 := by
  rw [sum_range_add, ← Fin.sum_univ_eq_sum_range (fun i => f (extend width i)) h]
  simp [extend]

lemma retic_count {h : ℕ} {width : Fin h → ℕ} (hp : ∀ i, 0 < width i) (s : ℕ) :
    (hybrids (graph (extend width) (h+s))).card = reticulationBound width := by
  rw [merge_count (extend_pos hp),
    Fin.sum_univ_eq_sum_range (fun i => extend width i - 1) (h+s),
    extension_sum width s (fun w => w - 1)]
  simp [reticulationBound]

lemma leaf_count {h : ℕ} (hh : 0 < h) {width : Fin h → ℕ} (hp : ∀ i, 0 < width i) (s : ℕ) :
    (univ.filter (fun v => outdegree (graph (extend width) (h+s)) v = 0)).card =
      (∑ i, width i) + 1 + guardBound width + s := by
  have hk : 0 < h+s := by omega
  have ht := binary_balance _ _ (normal (extend_pos hp) hk)
  have hstart : start (extend width) (h+s) =
      2 * ((∑ i, width i) + guardBound width + reticulationBound width + s) := by
    unfold start
    rw [extension_sum]
    have hsum := sum_congr (s₁ := univ) rfl fun i _ => span_size (hp i)
    rw [hsum, ← mul_sum, sum_add_distrib, sum_add_distrib]
    unfold guardBound reticulationBound
    rw [show span 1 = 2 by rfl]
    ring
  rw [retic_count hp] at ht
  omega

end Cell
end OrdinalLCA
