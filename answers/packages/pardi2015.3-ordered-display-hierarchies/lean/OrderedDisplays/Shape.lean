module

public import OrderedDisplays.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace OrderedDisplays

variable {L : Type} {x y : L} {a b c d t : Hierarchy L} {p q r s : ℝ}

open Hierarchy

lemma Switch.flip (h : Switch p r) : Switch (1-p) r := by
  unfold Switch at *
  rw [sub_sub_cancel]
  exact ⟨sub_pos.mpr h.2.1, sub_lt_self _ h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2,
    h.2.2.2.2.1⟩

lemma Switch.ne (h : Switch p r) : r ≠ 0 := abs_pos.mp h.2.2.1

lemma Switch.odds (h : Switch p r) : 0 < (1-p)/p := div_pos (sub_pos.mpr h.2.1) h.1

lemma Valid.switch (h : Valid (fork p r a b)) : Switch p r := by
  obtain ⟨_, h⟩ := h
  rw [Parameters] at h
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1⟩

lemma Valid.left (h : Valid (fork p r a b)) : Valid a := by
  obtain ⟨n, h⟩ := h
  rw [labels, List.nodup_append] at n
  rw [Parameters] at h
  exact ⟨n.1,h.2.2.2.2.2.2.1⟩

lemma Valid.right (h : Valid (fork p r a b)) : Valid b := by
  obtain ⟨n, h⟩ := h
  rw [labels, List.nodup_append] at n
  rw [Parameters] at h
  exact ⟨n.2.1,h.2.2.2.2.2.2.2⟩

lemma Valid.separate (h : Valid (fork p r a b)) (hx : x ∈ labels a)
    (hy : y ∈ labels b) : x ≠ y := by
  have n := h.1
  rw [labels, List.nodup_append] at n
  exact n.2.2 _ hx _ hy

lemma Valid.noR (h : Valid (fork p r a b)) (hx : x ∈ labels a) : x ∉ labels b :=
  fun hy => h.separate hx hy rfl

lemma Valid.noL (h : Valid (fork p r a b)) (hx : x ∈ labels b) : x ∉ labels a :=
  fun hy => h.separate hy hx rfl

lemma Valid.flip (h : Valid (fork p r a b)) : Valid (fork (1-p) r b a) := by
  obtain ⟨hp,hq,hr,hs,hu,hv⟩ := h.switch.flip
  exact ⟨by rw [labels, List.nodup_append]
            exact ⟨h.right.1,h.left.1,fun _ hx _ hy => (h.separate hy hx).symm⟩,
    by rw [Parameters]; exact ⟨hp,hq,hr,hs,hu,hv,h.right.2,h.left.2⟩⟩

lemma labels_nonempty (t : Hierarchy L) : ∃ i, i ∈ labels t := by
  induction t with
  | leaf i => exact ⟨i, by simp [labels]⟩
  | fork _ _ _ _ ia _ =>
    obtain ⟨i,hi⟩ := ia
    exact ⟨i,by simp [labels,hi]⟩

lemma memL {r p : ℝ} {b : Hierarchy L} (h : x ∈ labels a) :
    x ∈ labels (fork p r a b) := by simp [labels,h]

lemma memR {r p : ℝ} {a : Hierarchy L} (h : x ∈ labels b) :
    x ∈ labels (fork p r a b) := by simp [labels,h]

variable [DecidableEq L]

lemma marginal_zero (hx : x ∉ labels t) : marginal x t = 0 := by
  induction t with
  | leaf i => simp [labels] at hx; simp [marginal,hx]
  | fork _ _ _ _ ia ib =>
    simp [labels] at hx
    simp [marginal, ia hx.1, ib hx.2]

lemma marginal_L (h : Valid (fork p r a b)) (hx : x ∈ labels a) :
    marginal x (fork p r a b) = p * marginal x a := by
  simp [marginal, marginal_zero (h.noR hx)]

lemma marginal_R (h : Valid (fork p r a b)) (hx : x ∈ labels b) :
    marginal x (fork p r a b) = (1-p) * marginal x b := by
  simp [marginal, marginal_zero (h.noL hx)]

lemma marginal_pos (h : Valid t) (hx : x ∈ labels t) : 0 < marginal x t := by
  induction t with
  | leaf i => simp [labels] at hx; simp [marginal,hx]
  | fork p r a b ia ib =>
    rw [labels,List.mem_append] at hx
    rcases hx with hx|hx
    · rw [marginal_L h hx]
      exact mul_pos h.switch.1 (ia h.left hx)
    · rw [marginal_R h hx]
      exact mul_pos h.switch.flip.1 (ib h.right hx)

lemma support (h : Valid t) : x ∈ labels t ↔ 0 < marginal x t :=
  ⟨marginal_pos h,fun hx => by
    by_contra h'
    exact hx.ne' (marginal_zero h')⟩

lemma total_mass {U : Finset L} (h : ∀ i ∈ labels t, i ∈ U) :
    (∑ i ∈ U, marginal i t) = 1 := by
  induction t with
  | leaf i =>
    have hi := h i (by simp [labels])
    simp [marginal,hi]
  | fork p r a b ia ib =>
    simp only [marginal, Finset.sum_add_distrib, ← Finset.mul_sum, ia (fun _ hi => h _ (memL hi)),
      ib (fun _ hi => h _ (memR hi))]
    ring

lemma joint_zero_L (hx : x ∉ labels t) (k : ℕ) (y : L) : joint k x y t = 0 := by
  induction t with
  | leaf i => simp [labels] at hx; simp [joint,hx]
  | fork _ _ _ _ ia ib =>
    simp [labels] at hx
    simp [joint, ia hx.1, ib hx.2, marginal_zero hx.1, marginal_zero hx.2]

lemma joint_zero_R (hy : y ∉ labels t) (k : ℕ) (x : L) : joint k x y t = 0 := by
  induction t with
  | leaf i => simp [labels] at hy; simp [joint,hy]
  | fork _ _ _ _ ia ib =>
    simp [labels] at hy
    simp [joint, ia hy.1, ib hy.2, marginal_zero hy.1, marginal_zero hy.2]

lemma marginal_flip (i : L) :
    marginal i (fork (1-p) r b a) = marginal i (fork p r a b) := by
  simp [marginal,add_comm]

lemma joint_flip (k : ℕ) (i j : L) :
    joint k i j (fork (1-p) r b a) = joint k i j (fork p r a b) := by
  simp [joint,switchJoint,leftMass]
  ring

lemma norm_flip (i j : L) (k : ℕ) :
    normalizedCross (fork (1-p) r b a) i j k = normalizedCross (fork p r a b) i j k := by
  simp only [normalizedCross,joint_flip,marginal_flip]

lemma norm_split (h : Valid (fork p r a b)) (hx : x ∈ labels a)
    (hy : y ∈ labels b) (k : ℕ) :
    normalizedCross (fork p r a b) x y k = 1 - r^k := by
  have hp := h.switch.1
  have hq := h.switch.flip.1
  have hi := marginal_pos h.left hx
  have hj := marginal_pos h.right hy
  rw [normalizedCross,marginal_L h hx,marginal_R h hy,joint,
    joint_zero_R (h.noL hy),joint_zero_L (h.noR hx),marginal_zero (h.noR hx)]
  simp [switchJoint,leftMass]
  field_simp
  ring

lemma norm_L (h : Valid (fork p r a b)) (hx : x ∈ labels a)
    (hy : y ∈ labels a) (k : ℕ) :
    normalizedCross (fork p r a b) x y k =
      (1 + (1-p)/p * r^k) * normalizedCross a x y k := by
  have hp := h.switch.1
  have hi := marginal_pos h.left hx
  have hj := marginal_pos h.left hy
  rw [normalizedCross,marginal_L h hx,marginal_L h hy,joint,
    joint_zero_L (h.noR hx),marginal_zero (h.noR hx),marginal_zero (h.noR hy)]
  simp [switchJoint,leftMass,normalizedCross]
  field_simp

lemma norm_R (h : Valid (fork p r a b)) (hx : x ∈ labels b)
    (hy : y ∈ labels b) (k : ℕ) :
    normalizedCross (fork p r a b) x y k =
      (1 + (1-(1-p))/(1-p) * r^k) * normalizedCross b x y k := by
  rw [← norm_flip]
  exact norm_L h.flip hx hy k

end OrderedDisplays
