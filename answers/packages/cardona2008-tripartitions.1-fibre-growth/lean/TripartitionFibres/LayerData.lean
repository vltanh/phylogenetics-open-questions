module

public import TripartitionFibres.Intervals

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TripartitionFibresChallenge

namespace Layers
open Network V
variable {n : ℕ} (w : Layout n) {i j : Fin n} {x y : V n}

theorem label_dead (i : Fin n) : (net w).outDegree (label i) = 0 := by
  rw [← card_succ,card_eq_zero]
  ext v
  rw [mem_succ,net_arc]
  simp [outL]

theorem line_reach (x : V n) (j : Fin (2*n+1)) :
    (net w).reaches x (atP j) ↔ onLine w x ∧ stamp w x ≤ 2*j.val := by
  constructor
  · intro hr
    refine ⟨?_,monotone w hr⟩
    cases x with
    | atP _ => trivial
    | label i => cases tip_dead (label_dead w i) hr
    | gate i =>
      by_contra hn
      obtain ⟨p,hp⟩ := hr
      rcases first_edge hp with ⟨h,_⟩ | ⟨v,hv,hr⟩
      · cases h
      have he := (outG w i v).mp ((net_arc w).mp hv)
      rw [he,gKid,ite_eq_right (show ¬ w.pivot i from hn)] at hr
      cases tip_dead (label_dead w i) hr
  · rintro ⟨hl,hv⟩
    cases x with
    | atP i =>
      simp [stamp] at hv
      exact line w (by omega)
    | label _ => exact False.elim hl
    | gate i =>
      have hi : w.pivot i := hl
      have h : (net w).arc (gate i) (afterP w i) = true :=
        (net_arc w).mpr ((outG w _ _).mpr (by simp [gKid,hi]))
      refine reaches_trans (edge_reaches h) (line w ?_)
      change w.p i + 1 ≤ j.val
      simp [stamp] at hv
      omega

theorem label_reach (x : V n) (i : Fin n) :
    (net w).reaches x (label i) ↔ x = label i ∨ (¬ w.pivot i ∧ x = gate i) ∨
      onLine w x ∧ stamp w x ≤ 2*w.p i := by
  constructor
  · rintro ⟨p,hp⟩
    rcases last_edge hp with ⟨h,_⟩|⟨u,q,hu,hq,_⟩
    · exact Or.inl h
    have he : u = tail w i := (net_arc w).mp hu
    rw [he,tail] at hq
    right
    split at hq
    · exact Or.inr ((line_reach w _ _).mp ⟨q,hq⟩)
    rename_i hn
    rcases last_edge hq with ⟨h,_⟩|⟨v,r,hv,hr,_⟩
    · exact Or.inl ⟨hn,h⟩
    right
    rcases (net_arc w).mp hv with h | h
    · rw [h] at hr
      have hh : (net w).reaches x (primary w i) :=
        reaches_trans ⟨r,hr⟩ (line w (w.span i).le)
      exact (line_reach w _ _).mp hh
    · rw [h] at hr
      exact (line_reach w _ _).mp ⟨r,hr⟩
  · rintro (rfl|⟨hn,rfl⟩|⟨hl,hp⟩)
    · exact reaches_self _
    · exact edge_reaches ((net_arc _).mpr (show gate i = tail w i from by simp [tail,hn]))
    · exact reaches_trans ((line_reach w _ _).mpr ⟨hl,hp⟩) (reach_label w i)

variable {w} {u : Layout n} {z : V n}

structure Parallel (w u : Layout n) (x y : V n) : Prop where
  shape : w.pivot = u.pivot
  trunk : onLine w x ↔ onLine u y
  gate : ∀ i, x = V.gate i ↔ y = V.gate i
  label : ∀ i, x = V.label i ↔ y = V.label i
  before : ∀ i, stamp w x ≤ 2*w.p i ↔ stamp u y ≤ 2*u.p i
  early : ∀ i, w.pivot i → (stamp w x ≤ 2*w.s i ↔ stamp u y ≤ 2*u.s i)

namespace Parallel

theorem trans (h : Parallel w w x y) (g : Parallel w u y z) : Parallel w u x z :=
  ⟨g.shape,h.trunk.trans g.trunk,fun i => (h.gate i).trans (g.gate i),
    fun i => (h.label i).trans (g.label i),fun i => (h.before i).trans (g.before i),
    fun i hi => (h.early i hi).trans (g.early i hi)⟩

theorem protect (h : Parallel w u x y) (a b : ℕ)
    (hp : ∀ j, w.p j < a ↔ u.p j < b)
    (ha : stamp w x ≤ 2*a ↔ stamp u y ≤ 2*b) :
    protectedAt w x a ↔ protectedAt u y b := by
  unfold protectedAt
  rw [h.trunk,ha]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply forall_congr'
  intro j
  rw [← h.shape,hp]
  exact forall_congr' fun hj => imp_congr_right fun _ =>
    or_congr (h.early j hj) (by rw [← not_le,← not_le,h.before])

theorem on_label (h : Parallel w u x y) (i : Fin n) :
    ((net w).reaches x (V.label i) ↔ (net u).reaches y (V.label i)) ∧
    ((net w).dominates x (V.label i) ↔ (net u).dominates y (V.label i)) := by
  have hh := h.protect (w.p i) (u.p i)
    (fun j => w.primary.lt_iff_lt.trans u.primary.lt_iff_lt.symm) (h.before i)
  constructor
  · rw [label_reach,label_reach,h.label,h.gate,h.trunk,h.shape,h.before]
  rw [dom_label,dom_label,h.label,h.gate,hh,← h.shape]
  refine or_congr_right (or_congr_right (and_congr_right fun _ => imp_congr_right fun _ => ?_))
  exact forall_congr' fun j => forall_congr' fun hj => imp_congr_right fun _ => h.early j hj

theorem same (h : Parallel w u x y) :
    (net w).profile x = (net u).profile y := by
  have hx : onLine w x → stamp w x ≤ 2*(2*n) :=
    fun hh => by
      cases x with
      | atP t => simp [stamp];omega
      | label _ => exact False.elim hh
      | gate i => simp [stamp];have := w.top i;omega
  have hy : onLine u y → stamp u y ≤ 2*(2*n) :=
    fun hh => by
      cases y with
      | atP t => simp [stamp];omega
      | label _ => exact False.elim hh
      | gate i => simp [stamp];have := u.top i;omega
  have last :
      ((net w).reaches x (lastV n) ↔ (net u).reaches y (lastV n)) ∧
      ((net w).dominates x (lastV n) ↔ (net u).dominates y (lastV n)) := by
    by_cases e : onLine w x
    · have g := h.trunk.mp e
      have he := iff_of_true (hx e) (hy g)
      exact ⟨(line_reach _ _ _).trans ((and_congr h.trunk he).trans (line_reach u y (Fin.last (2*n))).symm),
        (dom_position _ _ _).trans ((h.protect _ _ (fun j => iff_of_true (w.top j) (u.top j))
          he).trans (dom_position u y (Fin.last (2*n))).symm)⟩
    · have g := mt h.trunk.mpr e
      unfold lastV
      simp [line_reach,dom_position,protectedAt,e,g]
  have all (j : Fin (n+1)) :
      ((net w).reaches x (taxon j) ↔ (net u).reaches y (taxon j)) ∧
      ((net w).dominates x (taxon j) ↔ (net u).dominates y (taxon j)) := by
    unfold taxon
    split
    · exact last
    exact h.on_label _
  refine Prod.ext ?_ ?_
  · ext i
    rw [mem_cluster_iff,mem_cluster_iff]
    exact (all i).1
  · ext i
    rw [mem_strict_cluster_iff,mem_strict_cluster_iff]
    exact (all i).2

end Parallel

end Layers

end TripartitionFibresChallenge
