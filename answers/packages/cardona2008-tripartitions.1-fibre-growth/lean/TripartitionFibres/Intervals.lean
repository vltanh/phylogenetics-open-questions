module

public import TripartitionFibres.Layers
public import TripartitionFibres.Permanent

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TripartitionFibresChallenge

namespace Layers
open Network V
variable {n : ℕ} (w : Layout n) {i j : Fin n} {x y : V n}

def onLine (w : Layout n) : V n → Prop
  | .atP _ => True
  | .label _ => False
  | .gate i => w.pivot i

def protectedAt (w : Layout n) (x : V n) (t : ℕ) : Prop :=
  onLine w x ∧ stamp w x ≤ 2*t ∧
    ∀ j, w.pivot j → w.p j < t → stamp w x ≤ 2*w.s j ∨ 2*w.p j < stamp w x

theorem protect_prefix {s t : ℕ} (h : protectedAt w x t) (hs : s ≤ t)
    (hx : stamp w x ≤ 2*s) : protectedAt w x s :=
  ⟨h.1,hx,fun j hj hp => h.2.2 j hj (hp.trans_le hs)⟩

theorem exact_position (hx : onLine w x) {u : Fin (2*n+1)} (he : stamp w x = 2*u.val) :
    x = atP u := by
  cases x <;> simp [stamp,onLine,Fin.ext_iff] at * <;> omega

theorem exact_gate (hx : onLine w x) (he : stamp w x = 2*w.p i+1) : x = gate i := by
  cases x <;> simp [stamp,onLine] at *
  · omega
  · apply w.primary.injective
    omega

theorem protects_self (t : Fin (2*n+1)) : protectedAt w (atP t) t.val := by
  refine ⟨trivial,le_rfl,fun j _ hp => Or.inr ?_⟩
  change 2*w.p j < 2*t.val
  omega

theorem donor_protected (hx : x ≠ afterS w i) :
    protectedAt w x (w.s i+1) ↔ protectedAt w x (w.s i) := by
  constructor
  · intro h
    have hn : stamp w x ≠ 2*(w.s i+1) := fun he =>
      hx (exact_position w h.1 (u:=⟨w.s i+1,Nat.succ_lt_succ ((w.span i).trans (w.top i))⟩) he)
    have hl : stamp w x ≠ 2*w.s i+1 := by
      intro he
      have hh := h.1
      cases x <;> simp [stamp,onLine] at he hh
      · omega
      · rename_i j
        exact w.separate i j (by omega)
    exact protect_prefix w h (by omega) (by have := h.2.1;omega)
  · intro h
    refine ⟨h.1,by have := h.2.1;omega,fun j hj hp => h.2.2 _ hj ?_⟩
    have := w.separate i j
    omega

theorem primary_protected (hx : x ≠ afterP w i) :
    protectedAt w x (w.p i+1) ↔
      (w.pivot i ∧ x = gate i) ∨
      protectedAt w x (w.p i) ∧ (w.pivot i → protectedAt w x (w.s i)) := by
  constructor
  · intro h
    have hn : stamp w x ≠ 2*(w.p i+1) := fun he =>
      hx (exact_position w h.1 (u:=⟨w.p i+1,Nat.succ_lt_succ (w.top i)⟩) he)
    by_cases eq : stamp w x = 2*w.p i+1
    · have he := exact_gate w h.1 eq
      subst x
      exact Or.inl ⟨h.1,rfl⟩
    have hu : stamp w x ≤ 2*w.p i := by have := h.2.1;omega
    refine Or.inr ⟨protect_prefix w h (by omega) hu,fun hi =>
      protect_prefix w h (Nat.le_succ_of_le (w.span i).le) ?_⟩
    exact (h.2.2 _ hi (Nat.lt_succ_self _)).resolve_right hu.not_gt
  · rintro (⟨hp,rfl⟩|⟨h,hs⟩)
    · refine ⟨hp,?_,fun j _ hj => Or.inr ?_⟩ <;> simp [stamp] <;> omega
    · refine ⟨h.1,by have := h.2.1;omega,fun j hj h' => ?_⟩
      by_cases he : w.p j = w.p i
      · rw [w.primary.injective he] at hj ⊢
        exact Or.inl (hs hj).2.1
      exact h.2.2 _ hj (by omega)

theorem gate_rule (i : Fin n) (x : V n) :
    (net w).dominates x (gate i) ↔ x = gate i ∨
      (net w).dominates x (primary w i) ∧ (net w).dominates x (donor w i) := by
  constructor
  · intro hx
    by_cases e : x = gate i
    · exact Or.inl e
    exact Or.inr ⟨dominates_back hx ((net_arc _).mpr (Or.inr rfl)) e,
      dominates_back hx ((net_arc _).mpr (Or.inl rfl)) e⟩
  · rintro (rfl|⟨hp,hs⟩)
    · exact dominates_self _
    apply dominates_step (by simp [startV])
    intro u hu
    rcases (net_arc w).mp hu with h | h
    · exact h.symm ▸ hs
    exact h.symm ▸ hp

theorem one_rule (h : ∀ v, edge w v y ↔ v = x)
    (hn : y ≠ startV n) (u : V n) :
    (net w).dominates u y ↔ u = y ∨ (net w).dominates u x := by
  constructor
  · intro d
    by_cases he : u = y
    · exact Or.inl he
    exact Or.inr (dominates_back d ((net_arc w).mpr ((h _).mpr rfl)) he)
  · rintro (rfl|hh)
    · exact dominates_self _
    exact dominates_step hn (fun v hv => ((h _).mp ((net_arc w).mp hv)).symm ▸ hh)

theorem dom_position (x : V n) (t : Fin (2*n+1)) :
    (net w).dominates x (atP t) ↔ protectedAt w x t.val := by
  induction t using WellFounded.induction (measure (fun t : Fin (2*n+1) => t.val)).wf with
  | h t ih =>
    by_cases hx : x = atP t
    · subst x;exact iff_of_true (dominates_self _) (protects_self w t)
    by_cases he : t.val = 0
    · have ht : atP t = (net w).root := congrArg atP (Fin.ext he)
      have hn : ¬ (net w).dominates x (atP t) := by
        rw [ht]
        exact fun hd => hx ((Network.root_dominator hd).trans ht.symm)
      refine iff_of_false hn (fun hp => hx (exact_position w hp.1 ?_))
      have := hp.2.1
      omega
    have ht : atP t ≠ startV n := fun eq => he (congrArg Fin.val (V.atP.inj eq))
    rcases w.total (t.val-1) (by omega) with ⟨i,hi⟩|⟨i,hi⟩
    · have eq : t.val = w.s i+1 := by omega
      have e : atP t = afterS w i := congrArg atP (Fin.ext eq)
      have h₁ : (net w).dominates x (donor w i) ↔ protectedAt w x (w.s i) :=
        ih ⟨w.s i,Nat.lt_succ_of_lt ((w.span i).trans (w.top i))⟩
          (show w.s i < t.val by omega)
      rw [one_rule w (incS w eq) ht,or_iff_right hx,h₁,eq,donor_protected w (e ▸ hx)]
    · have eq : t.val = w.p i+1 := by omega
      have e : atP t = afterP w i := congrArg atP (Fin.ext eq)
      have h₁ : (net w).dominates x (donor w i) ↔ protectedAt w x (w.s i) :=
        ih ⟨w.s i,Nat.lt_succ_of_lt ((w.span i).trans (w.top i))⟩
          (show w.s i < t.val by have := w.span i;omega)
      have h₂ : (net w).dominates x (primary w i) ↔ protectedAt w x (w.p i) :=
        ih ⟨w.p i,Nat.lt_succ_of_lt (w.top i)⟩ (show w.p i < t.val by omega)
      rw [one_rule w (incP w eq) ht,or_iff_right hx,eq,primary_protected w (e ▸ hx)]
      by_cases hp : w.pivot i
      · simp [step,hp,gate_rule,h₁,h₂]
      simp [step,hp,h₂]

theorem dom_label (x : V n) (i : Fin n) :
    (net w).dominates x (label i) ↔
      x = label i ∨ (¬ w.pivot i ∧ x = gate i) ∨
        protectedAt w x (w.p i) ∧
          (¬ w.pivot i → ∀ j, w.pivot j → j < i → stamp w x ≤ 2*w.s j) := by
  have hl := one_rule w (x := tail w i) (y := label i) (fun _ => Iff.rfl) (by simp [startV]) x
  by_cases hp : w.pivot i
  · simpa [tail,hp,primary,dom_position] using hl
  obtain ⟨a,ha,hlt,hsa,hpa⟩ := w.hidden i hp
  rw [hl]
  simp only [tail,hp,ite_false,gate_rule,primary,donor,dom_position,not_false_eq_true,
    true_imp_iff,true_and]
  apply or_congr_right
  apply or_congr_right
  refine and_congr_right fun h => ⟨?_,?_⟩
  · intro hs j hj hj'
    have ha' : stamp w x ≤ 2*w.s a := (h.2.2 a ha (w.primary hlt)).resolve_right
      (by have := hs.2.1;omega)
    rcases lt_trichotomy j a with h₁|h₁|h₁
    · have := w.reverse _ _ hj ha h₁
      omega
    · rw [h₁];exact ha'
    · have := w.primary h₁
      exact (h.2.2 _ hj (w.primary hj')).resolve_right (by omega)
  · intro hs
    exact protect_prefix w h (w.span i).le (by have := hs a ha hlt;omega)

end Layers

end TripartitionFibresChallenge
