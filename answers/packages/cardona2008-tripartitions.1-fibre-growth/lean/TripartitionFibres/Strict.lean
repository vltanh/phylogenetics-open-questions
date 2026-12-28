module

public import TripartitionFibres.Anatomy

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TripartitionFibresChallenge

open Network Spot
namespace Spine
variable {d k : ℕ} (f : Assignment d k)
variable {x : Spot d k} {i j : Index d k}

theorem b_forces (le : i.val ≤ j.val) (h : j.val ≤ d+1 ∨ d+2 ≤ i.val) :
    (full f).dominates (b i) (b j) := by
  induction j using WellFounded.induction (measure (fun x : Index d k => x.val)).wf with
  | h j ih =>
    by_cases e : i = j
    · rw [e]
      exact dominates_self _
    have lt : i.val < j.val := lt_of_le_of_ne le (fun he => e (Fin.ext he))
    let t : Index d k := ⟨j.val-1,by omega⟩
    have hj : b j ≠ (full f).root := by
      change b j ≠ start d k
      intro he
      have h₁ : j.val = 0 := congrArg Fin.val (Spot.b.inj he)
      omega
    have ho : ordinary (b j) := (ordinary_b j).mpr (by omega)
    have hv : (full f).arc (b t) (b j) = true :=
      edge.mpr (Or.inl (by simp [base,t];omega))
    have hd := dom_child (in_root f) (in_one f hj ho) hv
    have ht : t.val = j.val-1 := rfl
    have hc : t.val < j.val := by omega
    exact dominates_trans (ih t hc (by omega) (by omega)) hd

theorem dom_iff {u v : Spot d k} (hv : (full f).arc u v = true)
    (hd : (full f).inDegree v = 1) :
    (full f).dominates x v ↔ x = v ∨ (full f).dominates x u := by
  constructor
  · intro h
    by_cases e : x = v
    · exact Or.inl e
    exact Or.inr (dominates_back h hv e)
  · rintro (rfl | h)
    · exact dominates_self _
    exact dominates_trans h (dom_child (in_root f) hd hv)

theorem dom_a : (full f).dominates x a ↔ sees x a := by
  constructor
  · exact fun h => (reach (form f) _ _).mp (dominates_reaches (valid (form f)) h)
  intro h
  have ha : (full f).inDegree a = 1 := (tip_degrees f ⟨0,by omega⟩).1
  rw [dom_iff f (u := p d k) (v := Spot.a) (edge.mpr (Or.inl rfl)) ha]
  cases x <;> simp [sees] at h ⊢
  exact b_forces f h (Or.inl le_rfl)

theorem only_root (h₀ : f 0 = none) (hx : i.val ≤ d+1)
    (hh : d+2 ≤ j.val) (hd : (full f).dominates (b i) (b j)) : i.val = 0 := by
  have hp : (full f).dominates (b i) (g d k) :=
    dominates_of_reaches_common_descendant (valid (form f))
      ((reach (form f) _ _).mpr (by simp [g,sees];omega))
      ((reach (form f) _ _).mpr (by simp [g,sees,hh])) hd
  have he : (full f).arc (start d k) (g d k) = true :=
    edge.mpr (Or.inr ⟨0,rfl,by rw [h₀];rfl⟩)
  have hr := dominates_back hp he (by simp [g,Fin.ext_iff];omega)
  have hs := (reach (form f) _ _).mp (dominates_reaches (valid (form f)) hr)
  simpa [start,sees] using hs

theorem dom_c (h₀ : f 0 = none) :
    (full f).dominates x (c d k) ↔
      x = start d k ∨ ∃ t : Index d k, x = b t ∧ d+2 ≤ t.val := by
  constructor
  · intro h
    have hs := (reach (form f) _ _).mp (dominates_reaches (valid (form f)) h)
    cases x <;> simp [c,sees] at hs
    rename_i l
    by_cases he : d+2 ≤ l.val
    · exact Or.inr ⟨l,rfl,he⟩
    exact Or.inl (congrArg b (Fin.ext (only_root f h₀ (by omega)
      (j := ⟨d+k+3,by omega⟩) (by dsimp;omega) h)))
  · rintro (rfl|⟨t,rfl,ht⟩)
    · exact dominates_root _
    exact b_forces f (by change t.val ≤ d+k+3;omega) (Or.inr ht)

theorem dom_z (hs : Function.Surjective f) (h₀ : f 0 = none) (l : Fin k) :
    (full f).dominates x (z l) ↔ x = start d k ∨ x = h l ∨ x = z l := by
  have hz : (full f).arc (h l) (z l) = true := edge.mpr (Or.inl rfl)
  have hi : (full f).inDegree (z l) = 1 := by
    obtain ⟨m,hm⟩ := (tip_eq (z (d:=d) l)).mpr (.inr (.inr ⟨l,rfl⟩))
    exact hm ▸ (tip_degrees f m).1
  rw [dom_iff f hz hi]
  constructor
  · rintro (rfl|ha)
    · exact Or.inr (Or.inr rfl)
    by_cases he : x = h l
    · exact Or.inr (Or.inl he)
    obtain ⟨i,hfi⟩ := hs (some l)
    have h₁ := dominates_back ha (show (full f).arc (send k i) (h l) = true from
      edge.mpr (Or.inr ⟨i,rfl,by rw [hfi];rfl⟩)) he
    have h₂ := dominates_back ha (show (full f).arc (fork d l) (h l) = true from
      edge.mpr (Or.inl rfl)) he
    have hc := (reach (form f) _ _).mp (dominates_reaches (valid (form f)) h₁)
    cases x <;> simp [send,sees] at hc
    rename_i r
    exact Or.inl (congrArg b (Fin.ext (only_root f h₀ (by omega)
      (j := ⟨d+3+l.val,by omega⟩) (by dsimp;omega) h₂)))
  · rintro (rfl|rfl|rfl)
    · exact Or.inr (dominates_root _)
    · exact Or.inr (dominates_self _)
    · exact Or.inl rfl

theorem donor_forces_c (hf : Function.Injective f) (t : Fin (d+1)) (ht : f t = none) :
    (full f).dominates (send k t) (c d k) := by
  have hp : (full f).dominates (send k t) (p d k) :=
    b_forces f (by change t.val ≤ d+1;omega) (Or.inl le_rfl)
  have hg : (full f).dominates (send k t) (g d k) := by
    apply dominates_step (get_ne_start (d := d) (k := k) none)
    intro y hh
    rcases (links_edge f).mp hh with ha | ⟨i,rfl,e⟩
    · have eq : y = p d k := by
        cases y <;> simp [g,p,base,Fin.ext_iff] at ha ⊢
        omega
      rw [eq]
      exact hp
    · have ei := hf ((get_inj (d := d) (i := (none : Option (Fin k))) (j := f i) |>.mp e).symm.trans ht.symm)
      rw [ei]
      exact dominates_self _
  exact dominates_trans hg (b_forces f (by change d+2 ≤ d+k+3;omega) (Or.inr le_rfl))

end Spine

end TripartitionFibresChallenge
