module

public import TripartitionFibres.Names

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TripartitionFibresChallenge

open Spine
variable {k : ℕ}

theorem fixed_order (hk : 0 < k) (G : Network (k+2))
    (hG : G.treeChildBinary) (e : ReachIso G (reduction k)) :
    ∃ π, ArcIso G (completion π) := by
  obtain ⟨f,hr,hl,ha⟩ := ((red_iso hk).reach.symm.trans e.symm)
  let Q : Relation k k := fun x y => G.arc (f x) (f y) = true
  have ho : Relabel (graph Q) G f := by
    refine ⟨hr,hl,fun u v => Bool.eq_iff_iff.mpr ?_⟩
    exact edge
  have hb := ho.iso.symm.binary hG
  have hc : ∀ x y : Spot k k, (graph Q).reaches x y ↔ sees x y := by
    intro x y
    exact (ho.reach x y).trans ((ha _ _).symm.trans (reach form_base _ _))
  obtain ⟨u,hu,he⟩ := complete (pull_form hb hc) hb
  obtain ⟨π,rfl⟩ := route_surj u hu
  have ht := ho.iso.symm
  rw [he] at ht
  exact ⟨π,ht.trans (complete_iso hk π).symm⟩

theorem completions_distinct {k : ℕ} (hk : 0 < k) :
    (∀ p : Equiv.Perm (Option (Fin k)),
      (completion p).treeChildBinary ∧ ReachIso (completion p) (reduction k)) ∧
    (∀ p q : Equiv.Perm (Option (Fin k)), ArcIso (completion p) (completion q) ↔ p = q) := by
  constructor
  · intro π
    have hr : ReachIso (full (route π)) (graph (base : Relation k k)) := by
      refine ⟨Equiv.refl _,rfl,fun _ => rfl,fun x y => ?_⟩
      exact (reach (form (route π)) x y).trans (reach form_base x y).symm
    exact ⟨(complete_iso hk π).symm.binary (binary _ (route_bij π)),
      (complete_iso hk π).reach.trans (hr.trans (red_iso hk).reach.symm)⟩
  · intro π σ
    constructor
    · intro h
      exact route_inj (assignments_equal _ _
        ((complete_iso hk π).symm.trans (h.trans (complete_iso hk σ))))
    · rintro rfl
      exact ⟨Equiv.refl _,rfl,fun _ => rfl,fun _ _ => rfl⟩

theorem all_completions {k : ℕ} (hk : 0 < k) (G : Network (k + 2))
    (hG : G.treeChildBinary) :
    ReachIso G (reduction k) ↔
      ∃! p : Equiv.Perm (Option (Fin k)), ArcIso G (completion p) := by
  obtain ⟨hv,hi⟩ := completions_distinct hk
  constructor
  · intro hr
    obtain ⟨π,hπ⟩ := fixed_order hk G hG hr
    exact ⟨π,hπ,fun σ hσ => (hi _ _).mp (hσ.symm.trans hπ)⟩
  · rintro ⟨π,hπ,_⟩
    exact hπ.reach.trans (hv π).2

end TripartitionFibresChallenge
