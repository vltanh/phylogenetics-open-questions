module
public import WernQuartets.Ports
import Mathlib.Tactic
@[expose] public noncomputable section
namespace WernQuartets
open Finset Filter
open scoped Classical

variable {n s : ℕ} {a b c d x : Fin n}

lemma apart_map {α β : Type} {a b c d : α} {f : α → β} (inj : Function.Injective f)
    (h : Apart a b c d) : Apart (f a) (f b) (f c) (f d) :=
  ⟨inj.ne h.1,inj.ne h.2.1,inj.ne h.2.2.1,inj.ne h.2.2.2.1,
    inj.ne h.2.2.2.2.1,inj.ne h.2.2.2.2.2⟩

lemma apart_pull {α β : Type} {a b c d : α} (f : α → β)
    (h : Apart (f a) (f b) (f c) (f d)) : Apart a b c d :=
  ⟨mt (congrArg f) h.1,mt (congrArg f) h.2.1,mt (congrArg f) h.2.2.1,
    mt (congrArg f) h.2.2.2.1,mt (congrArg f) h.2.2.2.2.1,mt (congrArg f) h.2.2.2.2.2⟩

abbrev Family (S : Scaffold n s) := (i : Fin S.count) → Profile (S.size i)

def fill (S : Scaffold n s) (F : Family S) : Rule (Fin n) :=
  fun a b c d => disjointPaths S.tree a b c d ∨
    ∃ i, resolve (F i) (via S i a) (via S i b) (via S i c) (via S i d)

lemma resolve_apart {Q : Profile n} (p : resolve Q a b c d) : Apart a b c d := by
  obtain ⟨q,_,rfl,rfl,rfl,rfl⟩ := p
  exact apart_quartet _

variable (S : Scaffold n s) (F : Family S)

lemma spliced_eq : spliced S F = asProfile (fill S F) := by
  ext q
  change displays _ q ∨ (∃ i p, lifts S i p q ∧ p ∈ F i) ↔
    fill S F (q 0) (q 1) (q 2) (q 3)
  refine or_congr Iff.rfl ?_
  constructor
  · rintro ⟨i,p,h,e⟩
    have r (k) := ((via_iff _ _ _ _).mp (h k)).symm
    exact ⟨i,p,e,r 0,r 1,r 2,r 3⟩
  · rintro ⟨i,p,e,h0,h1,h2,h3⟩
    refine ⟨i,p,?_,e⟩
    intro k
    apply (via_iff _ _ _ _).mpr
    fin_cases k
    · exact h0.symm
    · exact h1.symm
    · exact h2.symm
    · exact h3.symm

lemma read_splice (ap : Apart a b c d) :
    resolve (spliced S F) a b c d ↔ fill S F a b c d := by
  rw [spliced_eq,resolve_profile _ ap]

variable (i : Fin S.count)

lemma center_star :
    starAt S.tree (S.center i) a b c d ↔ Apart (via S i a) (via S i b) (via S i c) (via S i d) := by
  simp only [starAt,via_between,Apart]

lemma star_center {v} (ap : Apart a b c d) (h : starAt S.tree v a b c d) :
    ∃ j, S.center j = v := by
  by_contra e
  have exactDeg := S.other_degree v (h.internal ap) e
  have lo := h.degree_bound ap
  omega

lemma read_center (ap : Apart (via S i a) (via S i b) (via S i c) (via S i d)) :
    fill S F a b c d ↔ resolve (F i) (via S i a) (via S i b) (via S i c) (via S i d) := by
  refine ⟨?_,fun p => .inr ⟨i,p⟩⟩
  have st := (center_star S i).mpr ap
  rintro (e|⟨j,p⟩)
  · exact (e _ ⟨st.1,st.2.2.2.2.2⟩).elim
  have t := (center_star S j).mpr (resolve_apart p)
  have eq := S.center.injective (junction_unique st.1 st.2.1 st.2.2.2.1 t.1 t.2.1 t.2.2.2.1)
  subst j
  exact p

lemma read_sample {u v w z : Fin (S.size i)} (ap : Apart u v w z) :
    resolve (spliced S F) (sample S i u) (sample S i v) (sample S i w) (sample S i z) ↔
    resolve (F i) u v w z := by
  rw [read_splice S F (apart_map (sample_inj S i) ap),read_center S F i (by
    simpa only [via_sample] using ap : Apart (via S i (sample S i u)) (via S i (sample S i v))
      (via S i (sample S i w)) (via S i (sample S i z)))]
  simp only [via_sample]

lemma spliced_inj : Function.Injective (spliced S) := by
  intro A B eq
  funext k
  ext q
  rw [← resolve_mem,← resolve_mem (B k),← read_sample S A k (apart_quartet q),
    ← read_sample S B k (apart_quartet q),eq]

end WernQuartets
