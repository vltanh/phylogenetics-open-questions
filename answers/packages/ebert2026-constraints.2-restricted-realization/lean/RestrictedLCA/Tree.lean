module

public import RestrictedLCA.TreeDefs
public import RestrictedLCA.Basic

@[expose] public noncomputable section

open RestrictedLCA
open scoped Classical

namespace RestrictedLCAProof

variable {X : Type} {R : Rows X} {S T : Finset X}

lemma finest_eq (R : Rows X) (S : Finset X) (x y : X) :
    finest R S x = finest R S y ↔ ∀ part, Stable R S part → part x = part y := by
  constructor
  · intro h
    have hy : y ∈ finest R S y := fun _ _ => rfl
    exact (show y ∈ finest R S x from h.symm ▸ hy)
  · intro h
    ext z
    exact ⟨fun hz p hp => (h p hp).symm.trans (hz p hp),
      fun hz p hp => (h p hp).trans (hz p hp)⟩

theorem least_stable {X : Type} (R : Rows X) (S : Finset X) :
    Stable R S (finest R S) ∧
      ∀ part, Stable R S part → ∀ x ∈ S, block S (finest R S) x ⊆ block S part x := by
  constructor
  · intro p q k hr hs
    have h (f : X → Set X) (hf : Stable R S f) := hf p q k hr hs
    cases k <;> simp only [closedUnderRule, finest_eq] at h ⊢
    · exact ⟨fun f hf => (h f hf).1, fun he f hf => (h f hf).2 (he f hf)⟩
    · intro he
      have hc (f : X → Set X) (hf : Stable R S f) :=
        h f hf (he.imp (fun a => a f hf) (fun b => b f hf))
      exact ⟨fun f hf => (hc f hf).1, fun f hf => (hc f hf).2.1, fun f hf => (hc f hf).2.2⟩
    · exact fun he f hf => h f hf (he f hf)
    · exact h
  · intro part hf x _ y hy
    obtain ⟨hy,he⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨hy,(finest_eq _ _ x y).mp he part hf⟩

lemma here_mono {p q : X × X} (h : T ⊆ S) (ht : Here T p q) : Here S p q :=
  ⟨h ht.1,h ht.2.1,h ht.2.2.1,h ht.2.2.2⟩

lemma builds_restrict (h : Builds R false S) (ht : T ⊆ S) : Builds R false T := by
  induction h generalizing T with
  | tip h ok =>
    exact .tip ((Finset.card_le_card ht).trans h)
      (fun p q k hr hs => ok p q k hr (here_mono ht hs))
  | @fork S part _ ok _ _ ih =>
    by_cases hd : Divides T part
    · refine .fork part hd (fun p q k hr hs => ok p q k hr (here_mono ht hs))
        (by simp) (fun x hx => ih x (ht hx) ?_)
      exact Finset.filter_subset_filter _ ht
    rcases T.eq_empty_or_nonempty with h | ⟨x,hx⟩
    · subst T
      exact .tip (by simp) (fun _ _ _ _ h => (Finset.notMem_empty _ h.1).elim)
    exact ih x (ht hx) (fun y hy => Finset.mem_filter.mpr
      ⟨ht hy,Classical.byContradiction fun hn => hd ⟨x,hx,y,hy,hn⟩⟩)

lemma child_card (part : X → Set X) (hd : Divides S part) (x : X) :
    (block S part x).card < S.card := by
  apply Finset.card_lt_card
  refine ⟨Finset.filter_subset _ _, ?_⟩
  obtain ⟨a,ha,b,hb,hab⟩ := hd
  intro h
  exact hab ((Finset.mem_filter.mp (h ha)).2.symm.trans (Finset.mem_filter.mp (h hb)).2)

lemma greedy_builds (h : Builds R false S) : Builds R true S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    cases h with
    | tip h ok => exact .tip h ok
    | fork part hd ok _ child =>
      have stable : Stable R S part :=
        fun p q k hr hs => (root_rules_iff part p q k).mpr (ok p q k hr hs)
      obtain ⟨a,ha,b,hb,hne⟩ := hd
      have hf : Divides S (finest R S) :=
        ⟨a,ha,b,hb,fun h => hne ((finest_eq _ _ _ _).mp h part stable)⟩
      obtain ⟨hs,hle⟩ := least_stable R S
      refine .fork _ hf (fun p q k hr hh => (root_rules_iff _ _ _ _).mp (hs _ _ _ hr hh))
        (fun _ => rfl) ?_
      intro x hx
      exact ih _ ⟨Finset.filter_subset _ _,fun h => (child_card _ hf x).not_ge (Finset.card_le_card h)⟩
        (builds_restrict (child x hx) (hle part stable x hx))

theorem greedy_iff {X : Type} (R : Rows X) (S : Finset X) :
    Builds R true S ↔ Builds R false S := by
  refine ⟨fun h => ?_, greedy_builds⟩
  induction h with
  | tip h ok => exact .tip h ok
  | fork part hd ok _ _ ih => exact .fork part hd ok (by simp) ih

end RestrictedLCAProof
