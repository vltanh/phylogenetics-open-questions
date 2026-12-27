module
public import CrossingDeletion.Pieces
@[expose] public noncomputable section
namespace CrossingDeletion
open scoped Classical
open Finset
variable {s t : Word} {ka kb K i j u v : ℕ} {ps : List Pair} {p q : Pair}

variable {E : Finset Pair} {a b : List ℕ} {D U : Finset ℕ}

variable {f g : ℕ → Option ℕ} {X Y : Finset ℕ}

def network (s t : Word) (K : ℕ) (hs : Valid s) (ht : Valid t) : Net Point Label where
  dom := Sum.elim (palette s t K) (palette t s K)
  adj := joined s t K
  sym := by
    have aux {x : Word} {i j} (h : linked x K i j) : linked x K j i := by
      rcases h with h|h|h
      · exact .inl h.symm
      · exact .inr (.inr h)
      exact .inr (.inl h)
    intro x y h
    cases x <;> cases y
    · exact aux h
    · exact h
    · exact h
    exact aux h
  rule := relation s t K
  cost := expense
  reg := fun _ a => a.2 = false
  force := by
    intro x y a b c e ha hb hc ra rb rc h h'
    have unpaid {s t : Word} {a : Label} {i} (p : a ∈ palette s t K i) (r : a.2 = false) :
        ∃ u, a = (some u,false) ∧ candidate s t K i u := by
      rcases mem_insert.mp p with z|z
      · subst a; contradiction
      rcases mem_union.mp z with z|z
      · obtain ⟨_,_,rfl⟩ := mem_image.mp z; contradiction
      obtain ⟨u,hu,rfl⟩ := mem_image.mp z
      exact ⟨_,rfl,(mem_filter.mp hu).2⟩
    cases x <;> cases y <;> simp only [Sum.elim_inl,Sum.elim_inr,relation,joined] at * <;>
      obtain ⟨u,rfl,hu⟩ := unpaid ha ra <;> obtain ⟨v,rfl,hv⟩ := unpaid hb rb <;>
      obtain ⟨w,rfl,hw⟩ := unpaid hc rc
    · have r := h u v rfl rfl
      have r' := h' u w rfl rfl
      simp only [and_self] at r r'
      rw [(word_unique _ _ _ _ _ ht e u v u w hu hv hu hw r r').mp rfl]
    · unfold between at h h'
      simp only [and_self] at h h'
      rw [(across_unique _ _ _ _ _ _ _ _ hu.1 hv.1 h h').mp rfl]
    · unfold between at h h'
      simp only [and_self] at h h'
      rw [(across_unique _ _ _ _ _ _ _ _ hv.1 hu.1 h h').mpr rfl]
    have r := h u v rfl rfl
    have r' := h' u w rfl rfl
    simp only [and_self] at r r'
    rw [(word_unique _ _ _ _ _ hs e u v u w hu hv hu hw r r').mp rfl]

def paid (s : Word) (a : ℕ → Label) :=
  s.pos.toFinset.filter fun i => (a i).2 = true

def choiceAt (a : ℕ → Label) := fun i => (a i).1

def decorated (s : Word) (f : ℕ → Option ℕ) (X : Finset ℕ) :=
  fun i => (f i,decide (i ∈ s.pos ∧ i ∈ X))

end CrossingDeletion
