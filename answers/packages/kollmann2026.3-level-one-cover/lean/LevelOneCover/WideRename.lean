module

public import LevelOneCover.Obstructions

set_option autoImplicit false

@[expose] public section

namespace LevelOneCover
open Finset Relation

namespace Network

noncomputable section

open scoped Classical

variable {N M B H T U P Q : Network} {x y z u v w a r : ℕ}
variable {A : Finset Arc} {Y Z K : Finset ℕ} {p : Pair} {e : Arc} {S I O : List Pair}

variable {b : Bool}

lemma Phylo.ren (h : N.Phylo) (σ : Perm) : (N.ren σ).Phylo := by
  refine ⟨h.toRooted.ren σ,?_,?_⟩
  · intro x y c
    have d := c.ren σ.symm
    rw [ren_symm] at d
    exact h.normal _ _ d
  intro v m n
  obtain ⟨x,rfl⟩ := σ.surjective v
  rw [ren_out]
  rw [ren_in] at n
  exact h.hybrid x ((ren_node σ).mp m) n

lemma Slot.ren (h : Slot b N p e) (σ : Perm) : Slot b (N.ren σ) (act σ p) (act σ e) := by
  obtain ⟨hn,hx,hy,u,v,hu,hv,k⟩ := h
  refine ⟨σ.injective.ne hn,(ren_leaf σ).mpr hx,(ren_leaf σ).mpr hy,σ u,σ v,
    by simp [act,hu],by simp [act,hv],?_⟩
  rcases k with ⟨he,rfl⟩|⟨ne,hi,he,hr,rfl⟩
  · exact .inl ⟨congrArg σ he,rfl⟩
  exact .inr ⟨σ.injective.ne ne,by rwa [ren_in],(ren_edge σ).mpr he,by simpa,rfl⟩

lemma Phylo.ren_pick (h : N.Phylo) (σ : Perm) (p : Pair) :
    (advance b N p).ren σ = advance b (N.ren σ) (act σ p) := by
  by_cases e : advance b N p = N
  · rw [e]
    rcases advance_cases (b := b) (N.ren σ) (act σ p) with eq|⟨_,hp⟩
    · exact eq.symm
    have t := hp.ren σ.symm
    rw [ren_symm,act_symm] at t
    exact (t.changes h e).elim
  obtain ⟨a,ha⟩ := (advance_cases N p).resolve_left e
  have mv := (ha.moves h).1.ren σ
  rw [ren_trim] at mv
  exact mv.unique ((ha.ren σ).moves (h.ren σ)).1 ((h.play b p).ren σ).normal
    (((h.ren σ).play b _).normal)

lemma Phylo.walk_ren (h : N.Phylo) (σ : Perm) (S : List Pair) :
    advanceAll b (N.ren σ) (S.map (act σ)) = (advanceAll b N S).ren σ := by
  induction S generalizing N with
  | nil => rfl
  | cons p S ih =>
    rw [List.map_cons,advance_cons,advance_cons,← h.ren_pick σ]
    exact ih (h.play b p)

lemma Row.rename (h : Row b N S) (hb : N.Phylo) (σ : Perm) :
    Row b (N.ren σ) (S.map (act σ)) := by
  apply (hb.ren σ).row
  · have he := h.2.1
    clear h
    induction S generalizing N with
    | nil => simp [effective]
    | cons p S ih =>
      rw [effective] at he
      rw [List.map_cons,effective,← hb.ren_pick σ]
      exact ⟨fun e => he.1 (by simpa using congrArg (ren · σ.symm) e),ih (hb.play b p) he.2⟩
  rw [hb.walk_ren,ren_arcs_empty]
  exact h.2.2

lemma idle (z : p.1 ∉ N.leaves ∨ p.2 ∉ N.leaves ∨ p.1 = p.2) :
    advance b N p = N := by
  rcases advance_cases (b := b) N p with eq|⟨_,s⟩
  · exact eq
  exact (z.elim (fun n => n s.first) (fun q => q.elim (fun n => n s.second) s.ne)).elim

lemma Phylo.fixed (h : N.Phylo) (σ : Perm) (f : ∀ v ∈ N.leaves, σ v = v) (S : List Pair) :
    advanceAll b N (S.map (act σ)) = advanceAll b N S := by
  induction S generalizing N with
  | nil => rfl
  | cons p S ih =>
    have absent {x : ℕ} (a : x ∉ N.leaves) : σ x ∉ N.leaves :=
      fun l => a ((σ.injective (f _ l)) ▸ l)
    have eq : advance b N (act σ p) = advance b N p := by
      by_cases k : p.1 ∈ N.leaves ∧ p.2 ∈ N.leaves
      · rw [show act σ p = p from Prod.ext (f _ k.1) (f _ k.2)]
      rcases not_and_or.mp k with a|a
      · rw [idle (p := act σ p) (.inl (absent a)),idle (.inl a)]
      rw [idle (p := act σ p) (.inr (.inl (absent a))),idle (.inr (.inl a))]
    rw [List.map_cons,advance_cons,advance_cons,eq]
    exact ih (h.play b p) (fun _ m => f _ (h.sub b p m))

lemma Aligned.rename (a : Aligned b N T) (h : N.Phylo) (t : T.Phylo) (σ : Perm) :
    Aligned b (N.ren σ) (T.ren σ) := by
  obtain ⟨S,s,r,w⟩ := a
  refine ⟨_,s.rename h σ,?_,?_⟩
  · rw [t.walk_ren,ren_arcs_empty,r]
  rw [t.walk_ren,h.walk_ren,ren_root,ren_root,w]

lemma Aligned.replace (a : Aligned b N T) (h : N.Phylo) (t : T.Phylo) (σ : Perm)
    (f : ∀ v ∈ T.leaves, σ v = v) : Aligned b (N.ren σ) T := by
  obtain ⟨S,s,r,w⟩ := a
  have end_leaf (U : Network) (u : U.Phylo) (L : List Pair) (k : (advanceAll b U L).arcs = ∅) :
      (advanceAll b U L).root ∈ U.leaves := by
    induction L generalizing U with
    | nil =>
      rw [advance_nil] at k ⊢
      simp [empty_leaves k]
    | cons p L ih => exact u.sub b p (ih _ (u.play b p) k)
  refine ⟨_,s.rename h σ,?_,?_⟩
  · rw [t.fixed σ f,r]
  rw [t.fixed σ f,h.walk_ren,ren_root,w,f _ (end_leaf _ t _ r)]

end
end Network
end LevelOneCover
