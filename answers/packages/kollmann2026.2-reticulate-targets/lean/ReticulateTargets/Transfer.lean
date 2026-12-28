module

public import ReticulateTargets.Factor

set_option autoImplicit false

@[expose] public section

namespace ReticulateTargets
open Finset Relation

noncomputable section

open scoped Classical

open Network

variable {B H T U : Network} {x y z : ℕ} {p : Pair} {e : Arc} {S I O : List Pair}

def Cross (A : Finset ℕ) (y : ℕ) (p : Pair) : Prop :=
  p.1 ≠ p.2 ∧ (p.1 = y ∨ p.1 ∈ A) ∧ (p.2 = y ∨ p.2 ∈ A)

lemma Cross.outer {A : Finset ℕ} (h : Cross A y p) : p.1 ∈ A ∨ p.2 ∈ A := by
  rcases h with ⟨ne,a|h₁,b|h₂⟩
  · exact (ne (a.trans b.symm)).elim
  · exact Or.inr h₂
  · exact Or.inl h₁
  · exact Or.inl h₁

lemma Network.Link.cross (h : B.Link x (tip y)) (ho : MinimalReduction B O) :
    ∀ p ∈ O.map (act (Equiv.swap x y)), Cross (B.leaves.erase x) y p := by
  have hv (a : ℕ) (ha : a ∈ B.leaves) :
      Equiv.swap x y a = y ∨ Equiv.swap x y a ∈ B.leaves.erase x := by
    by_cases e : a = x
    · simp [e]
    have he := mem_erase.mpr ⟨e,ha⟩
    have hn := disjoint_left.mp h.sep he
    simp only [tip_leaves,mem_singleton] at hn
    rw [Equiv.swap_apply_of_ne_of_ne e hn]
    exact Or.inr he
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  obtain ⟨ne,hf,hg⟩ := ho.label hq
  exact ⟨(Equiv.swap x y).injective.ne ne,hv _ hf,hv _ hg⟩

lemma Factor.only (k : Factor B x H S I O) (h : B.Link x H)
    (hb : B.Binary) (hh : H.Binary) (hu : U.Binary)
    (d : Disjoint (B.leaves.erase x) U.leaves) : U.reduce S = U.reduce I := by
  induction k generalizing U with
  | @done B O x y ho =>
    suffices ∀ L : List Pair, (∀ p ∈ L, Cross (B.leaves.erase x) y p) → U.reduce L = U from
      this _ (h.cross ho)
    intro L c
    induction L with
    | nil => rfl
    | cons p L ih =>
      have hp := (c _ List.mem_cons_self).outer
      have ne : U.pick p = U := pick_noop (hp.imp (fun t => disjoint_left.mp d t)
        (fun t => Or.inl (disjoint_left.mp d t)))
      rw [reduce_cons,ne]
      exact ih (fun a ha => c a (List.mem_cons_of_mem _ ha))
  | inside hp _ ih =>
    exact ih (h.picked_bottom hh _) hb (hh.pick _) (hu.pick _)
      (d.mono_right (hu.pick_subset _))
  | @outside B x H p _ _ _ _ hp ne _ _ ih =>
    rw [reduce_cons,pick_noop (Or.inl (disjoint_left.mp d (mem_erase.mpr ⟨ne,hp.first⟩)))]
    exact ih (h.picked_top hb ne) (hb.pick _) hh hu
      (d.mono_left (erase_subset_erase _ (hb.pick_subset p)))

lemma Factor.skip (k : Factor B x H S I O) (h : B.Link x H)
    (hb : B.Binary) (hh : H.Binary) (ht : T.Binary) (nx : x ∉ T.leaves)
    (d : Disjoint T.leaves H.leaves) : T.reduce S = T.reduce O := by
  induction k generalizing T with
  | @done B O x y ho =>
    have fixed (a : ℕ) (ha : a ∈ T.leaves) : Equiv.swap x y a = a := by
      have hn := disjoint_left.mp d ha
      simp only [tip_leaves,mem_singleton] at hn
      exact Equiv.swap_apply_of_ne_of_ne (fun e => nx (e ▸ ha)) hn
    have eq := ren_reduce_fixed ht fixed (O.map (act (Equiv.swap x y)))
    rw [ht.ren_reduce] at eq
    simpa only [ren_symm] using congrArg (ren · (Equiv.swap x y).symm) eq
  | @inside B x H p _ _ _ _ hp _ ih =>
    rw [reduce_cons,pick_noop (Or.inl (disjoint_right.mp d hp.first))]
    exact ih (h.picked_bottom hh p) hb (hh.pick p) ht nx
      (d.mono_right (hh.pick_subset p))
  | @outside B x H p _ _ _ _ hp ne _ _ ih =>
    exact ih (h.picked_top hb ne) (hb.pick _) hh (ht.pick _)
      (fun he => nx (ht.pick_subset p he)) (d.mono_left (ht.pick_subset p))

lemma outside_nonempty (ht : T.Binary) (he : T.arcs ≠ ∅) (hx : x ∈ T.leaves)
    (ne : p.1 ≠ x) (nf : p.2 ≠ x) : (T.pick p).arcs ≠ ∅ := by
  rcases T.pick_cases p with e|⟨_,hp⟩
  · rwa [e]
  intro hf
  exact nf ((empty_root hf (hp.keep ht hp.second hp.ne.symm)).symm.trans
    (empty_root hf (hp.keep ht hx ne.symm)))

lemma outer_empty (he : (T.fill x U).arcs = ∅) : T.arcs = ∅ := by
  simp [fill] at he
  exact he.1

lemma stuck {A : Finset ℕ} (ht : T.Binary) (hu : U.Binary)
    (l : T.Link x U) (n : T.arcs ≠ ∅) (bad : U ≠ tip y)
    (d : Disjoint A U.leaves) (nx : x ∉ A) (ny : y ∉ T.leaves.erase x)
    (c : ∀ p ∈ S, Cross A y p) : ((T.fill x U).reduce S).arcs ≠ ∅ := by
  induction S generalizing T with
  | nil => exact fun e => n (outer_empty e)
  | cons p S ih =>
    have cp := c _ List.mem_cons_self
    have rest := fun a ha => c a (List.mem_cons_of_mem p ha)
    rw [reduce_cons]
    rcases (T.fill x U).pick_cases p with eq|⟨e,hp⟩
    · rw [eq];exact ih ht l n ny rest
    have hn : p.1 ≠ y ∧ p.2 ≠ y := by
      by_cases he : U.arcs = ∅
      · have hy : y ∉ (T.fill x U).leaves := by
          rw [l.leaves,empty_leaves he,mem_union,mem_singleton]
          exact fun hg => hg.elim ny (fun f => bad ((tip_of_empty he).trans (congrArg tip f.symm)))
        exact ⟨fun f => hy (f ▸ hp.first),fun f => hy (f ▸ hp.second)⟩
      rcases l.action ht hu he hp with ⟨a,b⟩|⟨a,b⟩
      · exact ⟨fun f => ny (f ▸ a),fun f => ny (f ▸ b)⟩
      exact (cp.outer.elim (fun w => disjoint_left.mp d w a)
        (fun w => disjoint_left.mp d w b)).elim
    have a := cp.2.1.resolve_left hn.1
    have b := cp.2.2.resolve_left hn.2
    have ne : p.1 ≠ x := fun f => nx (f ▸ a)
    have nf : p.2 ≠ x := fun f => nx (f ▸ b)
    rw [l.upper_pick ht hu (disjoint_left.mp d a) (disjoint_left.mp d b) ne nf]
    exact ih (ht.pick p) (l.picked_top ht ne) (outside_nonempty ht n l.hole ne nf)
      (fun h => ny (erase_subset_erase _ (ht.pick_subset _) h)) rest

lemma ren_tip_iff (σ : Perm) : T.ren σ = tip z ↔ ∃ t, T = tip t ∧ σ t = z := by
  constructor
  · intro h
    exact ⟨_,tip_of_empty ((ren_arcs_empty (σ := σ)).mp (congrArg arcs h)),congrArg root h⟩
  rintro ⟨t,rfl,rfl⟩
  simp [ren,tip]

lemma Factor.both (k : Factor B x H S I O) (h : B.Link x H)
    (hb : B.Binary) (hh : H.Binary) (ht : T.Binary) (hu : U.Binary) (l : T.Link x U)
    (d₁ : Disjoint (B.leaves.erase x) U.leaves) (d₂ : Disjoint (T.leaves.erase x) H.leaves)
    (n : T.arcs ≠ ∅) (z : ℕ) :
    Ends (T.fill x U) S z ↔ Ends U I (wins H I) ∧
      ∃ t, Ends T O t ∧ Equiv.swap x (wins H I) t = z := by
  induction k generalizing T U with
  | @done B O x y ho =>
    change _ ↔ U = tip y ∧ ∃ t, Ends T O t ∧ Equiv.swap x y t = z
    by_cases eq : U = tip y
    · subst U
      rw [Ends,l.end_fill,ht.ren_reduce,ren_tip_iff,and_iff_right rfl]
      rfl
    have ny : y ∉ T.leaves.erase x :=
      disjoint_right.mp d₂ (by simp)
    have hn := stuck ht hu l n eq d₁ (notMem_erase _ _) ny (h.cross ho)
    exact iff_of_false (fun e => hn (ends_iff.mp e).1) (fun e => eq e.1)
  | @inside B x H p _ _ _ _ hp _ ih =>
    rw [Ends,reduce_cons,l.lower_pick ht hu (disjoint_right.mp d₂ hp.first)
      (disjoint_right.mp d₂ hp.second)]
    exact ih (h.picked_bottom hh p) hb (hh.pick p) ht (hu.pick p) (l.picked_bottom hu p)
      (d₁.mono_right (hu.pick_subset p)) (d₂.mono_right (hh.pick_subset p)) n
  | @outside B x H p _ _ _ _ hp ne nf _ ih =>
    have a := mem_erase.mpr ⟨ne,hp.first⟩
    have b := mem_erase.mpr ⟨nf,hp.second⟩
    rw [Ends,reduce_cons,l.upper_pick ht hu (disjoint_left.mp d₁ a)
      (disjoint_left.mp d₁ b) ne nf]
    exact ih (h.picked_top hb ne) (hb.pick p) hh (ht.pick p) hu (l.picked_top ht ne)
      (d₁.mono_left (erase_subset_erase _ (hb.pick_subset p)))
      (d₂.mono_left (erase_subset_erase _ (ht.pick_subset p)))
      (outside_nonempty ht n l.hole ne nf)

end
end ReticulateTargets
