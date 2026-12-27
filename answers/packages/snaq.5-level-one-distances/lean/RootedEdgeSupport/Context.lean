module

public import RootedEdgeSupport.Relabel

@[expose] public section

noncomputable section

namespace RootedEdgeSupport

universe u v w


namespace Net

open Finset

variable {A : Type u}


lemma send {V W : Type*} {a : V → V → Prop} {b : W → W → Prop}
    (f : V → W) (preserve : ∀ u v, a u v → b (f u) (f v)) {x y : V} {n : ℕ}
    (h : MovePath a x y n) : MovePath b (f x) (f y) n := by
  induction h with
  | nil => exact .nil _
  | cons e _ ih => exact .cons (preserve _ _ e) ih

lemma mapped {V W : Type*} {a : V → V → Prop} {b : W → W → Prop}
    (f : V ≃ W) (same : ∀ u v, b (f u) (f v) ↔ a u v) (x y : V) (n : ℕ) :
    MovePath b (f x) (f y) n ↔ MovePath a x y n := by
  constructor
  · intro h
    have rev (u v : W) : b u v → a (f.symm u) (f.symm v) := by
      rw [← same,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
      exact id
    simpa using send f.symm rev h
  · exact send f (fun u v => (same u v).mpr)

variable [DecidableEq A]

lemma under_names (G : Graph A) (p : Renaming) (x y : Node A) :
    under (names p G) (vertex p x) (vertex p y) ↔ under G x y := by
  constructor
  · rintro ⟨t,ht,h⟩
    obtain ⟨e,he,rfl⟩ := mem_image.mp ht
    exact ⟨e,he,Sym2.map.injective (vertex p).injective ((ends p e.1).symm.trans h)⟩
  · rintro ⟨e,he,h⟩
    exact ⟨_,(mem_names p).mpr he,(ends p e.1).trans (congrArg (Sym2.map (vertex p)) h)⟩

lemma cut_names (G : Graph A) (e : Link A) (p : Renaming) (x y : Node A) :
    afterCut (names p G) (rename p e) (vertex p x) (vertex p y) ↔ afterCut G e x y := by
  constructor
  · rintro ⟨t,ht,d,h⟩
    obtain ⟨f,hf,rfl⟩ := mem_image.mp ht
    exact ⟨f,hf,fun eq => d (congrArg (rename p) eq),
      Sym2.map.injective (vertex p).injective ((ends p f.1).symm.trans h)⟩
  · rintro ⟨f,hf,d,h⟩
    exact ⟨_,(mem_names p).mpr hf,fun eq => d (rename_inj p eq),
      (ends p f.1).trans (congrArg (Sym2.map (vertex p)) h)⟩

lemma sides_names (G : Graph A) (e : Link A) (p : Renaming) :
    sides (names p G) (rename p e) = sides G e := by
  have moved (x : Node A) :
      {a : A | ∃ n, MovePath (afterCut (names p G) (rename p e)) (vertex p x) (.inl a) n} =
        {a : A | ∃ n, MovePath (afterCut G e) x (.inl a) n} := by
    ext a
    exact exists_congr (fun n => mapped (vertex p) (cut_names _ _ _) x (.inl a) n)
  ext t
  unfold sides
  rw [Set.mem_ofPred,Set.mem_ofPred,← (vertex p).exists_congr_right]
  simp only [mem_ends,moved]

lemma local_names (G : Graph A) (e : Link A) (p : Renaming) (r : ℕ) (x : Node A) :
    localNode (names p G) (rename p e) r (vertex p x) ↔ localNode G e r x := by
  unfold localNode
  rw [← (vertex p).exists_congr_right]
  simp only [mem_ends,mapped (vertex p) (under_names G p)]

lemma inside_names (G : Graph A) (e : Link A) (p : Renaming) (r : ℕ) (f : Link A) :
    inside (names p G) (rename p e) r (rename p f) ↔ inside G e r f := by
  unfold inside
  rw [← (vertex p).forall_congr_right]
  simp only [mem_ends,local_names]

lemma patch_names (G : Graph A) (e : Link A) (p : Renaming) (r : ℕ) (s : Bool) :
    patch (names p G) (rename p e) r s = names p (patch G e r s) := by
  classical
  unfold patch names
  rw [filter_image,image_image,image_image]
  change image (mask s ∘ token p)
    (filter (fun t => inside (names p G) (rename p e) r (rename p t.1)) G) = _
  rw [filter_congr (fun t _ => inside_names G e p r t.1)]
  rfl

lemma env_names (G : Graph A) (e : Link A) (p : Renaming) :
    environment (names p G) (rename p e) = environment G e := by
  ext m
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨p.trans q,by rw [names_trans,rename_trans]⟩
  · rintro ⟨q,rfl⟩
    exact ⟨p.symm.trans q,by rw [← names_trans,← rename_trans,names_trans p p.symm,
      rename_trans p p.symm,Equiv.self_trans_symm,names_refl,rename_refl]⟩

theorem context_invariance {A : Type u} [DecidableEq A] (G : Graph A) (t : Token A)
    (p : Renaming) (r : ℕ) (s : Bool) :
    context r s (names p G) (token p t) = context r s G t := by
  unfold context
  simp only [token,patch_names,sides_names,env_names]

lemma env_iff (G H : Graph A) (e f : Link A) :
    environment G e = environment H f ↔ ∃ p, names p G = H ∧ rename p e = f := by
  constructor
  · intro h
    have mem : (H,f) ∈ environment G e := by
      rw [h]
      exact ⟨Equiv.refl _,by rw [names_refl,rename_refl]⟩
    obtain ⟨p,eq⟩ := mem
    exact ⟨p,(congrArg Prod.fst eq).symm,(congrArg Prod.snd eq).symm⟩
  · rintro ⟨p,rfl,rfl⟩
    exact (env_names _ _ _).symm

end Net

end RootedEdgeSupport
