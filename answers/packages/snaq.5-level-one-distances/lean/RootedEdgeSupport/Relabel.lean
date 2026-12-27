module

public import RootedEdgeSupport.GraphModel

@[expose] public section

noncomputable section

namespace RootedEdgeSupport

universe u v w


namespace Net

open Finset

variable {A : Type u}


lemma vertex_refl (x : Node A) : vertex (Equiv.refl ℕ) x = x := by cases x <;> rfl

lemma vertex_trans (p q : Renaming) (x : Node A) :
    vertex q (vertex p x) = vertex (p.trans q) x := by cases x <;> rfl

lemma rename_refl (l : Link A) : rename (Equiv.refl ℕ) l = l := by
  rcases l with z|⟨x,y⟩
  · induction z using Sym2.ind with
    | h x y => simp [rename,vertex_refl]
  · simp [rename,vertex_refl]

lemma rename_trans (p q : Renaming) (l : Link A) :
    rename q (rename p l) = rename (p.trans q) l := by
  rcases l with z|⟨x,y⟩
  · induction z using Sym2.ind with
    | h x y => simp [rename,vertex_trans]
  · simp [rename,vertex_trans]

lemma rename_inj (p : Renaming) : Function.Injective (rename p (A := A)) := by
  intro e f h
  have := congrArg (rename p.symm) h
  simpa only [rename_trans,Equiv.self_trans_symm,rename_refl] using this

lemma token_inj (p : Renaming) : Function.Injective (token p (A := A)) := by
  intro e f h
  have hs := congrArg Prod.snd h
  exact Prod.ext (rename_inj p (congrArg Prod.fst h)) hs

lemma ends (p : Renaming) (e : Link A) :
    endpoints (rename p e) = (endpoints e).map (vertex p) := by
  rcases e with h|⟨x,y⟩ <;> rfl

lemma mem_ends (p : Renaming) (e : Link A) (x : Node A) :
    vertex p x ∈ endpoints (rename p e) ↔ x ∈ endpoints e := by
  rw [ends,Sym2.mem_map]
  simp only [Equiv.apply_eq_iff_eq,exists_eq_right]

variable [DecidableEq A]

lemma names_refl (G : Graph A) : names (Equiv.refl ℕ) G = G := by
  have : token (Equiv.refl ℕ) (A := A) = id := by
    funext t
    simp [token,rename_refl]
  simp [names,this]

lemma names_trans (p q : Renaming) (G : Graph A) :
    names q (names p G) = names (p.trans q) G := by
  unfold names
  rw [image_image]
  apply image_congr
  intro t _
  simp only [Function.comp_apply,token,rename_trans]

lemma mem_names {G : Graph A} {t : Token A} (p : Renaming) :
    token p t ∈ names p G ↔ t ∈ G := by
  simp [names,(token_inj p).eq_iff]

lemma stable (G : Graph A) (p : Renaming) :
    topology (names p G) = topology G := by
  apply Subtype.ext
  ext M
  change (∃ q, names q (names p G) = M) ↔ ∃ q, names q G = M
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨_,(names_trans p q G).symm⟩
  · rintro ⟨q,rfl⟩
    exact ⟨p.symm.trans q, by rw [← names_trans,names_trans p p.symm,
      Equiv.self_trans_symm,names_refl]⟩

lemma self_mem (G : Graph A) : G ∈ (topology G).val := ⟨_,names_refl _⟩

theorem topology_criterion {A : Type u} [DecidableEq A] (G H : Graph A) :
    topology G = topology H ↔ ∃ p : Renaming, names p G = H := by
  constructor
  · intro h
    have e : H ∈ (topology G).val := by rw [h];exact self_mem _
    exact e
  · rintro ⟨p,rfl⟩
    exact (stable _ _).symm

lemma present (T : Topology A) : ∃ G, T = topology G := by
  obtain ⟨G,h⟩ := T.property
  exact ⟨G,Subtype.ext h.symm⟩

theorem preserve_slots {A : Type u} [DecidableEq A] (G : Graph A) (p : Renaming) :
    packed (names p G) ↔ packed G := by
  constructor
  · intro h e he i hi
    exact (mem_names p).mp (h _ ((mem_names p).mpr he) _ hi)
  · intro h t ht i hi
    obtain ⟨e,he,rfl⟩ := mem_image.mp ht
    exact (mem_names p).mpr (h _ he _ hi)

end Net

end RootedEdgeSupport
