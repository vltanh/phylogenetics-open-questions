module

public import BlockCover.Blocks

set_option autoImplicit false

@[expose] public section

namespace BlockCover
open Finset Relation

noncomputable section

open scoped Classical

open Network

variable {B H T U : Network} {x y z : ℕ} {p : Pair} {e : Arc} {S I O : List Pair}
variable {N M : Network} {σ : Perm}

lemma Network.OneParent.ren (o : N.OneParent) (σ : Perm) : (N.ren σ).OneParent := by
  intro a b c e f
  obtain ⟨x,rfl⟩ := σ.surjective a
  obtain ⟨y,rfl⟩ := σ.surjective b
  obtain ⟨z,rfl⟩ := σ.surjective c
  exact congrArg σ (o ((ren_edge σ).mp e) ((ren_edge σ).mp f))


lemma Network.TreeDisplay.binary (d : N.TreeDisplay M) (h : N.Binary) : M.Binary :=
  d.display.binary h

lemma Network.TreeDisplay.leaves (d : N.TreeDisplay M) : M.leaves ⊆ N.leaves :=
  d.display.leaves

lemma exists_display (h : N.Binary) : ∃ T, N.TreeDisplay T := by
  obtain ⟨T,d,_⟩ := h.any_display (Subset.refl _) h.clean.leaves
  exact ⟨T,d⟩

lemma Network.Part.rename (h : N.Part M) (σ : Perm) : (N.ren σ).Part (M.ren σ) := by
  refine ⟨⟨congrArg σ h.below.1,image_subset_image h.below.2⟩,h.reach.ren σ,?_⟩
  rw [ren_leaves,ren_leaves]
  exact image_subset_image h.leaves

lemma Network.TreeDisplay.rename (d : N.TreeDisplay M) (h : N.Binary) (σ : Perm) :
    (N.ren σ).TreeDisplay (M.ren σ) := by
  refine ⟨((d.binary h).ren σ).stable,?_⟩
  obtain ⟨_,P,p,o,m⟩ := d
  exact ⟨_,p.rename σ,o.ren σ,m.ren σ⟩

lemma Network.TreeDisplay.pull (d : (N.ren σ).TreeDisplay T) (h : N.Binary) :
    ∃ M, N.TreeDisplay M ∧ T = M.ren σ :=
  ⟨T.ren σ.symm,by simpa only [ren_symm] using d.rename (h.ren σ) σ.symm,by rw [symm_ren]⟩

lemma MinimalReduction.pull (s : MinimalReduction (N.ren σ) S) (h : N.Binary) :
    ∃ O, MinimalReduction N O ∧ S = O.map (act σ) := by
  refine ⟨_,by simpa only [ren_symm] using s.rename (h.ren σ) σ.symm,?_⟩
  rw [List.map_map,show act σ ∘ act σ.symm = id from funext (fun a => act_symm σ.symm a),
    List.map_id]

lemma reduced_ren (h : N.Binary) (k : M.Binary) (σ : Perm) (S : List Pair) (s : Bool) :
    Reduced (N.ren σ) (M.ren σ) (S.map (act σ)) s ↔ Reduced N M S s := by
  rw [Reduced,Reduced,h.ren_reduce,k.ren_reduce,ren_arcs_empty,ren_root,ren_root,σ.injective.eq_iff]

def Universal (N : Network) : Prop :=
  ∃ S, MinimalReduction N S ∧ TreeChildSequence S ∧
    ∀ M, N.TreeDisplay M → Reduced N M S false

lemma Universal.rename (c : Universal N) (h : N.Binary) (σ : Perm) :
    Universal (N.ren σ) := by
  obtain ⟨S,m,t,r⟩ := c
  refine ⟨_,m.rename h σ,(tc_map σ S).mpr t,?_⟩
  intro T k
  obtain ⟨M,d,rfl⟩ := k.pull h
  exact (reduced_ren h (d.binary h) σ S false).mpr (r M d)

lemma universal_check (h : N.Binary) (m : N.live S) (t : tcCheck S)
    (p : ∀ M ∈ N.localTrees, N.serves M S false) : Universal N := by
  refine ⟨S,(live_iff h).mp m,(tc_iff S).mp t,?_⟩
  intro M d
  exact (serves_iff h (d.binary h) S false).mp (p M ((localTrees_iff h).mpr d))

lemma instance_of_check (h : N.Binary) (k : ∃ T ∈ N.localTrees,
    T.root = M.root ∧ T.arcs = M.arcs) : N.TreeDisplay M := by
  obtain ⟨T,d,a,b⟩ := k
  rw [← Network.ext a b]
  exact (localTrees_iff h).mp d

end
end BlockCover
