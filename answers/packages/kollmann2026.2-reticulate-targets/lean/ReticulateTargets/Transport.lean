module

public import ReticulateTargets.Evaluate

set_option autoImplicit false

@[expose] public section

namespace ReticulateTargets
open Finset Relation

noncomputable section

open scoped Classical

open Network

variable {B H T U : Network} {x y z : ℕ} {p : Pair} {e : Arc} {S I O : List Pair}
variable {N M : Network} {σ : Perm}

lemma Network.Part.rename (h : N.Part M) (σ : Perm) : (N.ren σ).Part (M.ren σ) := by
  refine ⟨⟨congrArg σ h.below.1,image_subset_image h.below.2⟩,h.reach.ren σ,?_⟩
  rw [ren_leaves,ren_leaves]
  exact image_subset_image h.leaves

lemma Network.Display.rename (d : N.Display M) (h : N.Binary) (σ : Perm) :
    (N.ren σ).Display (M.ren σ) := by
  refine ⟨((d.binary h).ren σ).stable,?_⟩
  obtain ⟨_,P,p,m⟩ := d
  exact ⟨_,p.rename σ,m.ren σ⟩

lemma Network.Display.pull (d : (N.ren σ).Display T) (h : N.Binary) :
    ∃ M, N.Display M ∧ T = M.ren σ :=
  ⟨T.ren σ.symm,by simpa only [ren_symm] using d.rename (h.ren σ) σ.symm,by rw [symm_ren]⟩

lemma MinimalReduction.pull (s : MinimalReduction (N.ren σ) S) (h : N.Binary) :
    ∃ O, MinimalReduction N O ∧ S = O.map (act σ) := by
  refine ⟨_,by simpa only [ren_symm] using s.rename (h.ren σ) σ.symm,?_⟩
  rw [List.map_map,show act σ ∘ act σ.symm = id from funext (fun a => act_symm σ.symm a),
    List.map_id]

lemma reduced_ren (h : N.Binary) (k : M.Binary) (σ : Perm) (S : List Pair) (s : Bool) :
    Reduced (N.ren σ) (M.ren σ) (S.map (act σ)) s ↔ Reduced N M S s := by
  rw [Reduced,Reduced,h.ren_reduce,k.ren_reduce,ren_arcs_empty,ren_root,ren_root,σ.injective.eq_iff]

lemma Common.rename (c : Common N) (h : N.Binary) (σ : Perm) : Common (N.ren σ) := by
  intro T t
  obtain ⟨M,m,rfl⟩ := t.pull h
  obtain ⟨S,z,k⟩ := c _ m
  exact ⟨_,z.rename h σ,(reduced_ren h (m.binary h) σ S true).mpr k⟩

lemma Miss.rename {tc r : Bool} (c : Miss N tc r) (h : N.Binary) (σ : Perm) :
    Miss (N.ren σ) tc r := by
  obtain ⟨M,m,a,b,k⟩ := c
  refine ⟨_,m.rename h σ,?_,?_,?_⟩
  · rw [ren_leaves,card_image_of_injective _ σ.injective,a]
  · rw [ren_rets,card_image_of_injective _ σ.injective];exact b
  intro S hs ts red
  obtain ⟨O,o,rfl⟩ := hs.pull h
  exact k O o (fun e => (tc_map σ O).mp (ts e))
    ((reduced_ren h (m.binary h) σ O false).mp red)

def Universal (N : Network) : Prop :=
  ∃ S, MinimalReduction N S ∧ TreeChildSequence S ∧
    ∀ M, N.Display M → Reduced N M S false

lemma Universal.rename (c : Universal N) (h : N.Binary) (σ : Perm) :
    Universal (N.ren σ) := by
  obtain ⟨S,m,t,r⟩ := c
  refine ⟨_,m.rename h σ,(tc_map σ S).mpr t,?_⟩
  intro T k
  obtain ⟨M,d,rfl⟩ := k.pull h
  exact (reduced_ren h (d.binary h) σ S false).mpr (r M d)

lemma common_check (h : N.Binary) (p : ∀ M ∈ N.instances, ∃ S ∈ N.game, N.serves M S true) :
    Common N := by
  intro M d
  obtain ⟨S,m,t⟩ := p M ((instances_iff h).mpr d)
  exact ⟨_,(game_iff h).mp m,(serves_iff h (d.binary h) S true).mp t⟩

lemma universal_check (h : N.Binary) (m : N.live S) (t : tcCheck S)
    (p : ∀ M ∈ N.instances, N.serves M S false) : Universal N := by
  refine ⟨S,(live_iff h).mp m,(tc_iff S).mp t,?_⟩
  intro M d
  exact (serves_iff h (d.binary h) S false).mp (p M ((instances_iff h).mpr d))

lemma tip_common (x : ℕ) : Common (tip x) := by
  intro M d
  have eq : (tip x).arcs = ∅ := rfl
  have he : M.arcs = ∅ := by
    obtain ⟨_,P,p,m⟩ := d
    have ep := subset_empty.mp (eq ▸ p.below.2)
    have st : P.Stable := by
      intro x y c
      exact notMem_empty _ (ep ▸ show (x,y) ∈ P.arcs from c.edge)
    rw [← st.eq m,ep]
  have hx : x ∈ M.leaves := by
    have all := d.leaves
    rw [empty_leaves he,tip_leaves,singleton_subset_iff,mem_singleton] at all
    rw [empty_leaves he,all];simp
  rw [empty_from_leaf he hx]
  exact ⟨[],minimal_empty (tip_binary x) eq,⟨rfl,fun _ => rfl⟩⟩

lemma F_common : Common F := common_check F_binary (by decide +kernel)
lemma C_common : Common C := common_check C_binary (by decide +kernel)

set_option maxHeartbeats 1500000 in
lemma D_common : Common D := common_check D_binary (by decide +kernel)

lemma C_universal : Universal C :=
  universal_check (S := [(4,3),(4,3)]) C_binary
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def leftTri := triangle 0 1 3 4 6

lemma instance_of_check (h : N.Binary) (k : ∃ T ∈ N.instances,
    T.root = M.root ∧ T.arcs = M.arcs) : N.Display M := by
  obtain ⟨T,d,a,b⟩ := k
  rw [← Network.ext a b]
  exact (instances_iff h).mp d

lemma D_miss : Miss D true false := by
  have t := instance_of_check (M := leftTri) D_binary (by decide +kernel)
  refine ⟨_,t,by decide +kernel,by simp,?_⟩
  intro S m tc red
  have check : ∀ S ∈ D.game, tcCheck S → ¬D.serves leftTri S false := by decide +kernel
  exact check _ ((game_iff D_binary).mpr m) ((tc_iff S).mpr (tc rfl))
    ((serves_iff D_binary (t.binary D_binary) _ _).mpr red)

end
end ReticulateTargets
