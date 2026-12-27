module

public import LevelOneCover.WideRows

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

lemma Binary.not_at_root (h : N.Binary) (f : N.E v y) (g : N.E v u) (m : y ∈ N.leaves)
    (t : N.inDegree u = 2) : v ≠ N.root := by
  rintro rfl
  have n : y ≠ u := fun a => leaf_not_ret h m (a.symm ▸ mem_ret.mpr ⟨g.right,t⟩)
  obtain ⟨w,ne,e⟩ := other_parent t g
  rcases (h.reachable e.left).cases_head with eq|⟨z,d,q⟩
  · exact ne eq
  have k := mem_children.mpr d
  rw [pair_children h f g n,mem_insert,mem_singleton] at k
  rcases k with rfl|rfl
  · exact e.not_leaf (leaf_stop m q ▸ m)
  exact h.clean.no_back e q

lemma Binary.slot (h : N.Binary) : Slot b N p e ↔ N.PickAt p e := by
  constructor
  · rintro ⟨n,a,c,u,v,f,g,k⟩
    refine ⟨n,a,c,u,v,f,g,?_⟩
    rcases k with z|⟨ne,d,t,_,rfl⟩
    · exact .inl z
    exact .inr ⟨ne,by have := h.degrees t.right;omega,t,rfl⟩
  rintro ⟨n,a,c,u,v,f,g,k⟩
  refine ⟨n,a,c,u,v,f,g,?_⟩
  rcases k with z|⟨ne,d,t,rfl⟩
  · exact .inl z
  exact .inr ⟨ne,d.ge,t,.inr (h.not_at_root ((parents_unique.mp g _).mpr rfl) t c d),rfl⟩

lemma Binary.advance (h : N.Binary) (b : Bool) (p : Pair) :
    Network.advance b N p = N.pick p := by
  have eq : chooseCut b N p = N.cut p := by
    cases a : chooseCut b N p with
    | none =>
      cases e : N.cut p with
      | none => rfl
      | some q =>
        rw [slot_iff.mpr (h.slot.mpr (cut_iff.mp e))] at a
        contradiction
    | some q => exact (cut_iff.mpr (h.slot.mp (slot_iff.mp a))).symm
  rw [← play_eq h,Network.advance,play,eq]
  cases N.cut p <;> rfl

lemma Binary.walk (h : N.Binary) (b : Bool) (S : List Pair) :
    advanceAll b N S = N.reduce S := by
  induction S generalizing N with
  | nil => rfl
  | cons p S ih => rw [advance_cons,h.advance,reduce_cons,ih (h.pick p)]

lemma Binary.row (h : N.Binary) : Row b N S ↔ MinimalReduction N S := by
  rw [Row,MinimalReduction,h.walk]
  have eff : effective b N S ↔ Effective N S := by
    induction S generalizing N with
    | nil => rfl
    | cons p S ih => rw [effective,Effective,h.advance,ih (h.pick p)]
  rw [eff]

lemma Binary.cover (h : N.Binary) : Cover b N ↔ FiniteCover N := by
  rw [h.phylo.cover,universal_iff h]
  refine forall_congr' fun T => forall_congr' fun t => ?_
  rw [←survives_iff h (t.tree h).1 t.display.leaves]
  simp only [Joint,CommonMinimal,CommonReduction,h.row,(t.tree h).1.walk,MinimalReduction]
  grind

lemma Phylo.joint_empty (h : N.Phylo) (e : N.arcs = ∅) :
    Joint b N T ↔ T.arcs = ∅ := by
  constructor
  · rintro ⟨S,r,q⟩
    have n := h.length_bound r.2.1
    rw [e,card_empty] at n
    have l : S = [] := List.length_eq_zero_iff.mp (by omega)
    rwa [l,advance_nil] at q
  exact fun q => ⟨[],h.row trivial e,q⟩

lemma Phylo.test (h : N.Phylo) {k : ℕ} (n : N.arcs.card ≤ k) :
    reachTest b k N T ↔ Joint b N T := by
  induction k generalizing N T with
  | zero =>
    have e := card_eq_zero.mp (by omega : N.arcs.card = 0)
    simp [reachTest,e,h.joint_empty e]
  | succ k ih =>
    rw [reachTest]
    split
    · rename_i e
      rw [decide_eq_true_eq,h.joint_empty e]
    rename_i ne
    simp only [decide_eq_true_eq,options_iff]
    constructor
    · rintro ⟨p,⟨_,a⟩,s⟩
      obtain ⟨S,m,q⟩ := (ih (h.play b p) (by have := a.lt h; omega)).mp s
      exact ⟨p::S,m.cons h (a.changes h),q⟩
    rintro ⟨S,r,q⟩
    cases S with
    | nil => exact (ne r.2.2).elim
    | cons p S =>
      obtain ⟨e,a⟩ := r.first
      exact ⟨_,⟨e,a⟩,(ih (h.play b p) (by have := a.lt h; omega)).mpr
        ⟨S,r.tail h,q⟩⟩

lemma Phylo.test_cover (h : N.Phylo) : coverTest b N ↔ Cover b N := by
  simp only [coverTest,decide_eq_true_eq,h.trees,h.test le_rfl,h.cover]

end
end Network
end LevelOneCover
