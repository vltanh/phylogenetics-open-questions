module

public import GalledMinors.Subtrees

@[expose] public section
namespace GalledMinors

noncomputable section

theorem path_predicate {V : Type} (R : V → V → Prop) (t : Bags V) (k : ℕ)
    (ht : Ready t k) (he : ∀ u v, R u v → pairBag t u v)
    (S : Set V) (x y : V) (hx : x ∈ S)
    (h : Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ R a b) x y) :
    ∃ P, runs t P ∧ (∀ b, x ∈ b → P b) ∧ (∀ b, y ∈ b → P b) ∧
      ∀ b, P b → meets S b := by
  induction h with
  | refl =>
    exact ⟨fun b => x ∈ b,ht.run x,fun _ hb => hb,fun _ hb => hb,
      fun _ hb => ⟨x,hx,hb⟩⟩
  | @tail u v _ huv ih =>
    obtain ⟨P,hp,h₁,h₂,h₃⟩ := ih
    obtain ⟨b,hb,hu,hv⟩ := he u v huv.2.2
    refine ⟨fun z => P z ∨ v ∈ z,runs_union _ ht.join P _ hp (ht.run v)
      (fun _ _ => ⟨b,hb,h₂ b hu,hv⟩),fun z hz => Or.inl (h₁ z hz),
      fun _ hz => Or.inr hz,?_⟩
    rintro z (hz|hz)
    · exact h₃ z hz
    · exact ⟨v,huv.2.1,hz⟩

theorem connected_trace {V : Type} (R : V → V → Prop) (t : Bags V) (k : ℕ)
    (ht : Ready t k) (he : ∀ u v, R u v → pairBag t u v)
    (S : Set V) (hs : ConnectedWithin R S) : runs t (meets S) := by
  apply runs_of_pairs
  rintro a b _ _ ⟨x,hx,hxa⟩ ⟨y,hy,hyb⟩
  obtain ⟨P,hp,h₁,h₂,h₃⟩ := path_predicate R t k ht he S x y hx (hs x hx y hy)
  exact ⟨P,hp,h₁ a hxa,h₂ b hyb,h₃⟩

theorem minor_bound {V : Type} (R : V → V → Prop) (k n : ℕ)
    (h : Width R k) (C : CliqueMinor R n) : n ≤ k+1 := by
  obtain ⟨t,ht,hv,he⟩ := h
  have ho (i j : Fin n) : hit t (fun b => meets (C.branch i) b ∧ meets (C.branch j) b) := by
    by_cases hij : i = j
    · subst j
      obtain ⟨x,hx⟩ := C.nonempty i
      obtain ⟨b,hb,hxb⟩ := hv x
      exact ⟨b,hb,⟨x,hx,hxb⟩,⟨x,hx,hxb⟩⟩
    obtain ⟨x,hx,y,hy,hxy⟩ := C.touching i j hij
    obtain ⟨b,hb,hxb,hyb⟩ := he x y hxy
    exact ⟨b,hb,⟨x,hx,hxb⟩,⟨y,hy,hyb⟩⟩
  obtain ⟨b,hb,ha⟩ := bag_helly t ht.join (fun i => meets (C.branch i))
    (fun i => connected_trace R t k ht he _ (C.connected i)) ho
  have hw (i : Fin n) : ∃ v : b, v.val ∈ C.branch i := by
    obtain ⟨v,h₁,h₂⟩ := ha i
    exact ⟨⟨v,h₂⟩,h₁⟩
  choose f hf using hw
  have hi : Function.Injective f := by
    intro i j h'
    by_contra hne
    exact Set.disjoint_left.mp (C.disjoint i j hne) (hf i) (h'.symm ▸ hf j)
  have hc := Fintype.card_le_of_injective f hi
  rw [Fintype.card_fin,Fintype.card_coe] at hc
  exact hc.trans (ht.size b hb)

theorem width_attained {V : Type} [Fintype V] (R : V → V → Prop) :
    Width R (treewidth R) := by
  apply Nat.sInf_mem (s := {k | Width R k})
  refine ⟨Fintype.card V,.tip Finset.univ,⟨trivial,fun _ => trivial,?_⟩,?_,?_⟩
  · intro b hb
    change (Finset.univ : Finset V) = b at hb
    subst b
    simp
  · exact fun v => ⟨_,rfl,Finset.mem_univ v⟩
  · exact fun u v _ => ⟨_,rfl,Finset.mem_univ u,Finset.mem_univ v⟩

theorem width_min {V : Type} (R : V → V → Prop) (k : ℕ)
    (hk : Width R k) : treewidth R ≤ k := by
  exact Nat.sInf_le (s := {n | Width R n}) hk

theorem width_mono {V : Type} (R S : V → V → Prop)
    (h : ∀ u v, R u v → S u v) (k : ℕ) (hw : Width S k) : Width R k := by
  obtain ⟨t,ht,hv,he⟩ := hw
  exact ⟨t,ht,hv,fun u v hu => he _ _ (h u v hu)⟩

theorem treewidth_minor {V : Type} [Fintype V] (R : V → V → Prop) (n : ℕ)
    (C : CliqueMinor R n) : n - 1 ≤ treewidth R := by
  have h := minor_bound R _ n (width_attained R) C
  omega

end

end GalledMinors
