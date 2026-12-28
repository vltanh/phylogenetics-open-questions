module

public import MasnHardness.Region
public import MasnHardness.Sketch
public import MasnHardness.Code

set_option autoImplicit false

@[expose] public section

namespace MasnHardnessChallenge
noncomputable section
open Finset
open scoped Classical

variable {V W α β : Type} [DecidableEq V] [DecidableEq W]
  {N : Network V α} {P : Network W β} {u v w : V}
  {A B C : Set V} {a b : α} {t l r : Form α}

variable {T : Network W α}

lemma Image.numbered (D : Image N T) (ht : IsTree T) : Displays N (number T id Function.injective_id) := by
  let f := D.f ∘ decode T
  let p := D.p ∘ Prod.map (decode T) (decode T)
  have dec : ∀ i ∈ numbers T, decode T i ∈ T.vertices ∧ code T (decode T i) = i := by
    intro i hi
    obtain ⟨x,h,rfl⟩ := mem_image.mp hi
    rw [decode_code h]
    exact ⟨h,rfl⟩
  have own : ∀ {z i}, belongs (number T id Function.injective_id) f p i z →
      belongs T D.f D.p (decode T i) z := by
    rintro z i (g|⟨j,e,h⟩)
    · exact Or.inl g
    · exact Or.inr ⟨_,edge_decode e,h⟩
  refine Image.showing (T:=number T id Function.injective_id) ⟨f,p,?_,?_,?_,?_⟩ (number_tree ht)
  · intro i hi
    exact D.onNodes _ (dec _ hi).1
  · intro i a h
    have e := lab_mem h
    change mark T id i = some a at h
    simp [mark,mark_in h] at h
    exact D.labels _ _ h
  · intro i j e
    exact D.route _ _ (edge_decode e)
  · intro i hi j hj z g q
    have k := D.own _ (dec _ hi).1 _ (dec _ hj).1 _ (own g) (own q)
    exact (dec _ hi).2.symm.trans ((congrArg (code T) k).trans (dec _ hj).2)

variable [DecidableEq α]

def Sketch.image (S : Sketch N A u t) (h : t.sound) : Image N (canonical t h) where
  f := S.f
  p := fun e => S.p e.2
  onNodes := fun _ m => (S.mem _ m).1
  labels := by
    intro l a e
    have m := lab_mem e
    obtain ⟨rfl,_⟩ := (canonical_tag h).mp e
    exact S.mark _ m _ rfl
  route := by
    intro x y e
    obtain ⟨m,c⟩ := arc_iff.mp e
    have hy := (S.mem _ (Form.nodes_sub m c.isNode)).2
    exact ⟨List.ne_nil_of_mem hy,S.arc _ m _ c⟩
  own := by
    intro x hx y hy z zx zy
    have inside : ∀ {w}, w ∈ t.nodes →
        belongs (canonical t h) S.f (fun e => S.p e.2) w z → z ∈ S.p w := by
      rintro w m (rfl|⟨_,_,p⟩)
      · exact (S.mem _ m).2
      · exact p
    exact S.sep x hx y hy z (inside hx zx) (inside hy zy)

lemma common_display {M : Network W α} (h : realizes N t) (g : realizes M t) :
    ∃ U : Network ℕ α, Labels U = t.tags ∧ Displays N U ∧ Displays M U := by
  have ht := h.at_start.sound
  let U := number (canonical t ht) id Function.injective_id
  refine ⟨U,?_,(h.at_start.sketch.some.image ht).numbered (canonical_tree ht),
    (g.at_start.sketch.some.image ht).numbered (canonical_tree ht)⟩
  simp [U,number_labels,canonical_labels]

variable {M : Network W α}

/-- `lem:equiv` Directed path displays and disjoint branching spans give the same optimum. -/
theorem Proof.span_opt {V W α : Type} [DecidableEq V] [DecidableEq W] [DecidableEq α]
    (N : Network V α) (M : Network W α) : AgreementOpt N M = treeOpt N M := by
  unfold AgreementOpt treeOpt
  congr 1
  ext s
  rw [mem_filter,mem_filter]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · rintro ⟨U,rfl,h,g⟩
    exact display_common h g
  · rintro ⟨t,rfl,h,g⟩
    exact common_display h g

lemma opt_bound (h : realizes N t) (g : realizes M t) : t.tags.card ≤ treeOpt N M := by
  unfold treeOpt
  exact le_sup (f:=Finset.card) (mem_filter.mpr
    ⟨mem_powerset.mpr (subset_inter h.tags g.tags),t,rfl,h,g⟩)

lemma opt_upper {n : ℕ} (h : ∀ t : Form α, realizes N t → realizes M t → t.tags.card ≤ n) :
    treeOpt N M ≤ n := by
  unfold treeOpt
  apply Finset.sup_le
  intro s hs
  obtain ⟨_,t,rfl,x,y⟩ := mem_filter.mp hs
  exact h t x y

lemma opt_mono {n : ℕ} (h : ∀ t : Form α, realizes N t → realizes M t → n ≤ t.tags.card → False)
    (hn : 0 < n) : treeOpt N M < n := by
  apply Nat.lt_of_le_of_lt (opt_upper (n:=n-1) ?_) (by omega)
  intro t x y
  have := not_le.mpr (show t.tags.card < n from lt_of_not_ge (h t x y))
  omega

lemma opt_attained (h : 0 < treeOpt N M) :
    ∃ t : Form α, realizes N t ∧ realizes M t ∧ t.tags.card = treeOpt N M := by
  by_contra ne
  refine (lt_irrefl _ (opt_mono ?_ h))
  intro t x y z
  exact ne ⟨t,x,y,le_antisymm (opt_bound x y) z⟩

end
end MasnHardnessChallenge
