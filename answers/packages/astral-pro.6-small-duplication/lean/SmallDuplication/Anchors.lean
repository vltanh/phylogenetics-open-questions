module
public import SmallDuplication.Branch
public import SmallDuplication.Median
public import SmallDuplication.LCA

@[expose] public noncomputable section

namespace SmallDuplication
open scoped Classical
variable {v n : ℕ} {G : GeneTree v n} {a b x y u p q z : Fin v}

variable {f : Fin 4 → Fin v}

def AnchorPair (G : GeneTree v n) (f : Fin 4 → Fin v) : Prop :=
  ∃ u w, u ≠ w ∧ IsAnchor G f u ∧ IsAnchor G f w ∧
    ∀ t, IsAnchor G f t → t = u ∨ t = w

private lemma on_cut (g : IsBinaryTree G) (e : G.adjacent a b)
    (lab : ∀ i, G.label (f i) ≠ none)
    {i j k l : Fin 4} (d : f i ≠ f j) (d' : f k ≠ f l)
    (all : ∀ t, t = i ∨ t = j ∨ t = k ∨ t = l)
    (h : Side G a b (f i) ∧ Side G a b (f j) ∧ Side G b a (f k) ∧ Side G b a (f l)) :
    AnchorPair G f := by
  obtain ⟨hi,hj,hk,hl⟩ := h
  obtain ⟨u,hu,su⟩ := g.anchor_exists e lab i j k d hi hj hk
  obtain ⟨w,hw,sw⟩ := g.anchor_exists (g.rev e) lab k l i d' hk hl hi
  refine ⟨u,w,fun eq => g.excl e (eq ▸ su) sw,hu,hw,?_⟩
  intro t ht
  rcases g.cover e t with a'|b'
  · exact .inl (g.anchor_unique e lab i j (by intro m; have := all m; grind) ht a' hu su)
  · exact .inr (g.anchor_unique (g.rev e) lab k l (by intro m; have := all m; grind) ht b' hw sw)

lemma IsBinaryTree.anchors (g : IsBinaryTree G) (lab : ∀ i, G.label (f i) ≠ none)
    (inj : Function.Injective f) {s : Split} (showing : Displays G f s) : AnchorPair G f := by
  obtain ⟨e,h⟩ := showing
  have aux : ∀ i j k l, i ≠ j → k ≠ l → (∀ t : Fin 4, t = i ∨ t = j ∨ t = k ∨ t = l) →
      separated e (f i) (f j) (f k) (f l) → AnchorPair G f := by
    intro i j k l ij kl all sep
    rcases sep with h'|h'
    · exact on_cut g e.property lab (inj.ne ij) (inj.ne kl) all h'
    · exact on_cut g (g.rev e.property) lab (inj.ne ij) (inj.ne kl) all h'
  cases s
  · exact aux 0 1 2 3 (by decide) (by decide) (by decide) h
  · exact aux 0 2 1 3 (by decide) (by decide) (by decide) h
  · exact aux 0 3 1 2 (by decide) (by decide) (by decide) h

lemma labels_inj {Q : Quartet n} (lab : ∀ i, G.label (f i) = some (Q i)) :
    Function.Injective f := by
  intro i j h
  apply Q.val.injective
  apply Option.some.inj
  rw [← lab,← lab,h]

lemma IsBinaryTree.classes_single (g : IsBinaryTree G) (e : Edge G)
    (single : ∀ u v x, G.label u = some x → G.label v = some x → u = v)
    {Q : Quartet n} {s : Split} (lab : ∀ i, G.label (f i) = some (Q i))
    (showing : Displays G f s) : (classes e Q s).card = 1 := by
  obtain ⟨u,w,ne,hu,hw,all⟩ :=
    g.anchors (fun i => by simp [lab i]) (labels_inj lab) showing
  obtain ⟨z,hz,uniq⟩ := g.lca e u w
  apply Finset.card_eq_one.mpr
  refine ⟨z,Finset.ext fun x => ?_⟩
  rw [Finset.mem_singleton]
  constructor
  · intro h
    obtain ⟨f',a,b,adm,_,diff,ha,hb,lca⟩ := (Finset.mem_filter.mp h).2
    have eq : f' = f := funext fun i => single _ _ _ (adm.1 i) (lab i)
    subst f'
    apply uniq
    rcases all a ha with rfl|rfl <;> rcases all b hb with rfl|rfl
    · contradiction
    · exact lca
    · exact ⟨lca.2.1,lca.1,fun t i j => lca.2.2 t j i⟩
    · contradiction
  · rintro rfl
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      f,u,w,g.admit e single lab,showing,ne,hu,hw,hz⟩

end SmallDuplication
