module
public import TernaryTree.Ports
@[expose] public noncomputable section
namespace TernaryTree
open Finset

theorem invariant (f m : Family) (P : ℕ ⊕ Block → Prop)
    (constant : ∀ v ∈ f, v ∉ m → ∀ p q, Incident f v p → Incident f v q → (P p ↔ P q))
    (x y : ℕ ⊕ Block) (path : Relation.ReflTransGen (Adj f m) x y) : P x ↔ P y := by
  induction path with
  | refl => rfl
  | tail _ arc ih =>
    obtain ⟨v,vf,vm,p,q⟩ := arc
    exact ih.trans (constant v vf vm _ _ p q)

theorem disconnect (f m : Family) (d root : Block) (hf : Tree f)
    (non : ∀ a ∈ f, a.Nonempty) (r : root ∈ f) (sub : m ⊆ f)
    (hit : Hits f d m) (x y : ℕ) (xr : x ∈ root) (yr : y ∈ root)
    (sing : {x} ∈ f) (xd : x ∈ d) (yd : y ∉ d) :
    ¬ Relation.ReflTransGen (Adj f m) (.inl x) (.inl y) := by
  intro path
  let pool := f.filter fun s => x ∈ s ∧ y ∈ s
  obtain ⟨s,hs,low⟩ := exists_min_image pool card ⟨root,mem_filter.mpr ⟨r,xr,yr⟩⟩
  obtain ⟨sf,xs,ys⟩ := mem_filter.mp hs
  obtain ⟨w,wm,ws,xy⟩ := hit s sf x xs y ys xd yd
  have wf := sub wm
  have eq : x ∈ w ↔ y ∈ w := by
    apply invariant f m (Inside w) _ _ _ path
    intro v vf vm p q a b
    have ne : v ≠ w := fun e => vm (e.symm ▸ wm)
    exact (side f hf non w v wf vf ne p a).trans (side f hf non w v wf vf ne q b).symm
  have xw := xy.elim id eq.mpr
  have yw := eq.mp xw
  have minw (a : Block) (af : a ∈ f) (ax : x ∈ a) (aw : a ⊂ w) : y ∉ a := by
    intro ay
    exact (not_lt_of_ge (low a (mem_filter.mpr ⟨af,ax,ay⟩)))
      ((card_lt_card aw).trans_le (card_le_card ws))
  let chain := f.filter fun a => x ∈ a ∧ a ⊂ w
  have one : ({x} : Block) ⊂ w := by
    refine ⟨singleton_subset_iff.mpr xw,fun t => yd ?_⟩
    simpa [mem_singleton.mp (t yw)] using xd
  obtain ⟨u,h,top⟩ := exists_max_image chain card
    ⟨{x},mem_filter.mpr ⟨sing,mem_singleton_self _,one⟩⟩
  obtain ⟨uf,xu,uw⟩ := mem_filter.mp h
  have child : Child f u w := by
    refine ⟨uf,uw,?_⟩
    intro v vf uv vw
    exact (not_lt_of_ge (top v (mem_filter.mpr ⟨vf,uv.1 xu,vw⟩))) (card_lt_card uv)
  apply minw u uf xu uw
  have same : x ∈ u ↔ y ∈ u := by
    apply invariant f m (Below u) _ _ _ path
    intro v vf vm p q a b
    have ne : v ≠ w := fun e => vm (e.symm ▸ wm)
    exact (branch f hf non w u v child wf vf ne p a).trans
      (branch f hf non w u v child wf vf ne q b).symm
  exact same.mp xu

theorem price {P B : Type} [DecidableEq P] [Fintype P] [DecidableEq B] [Fintype B]
    (f m : Family) (d root : Block) (hf : Tree f) (non : ∀ a ∈ f, a.Nonempty)
    (r : root ∈ f) (sub : m ⊆ f) (hit : Hits f d m) (sing : ∀ x ∈ root, {x} ∈ f)
    (bags : B → Finset P) (node : B → Block) (inj : Function.Injective node)
    (allNodes : ∀ b, node b ∈ f) (tag : P → ℕ ⊕ Block)
    (inc : ∀ b, ∀ p ∈ bags b, Incident f (node b) (tag p))
    (t c s : Finset P) (a : Least bags t c s)
    (term : ∀ p ∈ t, ∃ x ∈ root, tag p = .inl x ∧ (x ∈ d ↔ p ∈ c)) :
    cost bags s ≤ m.card := by
  classical
  let reach (p : P) := ∃ x ∈ d ∩ root, Relation.ReflTransGen (Adj f m) (.inl x) (tag p)
  let chosen := univ.filter reach
  have eq : chosen ∩ t = c := by
    ext y
    constructor
    · intro h
      obtain ⟨h1,h2⟩ := mem_inter.mp h
      obtain ⟨x,hx,path⟩ := (mem_filter.mp h1).2
      obtain ⟨z,zr,zt,zc⟩ := term y h2
      obtain ⟨xd,xr⟩ := mem_inter.mp hx
      rw [zt] at path
      by_contra n
      exact disconnect f m d root hf non r sub hit x z xr zr (sing x xr) xd (mt zc.mp n) path
    intro h
    have yt := (mem_inter.mp (show y ∈ s ∩ t by rw [a.agrees]; exact h)).2
    obtain ⟨x,xr,e,v⟩ := term y yt
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,x,mem_inter.mpr ⟨v.mpr h,xr⟩,
      by rw [e]⟩,yt⟩
  apply (a.optimal _ eq).trans
  calc
    _ ≤ ∑ b : B, if node b ∈ m then 1 else 0 := by
      apply sum_le_sum
      intro b _
      by_cases e : node b ∈ m
      · simp only [e,ite_true,mixed]
        split <;> omega
      rw [ite_eq_right e]
      unfold mixed
      split
      · rename_i h
        obtain ⟨⟨p,hp⟩,⟨q,hq⟩⟩ := h
        obtain ⟨pb,cp⟩ := mem_inter.mp hp
        obtain ⟨qb,nq⟩ := mem_sdiff.mp hq
        obtain ⟨x,hx,path⟩ := (mem_filter.mp cp).2
        exact False.elim (nq (mem_filter.mpr ⟨mem_univ _,x,hx,path.tail
          ⟨node b,allNodes b,e,inc b p pb,inc b q qb⟩⟩))
      exact le_rfl
    _ ≤ m.card := by
      let keep := univ.filter fun b => node b ∈ m
      have u : keep.image node ⊆ m := by
        intro v hv
        obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
        exact (mem_filter.mp hb).2
      have l := card_le_card u
      rw [card_image_of_injective _ inj] at l
      simpa [keep,← sum_filter] using l

end TernaryTree
