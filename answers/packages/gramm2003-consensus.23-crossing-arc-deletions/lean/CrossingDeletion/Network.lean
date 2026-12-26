module
public import CrossingDeletion.Regular
@[expose] public noncomputable section
namespace CrossingDeletion
open scoped Classical
open Finset
variable {V L : Type} [DecidableEq V] {A B S T U W : Finset V} {x y : V} {f g : V → L} {k q : ℕ}

namespace Net
variable {G : Net V L}

omit [DecidableEq V] in
theorem fits.sub (h : G.fits S f) (hs : U ⊆ S) : G.fits U f :=
  ⟨fun x hx => h.1 x (hs hx),fun x hx y hy => h.2 x (hs hx) y (hs hy)⟩

omit [DecidableEq V] in
theorem connected.unique (h : G.connected S) (hf : G.fits S f) (hg : G.fits S g)
    (rf : ∀ x ∈ S, G.reg x (f x)) (rg : ∀ x ∈ S, G.reg x (g x))
    (hx : x ∈ S) (he : f x = g x) : ∀ y ∈ S, f y = g y := by
  apply h (fun y => f y = g y) ⟨x,hx,he⟩
  intro i hi j hj a e
  have r := hg.2 i hi j hj a
  rw [← e] at r
  exact G.force a (hf.1 i hi) (hf.1 j hj) (hg.1 j hj) (rf _ hi) (rf _ hj) (rg _ hj)
    (hf.2 _ hi _ hj a) r

omit [DecidableEq V] in
theorem regular_bound (G : Net V L) (S : Finset V) (h : G.connected S) (x : V) (hx : x ∈ S)
    (F : Finset (V → L))
    (hf : ∀ f ∈ F, G.fits S f ∧ ∀ i ∈ S, G.reg i (f i))
    (distinct : ∀ f ∈ F, ∀ g ∈ F, (∀ y ∈ S, f y = g y) → f = g) :
    F.card ≤ (G.dom x).card := by
  apply card_le_card_of_injOn (fun f => f x)
  · exact fun _ e => (hf _ e).1.1 _ hx
  intro f a g b he
  exact distinct f a g b (h.unique (hf _ a).1 (hf _ b).1 (hf _ a).2 (hf _ b).2 hx he)

theorem patch_key (G : Net V L) (S U A T : Finset V) (f g : V → L)
    (border : G.boundary S U A) (keep : T ∩ U ⊆ A)
    (hf : G.fits S f) (hg : G.fits U g) (key : G.sameKey U A f g) :
    G.fits S (patch U f g) ∧ G.sameKey S T f (patch U f g) := by
  have eq (x) (hx : x ∈ A) : patch U f g x = f x := by simp [patch,key.2 x hx]
  have off (x) (hx : x ∉ U) : patch U f g x = f x := by simp [patch,hx]
  have on' (x) (hx : x ∈ U) : patch U f g x = g x := by simp [patch,hx]
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro x hx
    by_cases a : x ∈ U
    · rw [on' x a]; exact hg.1 _ a
    rw [off x a]; exact hf.1 _ hx
  · intro x hx y hy adj
    by_cases a : x ∈ U
    · by_cases b : y ∈ U
      · rw [on' x a,on' y b]; exact hg.2 _ a _ b adj
      rw [eq x (border.2.2 _ a _ hy b adj),off y b]; exact hf.2 _ hx _ hy adj
    by_cases b : y ∈ U
    · rw [eq y (border.2.2 _ b _ hx a (G.sym adj)),off x a]; exact hf.2 _ hx _ hy adj
    rw [off x a,off y b]; exact hf.2 _ hx _ hy adj
  · funext i
    have r := congrFun key.1 i
    change (∑ x ∈ U, G.cost x (f x) i) = ∑ x ∈ U, G.cost x (g x) i at r
    unfold bill
    rw [← sum_sdiff border.1,← sum_sdiff border.1,r]
    exact congrArg₂ (· + ·) (sum_congr rfl (fun x hx => by rw [off x (mem_sdiff.mp hx).2]))
      (sum_congr rfl (fun x hx => by rw [on' x hx]))
  intro x hx
  by_cases a : x ∈ U
  · exact (eq _ (keep (mem_inter.mpr ⟨hx,a⟩))).symm
  exact (off x a).symm

end Net
end CrossingDeletion
