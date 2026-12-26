module
public import CrossingDeletion.Large
@[expose] public noncomputable section
namespace CrossingDeletion
open scoped Classical
open Finset
variable {V L : Type} [DecidableEq V] {A B S T U W : Finset V} {x y : V} {f g : V → L} {k q : ℕ}

namespace Net
variable {G : Net V L}


omit [DecidableEq V] in
theorem contracted_force (G : Net V L) (U : Finset V) (x y : V) (a : L) (f g : V → L)
    (h : G.connected U) (hy : y ∈ U) (edge : G.adj x y) (d : a ∈ G.dom x) (r : G.reg x a)
    (hf : G.fits U f) (hg : G.fits U g)
    (rf : ∀ z ∈ U, G.reg z (f z)) (rg : ∀ z ∈ U, G.reg z (g z))
    (p : G.rule x y a (f y)) (q : G.rule x y a (g y)) :
    ∀ z ∈ U, f z = g z :=
  h.unique hf hg rf rg hy (G.force edge d (hf.1 _ hy) (hg.1 _ hy) r (rf _ hy) (rg _ hy) p q)

theorem combine (G : Net V L) (A S : Finset V) (f : V → L) (parts : Finset (Finset V))
    (g : Finset V → V → L) (ha : A ⊆ S) (hf : G.fits A f)
    (hp : ∀ U ∈ parts, G.block (S \ A) U)
    (sep : ∀ U ∈ parts, ∀ W ∈ parts, ∀ x ∈ U, x ∈ W → U = W)
    (cover : ∀ x ∈ S \ A, ∃ U ∈ parts, x ∈ U)
    (localFit : ∀ U ∈ parts, G.fits U (g U))
    (cross : ∀ U ∈ parts, ∀ x ∈ U, ∀ y ∈ A, G.adj x y →
      G.rule x y (g U x) (f y) ∧ G.rule y x (f y) (g U x)) :
    ∃ h, G.fits S h ∧ (∀ x ∈ A, h x = f x) ∧ (∀ U ∈ parts, ∀ x ∈ U, h x = g U x) ∧
      ∀ i, G.bill S h i = G.bill A f i + ∑ U ∈ parts, G.bill U (g U) i := by
  let h : V → L := fun x => if e : x ∈ S \ A then g (cover x e).choose x else f x
  have core (x) (hx : x ∈ A) : h x = f x := by simp [h,hx]
  have own (U) (e : U ∈ parts) (x) (hx : x ∈ U) : h x = g U x := by
    have m := (hp _ e).1 hx
    obtain ⟨z,y⟩ := (cover x m).choose_spec
    simp only [h,dite_eq_left m,sep _ z U e x y hx]
  refine ⟨h,⟨?_,?_⟩,core,own,?_⟩
  · intro x hx
    by_cases a : x ∈ A
    · rw [core x a]; exact hf.1 _ a
    obtain ⟨U,e,p⟩ := cover x (mem_sdiff.mpr ⟨hx,a⟩)
    rw [own _ e x p]; exact (localFit _ e).1 _ p
  · intro x hx y hy adj
    by_cases a : x ∈ A
    · rw [core x a]
      by_cases b : y ∈ A
      · rw [core y b]; exact hf.2 _ a _ b adj
      obtain ⟨U,e,p⟩ := cover y (mem_sdiff.mpr ⟨hy,b⟩)
      rw [own _ e y p]
      exact (cross _ e _ p _ a (G.sym adj)).2
    obtain ⟨U,e,p⟩ := cover x (mem_sdiff.mpr ⟨hx,a⟩)
    rw [own _ e x p]
    by_cases b : y ∈ A
    · rw [core y b]; exact (cross _ e _ p _ b adj).1
    have v := (hp _ e).2.2.2 _ p y (mem_sdiff.mpr ⟨hy,b⟩) adj
    rw [own _ e _ v]
    exact (localFit _ e).2 _ p _ v adj
  intro i
  have eq : S \ A = parts.biUnion id :=
    Subset.antisymm (fun x hx => mem_biUnion.mpr (cover _ hx))
      (biUnion_subset.mpr fun U e => (hp _ e).1)
  have hd : (parts : Set (Finset V)).PairwiseDisjoint id :=
    fun U e W d ne => disjoint_left.mpr fun x hx hy => ne (sep U e W d x hx hy)
  unfold bill
  rw [← sum_sdiff ha,eq,sum_biUnion hd,add_comm]
  exact congrArg₂ (· + ·) (sum_congr rfl (fun x hx => by rw [core _ hx]))
    (sum_congr rfl (fun U e => sum_congr rfl (fun x hx => by rw [own U e x hx])))

end Net
end CrossingDeletion
