module
public import BNNICertificates.Width
@[expose] public noncomputable section
namespace BNNICertificates
open scoped Classical
open Finset

variable {C a b s t : Side} {F G H : Topology} {i j n : ℕ}

namespace Ports
variable {k : ℕ} (P : Ports n k)

def AtNode (H : Topology) (s : Side) :=
  P.block 0 = «universe» n \ s ∧
  (∀ i ∈ «universe» k, i ≠ 0 → P.block i ∈ children H s) ∧
  ∀ b ∈ children H s, ∃ i ∈ «universe» k, i ≠ 0 ∧ P.block i = b

theorem build (h : Hierarchy n H) (hs : s ∈ H) (two : 2 ≤ s.card) :
    ∃ P : Ports n (1 + (children H s).card), P.AtNode H s := by
  let D := children H s
  let k := 1 + D.card
  let e := D.equivFin.symm
  let f := fun i : ℕ => if h : i-1 < D.card then (e ⟨i-1,h⟩).val else ∅
  let B := fun i : ℕ => if i = 0 then «universe» n \ s else f i
  have eq (i) (hi : i ∈ «universe» k) (z : i ≠ 0) :
      ∃ q : Fin D.card, q.val = i-1 ∧ B i = (e q).val := by
    have u := mem_range.mp hi
    unfold k at u
    have v : i-1 < D.card := by omega
    exact ⟨⟨_,v⟩,rfl,by simp [B,z,f,v]⟩
  have child_mem (i) (hi : i ∈ «universe» k) (z : i ≠ 0) : B i ∈ D := by
    obtain ⟨q,_,a⟩ := eq _ hi z
    exact a.symm ▸ (e q).property
  have all (b) (hb : b ∈ D) : ∃ i ∈ «universe» k, i ≠ 0 ∧ B i = b := by
    let q := e.symm ⟨b,hb⟩
    have m : q.val+1 ∈ «universe» k := mem_range.mpr (by dsimp [k]; omega)
    obtain ⟨r,z,u⟩ := eq _ m (by omega)
    have same : r = q := Fin.ext (by omega)
    refine ⟨_,m,by omega,?_⟩
    rw [u,same]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨b,hb⟩)
  have many : 3 ≤ k := Nat.add_le_add_left (h.branch hs two) 1
  have root : 0 ∈ B 0 := by
    obtain ⟨x,hx⟩ := h.live _ hs
    have z := mem_erase.mp (h.inside _ hs hx)
    have hx' := mem_range.mp z.2
    have no : 0 ∉ s := fun u => notMem_erase _ _ (h.inside _ hs u)
    simpa [B] using (mem_sdiff.mpr ⟨mem_range.mpr (by omega),no⟩ :
      0 ∈ «universe» n \ s)
  have dis (i) (hi : i ∈ «universe» k) (z : i ≠ 0) : Disjoint (B 0) (B i) := by
    have m := (child (child_mem i hi z)).2.1
    simp only [B,ite_true]
    exact disjoint_sdiff.symm.mono (Subset.refl _) m
  have live (i) (hi : i ∈ «universe» k) : (B i).Nonempty := by
    by_cases z : i = 0
    · subst i
      exact ⟨_,root⟩
    exact h.live _ (child (child_mem i hi z)).1
  have sep (i) (hi : i ∈ «universe» k) (j) (hj : j ∈ «universe» k) (ne : i ≠ j) :
      Disjoint (B i) (B j) := by
    by_cases p : i = 0
    · subst i
      exact dis _ hj ne.symm
    by_cases q : j = 0
    · subst j
      exact (dis _ hi ne).symm
    apply h.apart (child_mem _ hi p) (child_mem _ hj q)
    obtain ⟨a,ua,va⟩ := eq i hi p
    obtain ⟨b,ub,vb⟩ := eq j hj q
    intro bad
    have same := e.injective (Subtype.ext (va.symm.trans (bad.trans vb)))
    omega
  have union : («universe» k).biUnion B = «universe» n := by
    ext x
    constructor
    · intro m
      obtain ⟨i,hi,hx⟩ := mem_biUnion.mp m
      by_cases z : i = 0
      · subst i
        simp only [B,ite_true] at hx
        exact (mem_sdiff.mp hx).1
      exact (mem_erase.mp (h.inside _ (child (child_mem _ hi z)).1 hx)).2
    intro u
    by_cases z : x ∈ s
    · obtain ⟨b,hb,hx⟩ := h.cover hs two z
      obtain ⟨i,hi,_,rfl⟩ := all b hb
      exact mem_biUnion.mpr ⟨_,hi,hx⟩
    exact mem_biUnion.mpr ⟨0,mem_range.mpr (by omega),by simp [B,u,z]⟩
  exact ⟨⟨B,many,live,sep,union,root⟩,by simp [B],child_mem,all⟩

end Ports
end BNNICertificates
