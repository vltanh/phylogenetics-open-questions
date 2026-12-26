module
public import CrossingDeletion.Paths
@[expose] public noncomputable section
namespace CrossingDeletion
open scoped Classical
open Finset
variable {V L : Type} [DecidableEq V] {A B S T U W : Finset V} {x y : V} {f g : V → L} {k q : ℕ}

namespace Net
variable {G : Net V L}

theorem grow (h : G.connected A) (hx : x ∈ A) (hq : q < A.card) :
    ∃ U ⊆ A, G.connected U ∧ U.card = q+1 ∧ x ∈ U := by
  induction q with
  | zero =>
    refine ⟨{x},singleton_subset_iff.mpr hx,?_,card_singleton _,mem_singleton_self _⟩
    rintro P ⟨a,ha,pa⟩ _ y hy
    rw [mem_singleton.mp ha] at pa
    exact (mem_singleton.mp hy).symm ▸ pa
  | succ q ih =>
    obtain ⟨U,sub,conn,size,e⟩ := ih (by omega)
    have out : ∃ y ∈ A, y ∉ U := by
      by_contra! neg
      have := card_le_card (show A ⊆ U from fun _ hv => neg _ hv)
      omega
    obtain ⟨i,hi,j,hj,ne,adj⟩ := h.touch sub ⟨x,e⟩ out
    refine ⟨insert j U,insert_subset hj sub,?_,(card_insert_of_notMem ne).trans (by omega),
      mem_insert_of_mem e⟩
    rintro P ⟨a,ha,hp⟩ step
    have init : ∃ y ∈ U, P y := by
      rcases mem_insert.mp ha with eq|e
      · subst a
        exact ⟨i,hi,step _ (mem_insert_self _ _) _ (mem_insert_of_mem hi) (G.sym adj) hp⟩
      exact ⟨a,e,hp⟩
    have all := conn P init (fun _ m _ n => step _ (mem_insert_of_mem m) _ (mem_insert_of_mem n))
    intro y hy
    rcases mem_insert.mp hy with rfl|e
    · exact step _ (mem_insert_of_mem hi) _ (mem_insert_self _ _) adj (all i hi)
    exact all y e

theorem paint (G : Net V L) (S B A : Finset V) (q d : ℕ)
    (big : G.block (S \ B) A) (hq : q < A.card)
    (hd : ∀ z ∈ B, (S.filter (G.adj z)).card ≤ d) :
    ∃ U ⊆ A, U.card ≤ (1+B.card*d)*(q+1) ∧
    ∀ W, U ⊆ W → (G.centres W q).Nonempty ∧ A ∩ G.outside S B ⊆ G.centres W q := by
  obtain ⟨x,hx⟩ := big.2.1
  let R := insert x (A ∩ G.outside S B)
  have sub : R ⊆ A := insert_subset hx inter_subset_left
  have bound : R.card ≤ 1+B.card*d := (card_insert_le _ _).trans
    (by have := (card_le_card (inter_subset_right (s₁ := A))).trans (outside_bound S B d hd)
        omega)
  have part (r : ↥R) := grow big.2.2.1 (sub r.property) hq
  choose P hp using part
  refine ⟨R.attach.biUnion P,biUnion_subset.mpr (fun i _ => (hp i).1),?_,?_⟩
  · have h : ∀ i ∈ R.attach, (P i).card ≤ q+1 := fun i _ => (hp i).2.2.1.le
    have sz : (∑ i ∈ R.attach, (P i).card) ≤ R.card*(q+1) := by simpa using sum_le_sum h
    exact card_biUnion_le.trans (sz.trans (Nat.mul_le_mul_right _ bound))
  intro W hw
  have a : R ⊆ G.centres W q := by
    intro i hi
    let r : ↥R := ⟨i,hi⟩
    have h : P r ⊆ W := fun _ hy => hw (mem_biUnion.mpr ⟨r,mem_attach _ _,hy⟩)
    obtain ⟨_,c,sz,e⟩ := hp r
    exact mem_filter.mpr ⟨h e,_,h,c,by omega,e⟩
  exact ⟨⟨x,a (mem_insert_self _ _)⟩,fun _ hy => a (mem_insert_of_mem hy)⟩

theorem isolate (G : Net V L) (S B A T : Finset V)
    (big : G.block (S \ B) A) (wall : A ∩ G.outside S B ⊆ T)
    (part : G.block (S \ T) U) :
    U ⊆ S \ B ∨ U.card ≤ (S \ A).card := by
  by_cases e : ∃ x ∈ U, x ∈ A
  · left
    apply Subset.trans _ big.1
    intro x hx
    refine part.2.2.1 (fun z => z ∈ A) e ?_ _ hx
    intro i hi j hj adj a
    have ci := mem_sdiff.mp (part.1 hi)
    have cj := (mem_sdiff.mp (part.1 hj)).1
    have h : j ∉ B := fun h => ci.2 (wall (mem_inter.mpr
      ⟨a,mem_filter.mpr ⟨ci.1,j,h,G.sym adj⟩⟩))
    exact big.2.2.2 i a j (mem_sdiff.mpr ⟨cj,h⟩) adj
  right
  exact card_le_card fun i hi => mem_sdiff.mpr
    ⟨(mem_sdiff.mp (part.1 hi)).1,fun a => e ⟨i,hi,a⟩⟩

end Net
end CrossingDeletion
