module
public import DenseEnumeration.Defs
import all DenseEnumeration.Defs
public section

namespace DenseEnumeration
open Finset Relation Relation.ReflTransGen

variable {N : Network} {B X S T : Taxa} {x y z u v : Nat} {F : Arcs}

def near (N : Network) (x y : Nat) : Prop := (x,y) ∈ N.arcs ∨ (y,x) ∈ N.arcs

abbrev walk (N : Network) (S : Taxa) :=
  ReflTransGen (fun i j => i ∈ S ∧ j ∈ S ∧ near N i j)

theorem walk_mono (h : S ⊆ T) (p : walk N S x y) : walk N T x y :=
  ReflTransGen.mono (fun _ _ e => ⟨h e.1, h e.2.1, e.2.2⟩) _ _ p

theorem walk_rev (p : walk N S x y) : walk N S y x := by
  induction p with
  | refl => exact .refl
  | tail _ e ih => exact .head ⟨e.2.1, e.1, Or.symm e.2.2⟩ ih

private theorem depart (p : walk N S x y) (ne : y ≠ x) :
    ∃ z, near N x z ∧ z ∈ S.erase x ∧ walk N (S.erase x) z y := by
  induction p with
  | refl => exact (ne rfl).elim
  | @tail i j p e ih =>
    by_cases h : i = x
    · subst i
      exact ⟨j, e.2.2, mem_erase.mpr ⟨ne, e.2.1⟩, .refl⟩
    obtain ⟨z, ez, hz, q⟩ := ih h
    exact ⟨z, ez, hz, q.tail ⟨mem_erase.mpr ⟨h,e.1⟩, mem_erase.mpr ⟨ne,e.2.1⟩, e.2.2⟩⟩

/-- A vertex that can still reach the block after any other vertex is deleted. -/
private def stable (N : Network) (B : Taxa) (x : Nat) : Prop :=
  ∀ t, x ≠ t → ∃ b ∈ B.erase t, walk N (N.vertices.erase t) x b

private theorem stable_step (hs : S ⊆ N.vertices) (hx : x ∈ S)
    (a : stable N B x) (b : stable N B y) (e : near N x z)
    (hz : z ∈ S.erase x) (p : walk N (S.erase x) z y) (hy : y ≠ x) :
    stable N B z := by
  intro t h
  by_cases ht : t = x
  · subst t
    obtain ⟨i, hi, w⟩ := b x hy
    exact ⟨i, hi, (walk_mono (erase_subset_erase _ hs) p).trans w⟩
  obtain ⟨i, hi, w⟩ := a t (Ne.symm ht)
  exact ⟨i, hi, .head ⟨mem_erase.mpr ⟨h,hs (mem_of_mem_erase hz)⟩,
    mem_erase.mpr ⟨Ne.symm ht, hs hx⟩, Or.symm e⟩ w⟩

private theorem inside {S : Taxa} {x : Nat} (C : Taxa) (hc : ∀ i ∈ N.vertices, stable N B i → i ∈ C)
    (hs : S ⊆ N.vertices) (hx : x ∈ S) (a : stable N B x) (b : stable N B y)
    (p : walk N S x y) : walk N (S ∩ C) x y := by
  by_cases h : y = x
  · subst y
    exact .refl
  obtain ⟨z, e, hz, q⟩ := depart p h
  have az := stable_step hs hx a b e hz q h
  have hz' := mem_of_mem_erase hz
  have w := inside C hc ((erase_subset _ _).trans hs) hz az b q
  exact .head ⟨mem_inter.mpr ⟨hx, hc x (hs hx) a⟩, mem_inter.mpr ⟨hz', hc z (hs hz') az⟩, e⟩
    (walk_mono (inter_subset_inter (erase_subset _ _) (Subset.refl C)) w)
termination_by S.card
decreasing_by exact card_erase_lt_of_mem hx

private theorem attach (hc : ∀ i ∈ N.vertices, stable N B i → i ∈ T)
    (hs : S ⊆ N.vertices) (a : stable N B x) (hx : x ∈ S)
    (ha : ∃ b ∈ B ∩ S, walk N S x b) :
    ∃ b ∈ B ∩ S, walk N (S ∩ T) x b := by
  obtain ⟨b, hb', p⟩ := ha
  have ab : stable N B b := fun t h => ⟨b,mem_erase.mpr ⟨h, (mem_inter.mp hb').1⟩,.refl⟩
  exact ⟨b, hb', inside T hc hs hx a ab p⟩

private theorem extend_connected (hc : ∀ i ∈ N.vertices, stable N B i ↔ i ∈ T)
    (hb : B ⊆ T) (hs : S ⊆ N.vertices)
    (conn : connectedOn (near N) (B ∩ S))
    (access : ∀ i ∈ S, stable N B i → ∃ b ∈ B ∩ S, walk N S i b) :
    connectedOn (near N) (S ∩ T) := by
  have ext := fun i hi => (hc i hi).mp
  have anyPath : ∀ i ∈ S ∩ T, ∃ b ∈ B ∩ S, walk N (S ∩ T) i b := by
    intro i hi
    obtain ⟨hi,hit⟩ := mem_inter.mp hi
    have a := (hc i (hs hi)).mpr hit
    exact attach ext hs a hi (access i hi a)
  intro i hi j hj
  obtain ⟨b,hb',p⟩ := anyPath i hi
  obtain ⟨c,hc',q⟩ := anyPath j hj
  have h : B ∩ S ⊆ S ∩ T := fun _ hu => mem_inter.mpr
    ⟨(mem_inter.mp hu).2, hb (mem_inter.mp hu).1⟩
  exact (p.trans (walk_mono h (conn b hb' c hc'))).trans (walk_rev q)

theorem block_separator (hb : N.blob B) (hx : x ∈ N.vertices) (ho : x ∉ B) :
    ∃ t, x ≠ t ∧ ∀ b ∈ B.erase t, ¬walk N (N.vertices.erase t) x b := by
  classical
  by_contra! hc
  have st : stable N B x := hc
  let C := N.vertices.filter (stable N B)
  have cv : C ⊆ N.vertices := filter_subset _ _
  have ce : ∀ i ∈ N.vertices, stable N B i ↔ i ∈ C := by
    intro i hi
    simp [C,hi]
  have bc : B ⊆ C := by
    intro i hi
    exact (ce i (hb.1 hi)).mp (fun t h => ⟨i, mem_erase.mpr ⟨h,hi⟩, .refl⟩)
  apply ho
  suffices N.support C by
    have eq := hb.2.2.2 C cv bc this
    exact eq ▸ (ce x hx).mp st
  obtain ⟨ne,conn,cut⟩ := hb.2.2.1
  refine ⟨ne.mono bc, ?_, ?_⟩
  · have c : connectedOn (near N) (B ∩ N.vertices) := by
      rw [inter_eq_left.mpr hb.1]
      exact conn
    have e := extend_connected ce bc (Subset.refl N.vertices) c
    rw [inter_eq_right.mpr cv] at e
    apply e
    intro i _ hi
    obtain ⟨b,hm,p⟩ := hi (i+1) (Nat.ne_of_lt (Nat.lt_succ_self _))
    have h := mem_of_mem_erase hm
    exact ⟨b, mem_inter.mpr ⟨h,hb.1 h⟩, walk_mono (erase_subset _ _) p⟩
  intro t _
  have hB : B ∩ N.vertices.erase t = B.erase t := by
    ext i
    simp only [mem_inter,mem_erase]
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,hb.1 h.2⟩⟩
  have hC : N.vertices.erase t ∩ C = C.erase t := by
    ext i
    simp only [mem_inter,mem_erase]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,cv h.2⟩,h.2⟩⟩
  have c : connectedOn (near N) (B ∩ N.vertices.erase t) := by
    rw [hB]
    by_cases ht : t ∈ B
    · exact cut t ht
    rw [erase_eq_of_notMem ht]
    exact conn
  have e := extend_connected ce bc (erase_subset _ _) c
  rw [hC] at e
  apply e
  intro i hi a
  rw [hB]
  exact a t (mem_erase.mp hi).1

end DenseEnumeration
