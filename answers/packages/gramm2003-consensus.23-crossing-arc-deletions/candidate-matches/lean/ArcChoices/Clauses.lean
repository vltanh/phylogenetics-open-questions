module
public import ArcChoices.Viable
@[expose] public noncomputable section
namespace ArcChoices
open scoped Classical
open Finset
variable {n m : ℕ} {A : Word n} {B : Word m} {p q : Cell n m}

theorem hits {V I : Finset (Cell n m)} {P : Finset (Finset (Cell n m))}
    (hp : Blocks A B V P) (hi : I ⊆ V) (hind : Independent A B I) :
    (P.filter fun g => ¬ Disjoint g I).card = I.card := by
  let F := fun g : Finset (Cell n m) => g ∩ I
  have dis : (↑P : Set _).PairwiseDisjoint F := by
    intro g hg k hk ne
    exact (hp.2.2 g hg k hk ne).mono inter_subset_left inter_subset_left
  have cover : P.biUnion F = I := by
    ext x
    constructor
    · intro h
      obtain ⟨g,_,u⟩ := mem_biUnion.mp h
      exact (mem_inter.mp u).2
    intro h
    have hx := hi h
    rw [← hp.1] at hx
    obtain ⟨g,hg,hm⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨g,hg,mem_inter.mpr ⟨hm,h⟩⟩
  have size (g) (hg : g ∈ P) :
      (F g).card = if ¬ Disjoint g I then 1 else 0 := by
    split
    · rename_i e
      apply Nat.le_antisymm
      · rw [card_le_one]
        intro a ha b hb
        obtain ⟨ag,ai⟩ := mem_inter.mp ha
        obtain ⟨bg,bi⟩ := mem_inter.mp hb
        exact by_contra fun ne =>
          (hp.2.1 g hg).2.2 a ag b bg ne (hind a ai b bi ne)
      obtain ⟨a,ha,h⟩ := not_disjoint_iff.mp e
      exact card_pos.mpr ⟨a,mem_inter.mpr ⟨ha,h⟩⟩
    · rename_i e
      exact card_eq_zero.mpr (disjoint_iff_inter_eq_empty.mp (not_not.mp e))
  calc
    _ = ∑ g ∈ P, if ¬ Disjoint g I then (1 : ℕ) else 0 := by rw [sum_boole]; simp
    _ = ∑ g ∈ P, (F g).card := sum_congr rfl fun g hg => (size g hg).symm
    _ = I.card := by rw [← card_biUnion dis,cover]

theorem block_deficit {n m : Nat} (A : Word n) (B : Word m) (V I : Finset (Cell n m))
    (P : Finset (Finset (Cell n m))) (hp : Blocks A B V P) (hi : I ⊆ V)
    (hind : Independent A B I) (q : Nat) :
    violations A B P I q + I.card = P.card := by
  have good : ((I ×ˢ I).filter fun z =>
      index z.1 < index z.2 ∧ ¬ compatible A B z.1 z.2) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro z h
    obtain ⟨u,e,bad⟩ := mem_filter.mp h
    obtain ⟨a,b⟩ := mem_product.mp u
    exact bad (hind _ a _ b (fun he => e.ne (congrArg index he)))
  have h := card_filter_add_card_filter_not (s := P) (fun g => Disjoint g I)
  rw [hits hp hi hind] at h
  simpa [violations,good] using h

theorem respects {I : Finset (Cell n m)} {P : Finset (Finset (Cell n m))} {k : Nat}
    (h : violations A B P I k ≤ k) : Independent A B I := by
  have ord (u v) (hu : u ∈ I) (hv : v ∈ I) (lt : index u < index v) :
      compatible A B u v := by
    by_contra bad
    have pos : 0 < ((I ×ˢ I).filter fun z =>
        index z.1 < index z.2 ∧ ¬ compatible A B z.1 z.2).card :=
      card_pos.mpr ⟨(u,v),mem_filter.mpr ⟨mem_product.mpr ⟨hu,hv⟩,lt,bad⟩⟩
    unfold violations at h
    have hle := Nat.mul_le_mul_left (k+1) pos
    rw [Nat.mul_one] at hle
    omega
  intro a ha b hb e
  rcases lt_or_gt_of_ne (show index a ≠ index b from fun he => e (index_inj he)) with l|l
  · exact ord _ _ ha hb l
  exact (ord _ _ hb ha l).swap

theorem clause_reduction {n m : Nat} (A : Word n) (B : Word m) (ka kb : Nat)
    (P : Finset (Finset (Cell n m))) (hp : Blocks A B (viable A B (target n m ka kb)) P)
    (hL : target n m ka kb ≤ P.card) :
    (∃ l, ArcAligned A B l ∧ n ≤ l.length + ka ∧ m ≤ l.length + kb) ↔
    ∃ I ⊆ viable A B (target n m ka kb),
      violations A B P I (P.card - target n m ka kb) ≤ P.card - target n m ka kb := by
  have norm (l : List (Cell n m)) :
      (n ≤ l.length + ka ∧ m ≤ l.length + kb) ↔ target n m ka kb ≤ l.length := by
    unfold target
    omega
  simp_rw [norm,viable_independent]
  constructor
  · rintro ⟨I,hi,hind,hcard⟩
    refine ⟨I,hi,?_⟩
    have h := block_deficit A B _ I P hp hi hind (P.card - target n m ka kb)
    omega
  rintro ⟨I,hi,hv⟩
  have hind := respects hv
  have h := block_deficit A B _ I P hp hi hind (P.card - target n m ka kb)
  exact ⟨I,hi,hind,by omega⟩

end ArcChoices
