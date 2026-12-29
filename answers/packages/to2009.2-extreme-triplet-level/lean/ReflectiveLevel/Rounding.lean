module

public import ReflectiveLevel.Reduction

set_option autoImplicit false

@[expose] public section

namespace ReflectiveLevel

open Finset Relation

/-- A single profile with a length independent of the requested cover bound. -/
theorem cover_rounding {V D : Type} [Fintype V] [Fintype D]
    (G : D → Bool → V) (distinct : ∀ e, G e false ≠ G e true) (d : V)
    (U : Profile (Hard.Block V)) (tree : ReflectCap U 0) (b : ℕ)
    (fit : ConsistentCap (Hard.Instance G d U (Fintype.card V)) b) :
    ∃ C : Finset V, Hard.Cover G C ∧ Fintype.card (Hard.Mob V D) + 4 * C.card ≤ b := by
  by_cases low : b ≤ Hard.threshold V D (Fintype.card V)
  · have many : sides b < Hard.span V D (Fintype.card V) := by
      unfold Hard.span sides
      omega
    obtain ⟨A,le,hit⟩ := cover_lower G distinct d U tree b _ many fit
    obtain ⟨C,hc,h⟩ := Hard.spread (k := (b - Fintype.card (Hard.Mob V D)) / 4)
      A (by omega) hit
    exact ⟨C,h,by omega⟩
  exact ⟨univ,fun e => ⟨false,mem_univ _⟩,by rw [card_univ]; unfold Hard.threshold at low; omega⟩

/-- The minimum containing level encodes the minimum vertex cover size. -/
theorem cover_distortion {V D : Type} [Fintype V] [Fintype D]
    (G : D → Bool → V) (distinct : ∀ e, G e false ≠ G e true) (d : V)
    (U : Profile (Hard.Block V)) (tree : ReflectCap U 0) (t L : ℕ)
    (ht : Hard.coverAt G t) (least : ∀ C, Hard.Cover G C → t ≤ C.card)
    (opt : ConsistentCap (Hard.Instance G d U (Fintype.card V)) L)
    (minL : ∀ b, ConsistentCap (Hard.Instance G d U (Fintype.card V)) b → L ≤ b) :
    Fintype.card (Hard.Mob V D) + 4 * t ≤ L ∧
    L ≤ Fintype.card (Hard.Mob V D) + 4 * t + 3 ∧
    (L - Fintype.card (Hard.Mob V D)) / 4 = t ∧
    ∀ b, ConsistentCap (Hard.Instance G d U (Fintype.card V)) b →
      ∃ C : Finset V, Hard.Cover G C ∧ C.card - t ≤ b - L := by
  obtain ⟨R,hr,q⟩ := cover_rounding G distinct d U tree L opt
  have tr := least R hr
  obtain ⟨C,small,hc⟩ := ht
  obtain ⟨s,N,h,r,g⟩ := cover_upper G d U tree (Hard.span V D (Fintype.card V)) C hc
  have ub := minL (Fintype.card (Hard.Mob V D) + 4 * C.card + 3)
    ⟨s,N,h,(cap_iff h).mp (cap_of_mass (by rw [mass_eq h];exact r)),g⟩
  refine ⟨by omega, by omega, by omega, fun b fit => ?_⟩
  obtain ⟨A,ha,m⟩ := cover_rounding G distinct d U tree b fit
  exact ⟨A,ha,by omega⟩

/-- Comparison constants for the reduction from positive cubic instances. -/
theorem cubic_distortion (v e t L : ℕ) (positive : 0 < v) (cubic : 2 * e = 3 * v)
    (covers : e ≤ 3 * t) (lb : 8 * v + 8 * e + 4 * t ≤ L)
    (ub : L ≤ 8 * v + 8 * e + 4 * t + 3) :
    L ≤ 47 * t ∧ 22 * v ≤ L := by
  omega

/-- Transfer component bounds for the bipartition and greedy rules to the whole profile. -/
theorem cubic_approximation {ι : Type} (S : Finset ι) (ne : S.Nonempty)
    (v t c : ι → ℕ) (bounds : ∀ i ∈ S,
      (6 ≤ v i ∧ v i = 2 * t i ∧ c i = t i) ∨
      (4 ≤ v i ∧ v i + 2 ≤ 2 * t i ∧ 3 * c i ≤ 2 * v i + 1))
    (L b : ℕ) (lb : 20 * (∑ i ∈ S, v i) + 4 * (∑ i ∈ S, t i) ≤ L)
    (cost : b ≤ 20 * (∑ i ∈ S, v i) + 4 * (∑ i ∈ S, c i) + 3) :
    92 * b ≤ 95 * L := by
  classical
  have aggregate : ∀ T : Finset ι, T ⊆ S →
      92 * (20 * (∑ i ∈ T, v i) + 4 * (∑ i ∈ T, c i) + 3 * T.card) ≤
      95 * (20 * (∑ i ∈ T, v i) + 4 * (∑ i ∈ T, t i)) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | @insert i T notin ih =>
      intro sub
      have h := bounds i (sub (mem_insert_self i T))
      have q := ih (Subset.trans (subset_insert _ _) sub)
      simp only [sum_insert notin, card_insert_of_notMem notin]
      omega
  have h := aggregate S (Subset.refl _)
  have hn := card_pos.mpr ne
  omega

namespace Hard

open Sum

variable {V D : Type} [Fintype V] {n : ℕ}
    {G : D → Bool → V} {d : V} {U : Profile (Block V)}

lemma unique_tree {X : Type} {T : Profile X} (h : ReflectCap T 0) {a b c : X}
    (p : T a b c) (q : T a c b) : False := by
  obtain ⟨s,N,g,k,rfl⟩ := h
  rw [display_eq g] at p q
  obtain ⟨_,S,t,p⟩ := p
  obtain ⟨_,R,u,q⟩ := q
  by_cases eq : S = R
  · subst R
    exact conflict t p q
  obtain ⟨z,hz⟩ := different_join t u eq
  exact (card_pos.mpr ⟨z,mem_joins.mpr hz⟩).not_ge (mass_zero ((cap_iff g).mpr k))

lemma mixed_only (tree : ReflectCap U 0) {m : Mob V D} {z : Zone V} {i j : Fin n} (ne : i ≠ j)
    (p : Input G d U n (inl (z,j)) (inr m) (inl (z,i))) :
    allowed G m z ∧ i < j := by
  classical
  obtain ⟨_,no|⟨σ,s,h⟩⟩ := p
  · exact no.elim
  simp only [project, fixed, port] at h
  have eq : σ m = z := by
    by_contra no
    exact unique_tree (tree_skeleton tree n) h (anchor_same (Fin.castSucc_injective _ |>.ne ne.symm) (Ne.symm no))
  refine ⟨eq ▸ s m,?_⟩
  rw [eq] at h
  by_contra! lt
  have less := lt_of_le_of_ne lt ne.symm
  cases z with
  | none => simp [skeleton,split,anchor,product,comb,not_lt.mpr less.le] at h
  | some z => simp [skeleton,split,anchor,product,comb,not_lt.mpr less.le] at h

end Hard

open Sum

/-- A triplet with a mobile and a pair of anchors recovers both order and access. -/
theorem recover_access {V D : Type} [Fintype V] (G : D → Bool → V) (d : V)
    (U : Profile (Hard.Block V)) (tree : ReflectCap U 0)
    (n : ℕ) (m : Hard.Mob V D) (z : Hard.Zone V) (i j : Fin n) :
    Hard.Input G d U n (inl (z,j)) (inr m) (inl (z,i)) ↔
    Hard.allowed G m z ∧ i < j := by
  constructor
  · intro h
    exact Hard.mixed_only tree (fun e => h.1.2.1 (by rw [e])) h
  rintro ⟨a,b⟩
  exact Hard.signal a b

/-- Mobile taxa are precisely those in a pair with all orientations at every third taxon. -/
theorem recover_mobile {V D : Type} [Fintype V] [Fintype D] (G : D → Bool → V) (d : V)
    (U : Profile (Hard.Block V)) (tree : ReflectCap U 0)
    (n : ℕ) (large : 3 ≤ n) (x : Hard.Label V D n) :
    (∃ m, x = inr m) ↔
    ∃ y, x ≠ y ∧ ∀ z, DistinctTriple x y z →
      Hard.Input G d U n x y z ∧ Hard.Input G d U n x z y ∧ Hard.Input G d U n y z x := by
  constructor
  · rintro ⟨m,rfl⟩
    obtain ⟨u,ne⟩ := Hard.alt d m
    refine ⟨inr u,fun e => ne (Sum.inr.inj e),?_⟩
    rintro (z|z) ⟨a,b,c⟩ <;>
      exact ⟨⟨⟨a,b,c⟩,.inl trivial⟩,⟨⟨b,a,c.symm⟩,.inl trivial⟩,
         ⟨⟨c,a.symm,b.symm⟩,.inl trivial⟩⟩
  rintro ⟨y,ne,h⟩
  rcases x with ⟨a,i⟩|m
  · rcases y with ⟨b,j⟩|u
    · have third : ∃ k : Fin n, k ≠ i ∧ k ≠ j := by
        let t : Fin n := ⟨0,by omega⟩
        let u : Fin n := ⟨1,by omega⟩
        let v : Fin n := ⟨2,by omega⟩
        by_contra! no
        have p := no t
        have q := no u
        have r := no v
        simp only [t,u,v,ne_eq,Fin.ext_iff] at p q r
        omega
      obtain ⟨k,ki,kj⟩ := third
      obtain ⟨p,q,_⟩ := h (inl (a,k))
        ⟨ne,by simp [ki.symm],by simp [kj.symm]⟩
      obtain ⟨_,e|⟨σ,_,p⟩⟩ := p
      · exact e.elim
      obtain ⟨_,e|⟨τ,_,q⟩⟩ := q
      · exact e.elim
      exact (Hard.unique_tree (Hard.tree_skeleton tree n) p q).elim
    have other : ∃ j : Fin n, i ≠ j := by
      by_cases z : i.val = 0
      · exact ⟨⟨1,by omega⟩,by simp [Fin.ext_iff,z]⟩
      exact ⟨⟨0,by omega⟩,by simp [Fin.ext_iff,z]⟩
    obtain ⟨j,diff⟩ := other
    obtain ⟨p,_,q⟩ := h (inl (a,j)) ⟨ne,by simp [diff],by simp⟩
    have wf := (show Reflective _ from ⟨_,(full_input G d U tree n).1⟩).data.2.1
    exact ((Hard.mixed_only tree diff.symm p).2.not_ge
      (Hard.mixed_only tree diff ((wf.1 _ _ _).mp q)).2.le).elim
  exact ⟨m,rfl⟩

end ReflectiveLevel
