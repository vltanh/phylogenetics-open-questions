module
public import UniversalFive.Moment
@[expose] public noncomputable section
namespace UniversalFive
open scoped Classical
open Finset

variable {m n k : ℕ} {T : Profile n}

theorem distinct_map (f : Fin m ↪ Fin n) (a b c d : Fin m) :
    distinct (f a) (f b) (f c) (f d) ↔ distinct a b c d := by
  simp [distinct]

theorem binary.res (ht : binary T) (f : Fin m ↪ Fin n) : binary (restrict T f) := by
  refine ⟨fun a b c d h => (distinct_map f a b c d).mp (ht.dist h),
    fun _ _ _ _ => ht.2.1 _ _ _ _,fun _ _ _ _ => ht.2.2.1 _ _ _ _,
    fun a b c d h => ht.resolve ((distinct_map f a b c d).mpr h),
    fun _ _ _ _ => ht.2.2.2.2.1 _ _ _ _,?_⟩
  exact fun _ _ _ _ _ q a b c d => ht.sat q (f.injective.ne a) (f.injective.ne b)
    (f.injective.ne c) (f.injective.ne d)

theorem restriction_upward {n m k : ℕ} (T : Profile n) (f : Fin m ↪ Fin n)
    (hT : binary T) (h : universal k (restrict T f)) : universal k T := by
  refine ⟨hT,fun S hs => ?_⟩
  obtain ⟨g,u⟩ := h.2 _ (hs.res f)
  exact ⟨g.trans f,u⟩

def Dendro.extend (D : Dendro n) : Dendro (n+1) where
  d := Fin.lastCases (motive := fun _ => Fin (n+1) → ℕ)
    (fun _ => high fun _ => D)
    (fun i => Fin.lastCases (motive := fun _ => ℕ) (high fun _ => D) (D.d i))
  sym a b := by
    cases a using Fin.lastCases <;> cases b using Fin.lastCases <;> simp [D.sym]
  tri := by
    intro a b c ab ac bc
    have bd (i j : Fin n) : D.d i j < high (fun _ => D) := below (fun _ => D) i i j
    cases a using Fin.lastCases <;> cases b using Fin.lastCases <;>
      cases c using Fin.lastCases <;> simp only [Fin.lastCases_castSucc,
        Fin.lastCases_last,Ne,Fin.castSucc_inj] at * <;> try contradiction
    · exact Or.inr (Or.inr ⟨bd _ _,rfl⟩)
    · exact Or.inr (Or.inl ⟨bd _ _,rfl⟩)
    · exact Or.inl ⟨bd _ _,rfl⟩
    exact D.tri ab ac bc

theorem extend_restrict (D : Dendro n) :
    restrict D.extend.tree Fin.castSuccEmb = D.tree := by
  funext i j k l
  apply propext
  unfold restrict Dendro.tree
  rw [distinct_map]
  simp [Dendro.near,Dendro.extend]

theorem hasHost.up (h : hasHost k m) (le : m ≤ n) : hasHost k n := by
  induction n, le using Nat.le_induction with
  | base => exact h
  | succ n _ ih =>
    obtain ⟨le,T,u⟩ := ih
    obtain ⟨D,v⟩ := represent u.1 univ
    have w := v.reverse u.1 D.binary_tree
    have e : D.tree = T := by
      funext a b c d
      exact propext ⟨w (mem_univ _) (mem_univ _) (mem_univ _) (mem_univ _),
        v (mem_univ _) (mem_univ _) (mem_univ _) (mem_univ _)⟩
    exact ⟨by omega,_,restriction_upward _ Fin.castSuccEmb D.extend.binary_tree
      (by rw [extend_restrict,e]; exact u)⟩

theorem everyHost.up (h : everyHost k m) (le : m ≤ n) : everyHost k n :=
  ⟨h.1.trans le,fun T ht => restriction_upward T (Fin.castLEEmb le) ht
    (h.2 _ (ht.res _))⟩

theorem gene_iff {n r : ℕ} (T : Profile n) (hT : binary T)
    (m : Fin r → ℕ) (f : ∀ i, Fin (m i) ↪ Fin n) (k : ℕ) :
    geneGuarantee T m f k ↔ ∀ i, universal k (restrict T (f i)) := by
  refine ⟨fun h i => ⟨hT.res _,fun S hs => ?_⟩,fun h S hs i => (h i).2 _ (hs i)⟩
  let A (j : Fin r) : Profile (m j) := if e : i = j then e ▸ S else restrict T (f j)
  have ok (j) : binary (A j) := by
    by_cases e : i = j
    · subst j; simpa [A]
    simpa [A,e] using hT.res (f j)
  simpa [A] using h A ok i


theorem factor_drop {m n : ℕ} (f : Fin m ↪ Fin (n+1)) (lt : m < n+1) :
    ∃ (g : Fin n ↪ Fin (n+1)) (h : Fin m ↪ Fin n), h.trans g = f := by
  have miss : ∃ a, ∀ i, f i ≠ a := by
    by_contra! no
    have s : Function.Surjective f := no
    have le : n+1 ≤ m := by simpa using Fintype.card_le_of_surjective f s
    omega
  obtain ⟨a,ha⟩ := miss
  choose h eh using fun i => Fin.exists_succAbove_eq_iff.mpr (ha i)
  have inj : Function.Injective h := by
    intro i j e
    apply f.injective
    rw [← eh i,← eh j,e]
  exact ⟨a.succAboveEmb,⟨h,inj⟩,Function.Embedding.ext eh⟩

theorem delete_step {m n : ℕ} {T : Profile n} (ht : binary T)
    (f : Fin m ↪ Fin n) (lt : m < n) (h : universal k (restrict T f)) :
    ∃ (j : ℕ) (_ : j + 1 = n) (g : Fin j ↪ Fin n), universal k (restrict T g) := by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨g,l,rfl⟩ := factor_drop f lt
    exact ⟨n,rfl,g,restriction_upward _ l (ht.res _) h⟩

end UniversalFive
