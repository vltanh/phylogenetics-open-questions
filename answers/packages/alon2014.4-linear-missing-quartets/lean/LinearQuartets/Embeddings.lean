module
public import LinearQuartets.Defs

@[expose] public section
namespace LinearQuartets
open Finset
set_option autoImplicit false

@[simp] theorem taxa_card {k n : ℕ} (e : Scope k n) : (taxa e).card = k := by simp [taxa]
@[simp] theorem mem_taxa {k n : ℕ} (e : Scope k n) (x : Fin n) :
    x ∈ taxa e ↔ ∃ j, e j = x := by simp [taxa]
@[simp] theorem taxa_order {k n : ℕ} (s : Finset (Fin n)) (h : s.card = k) :
    taxa (s.orderEmbOfFin h) = s := s.map_orderEmbOfFin_univ h

theorem taxa_inj {k n : ℕ} {e f : Scope k n} (h : taxa e = taxa f) : e = f := by
  have he := Finset.orderEmbOfFin_unique' (taxa_card e) (f := e)
    (fun j => (mem_taxa _ _).mpr ⟨j,rfl⟩)
  have hf := Finset.orderEmbOfFin_unique' (taxa_card e) (f := f)
    (fun j => h.symm ▸ (mem_taxa f _).mpr ⟨j,rfl⟩)
  exact he.trans hf.symm

@[simp] theorem taxa_refl (n : ℕ) : taxa ((OrderIso.refl (Fin n)).toOrderEmbedding) = univ := by
  ext x
  simp [taxa]

theorem scope_self {n : ℕ} (e : Scope n n) : e = (OrderIso.refl (Fin n)).toOrderEmbedding := by
  apply taxa_inj
  rw [taxa_refl]
  apply Finset.eq_of_subset_of_card_le (subset_univ _)
  simp

theorem taxa_trans_subset {j k n : ℕ} (c : Scope j k) (e : Scope k n) :
    taxa (c.trans e) ⊆ taxa e := by
  intro x hx
  obtain ⟨i,rfl⟩ := (mem_taxa _ _).mp hx
  exact (mem_taxa _ _).mpr ⟨c i,rfl⟩

theorem trans_scope_injective {j k n : ℕ} (e : Scope k n)
    {a b : Scope j k} (h : a.trans e = b.trans e) : a = b := by
  apply RelEmbedding.ext
  intro i
  exact e.injective (congrArg (fun f : Scope j n => f i) h)

theorem factor_embedding {j k n : ℕ} (c : Scope j n) (e : Scope k n)
    (h : taxa c ⊆ taxa e) : ∃ d : Scope j k, d.trans e = c := by
  classical
  have hh : ∀ i : Fin j, ∃ t : Fin k, e t = c i := fun i =>
    (mem_taxa e _).mp (h ((mem_taxa c _).mpr ⟨i,rfl⟩))
  choose g hg using hh
  have hm : StrictMono g := by
    intro i l hil
    apply e.lt_iff_lt.mp
    rw [hg i,hg l]
    exact c.strictMono hil
  refine ⟨OrderEmbedding.ofStrictMono g hm, ?_⟩
  apply RelEmbedding.ext
  intro i
  exact hg i

theorem containing_scope {j k n : ℕ} (c : Scope j n) (hjk : j ≤ k) (hkn : k ≤ n) :
    ∃ e : Scope k n, taxa c ⊆ taxa e := by
  obtain ⟨s,hs,_,hc⟩ := exists_subsuperset_card_eq (s := taxa c) (t := univ)
    (subset_univ _) (by simpa using hjk) (by simpa using hkn)
  exact ⟨s.orderEmbOfFin hc, by simpa using hs⟩

theorem scope_union_card_le_six {n : ℕ} (a b : Scope 5 n) (c : Cell n)
    (ha : taxa c ⊆ taxa a) (hb : taxa c ⊆ taxa b) :
    (taxa a ∪ taxa b).card ≤ 6 := by
  have hi : 4 ≤ (taxa a ∩ taxa b).card := by
    simpa using card_le_card (subset_inter ha hb)
  have hu := card_union_add_card_inter (taxa a) (taxa b)
  simp only [taxa_card] at hu
  omega

theorem common_six_scope {n : ℕ} (hn : 6 ≤ n) (a b : Scope 5 n) (c : Cell n)
    (ha : taxa c ⊆ taxa a) (hb : taxa c ⊆ taxa b) :
    ∃ e : Scope 6 n, taxa a ⊆ taxa e ∧ taxa b ⊆ taxa e := by
  obtain ⟨s,hs,_,hc⟩ := exists_subsuperset_card_eq
    (s := taxa a ∪ taxa b) (t := univ) (subset_univ _)
    (scope_union_card_le_six a b c ha hb) (by simpa using hn)
  refine ⟨s.orderEmbOfFin hc, ?_, ?_⟩
  · simpa using subset_trans subset_union_left hs
  · simpa using subset_trans subset_union_right hs

/-- A linear family has at most one missing support in each six-set (and hence
in each five-set). This is the only use of the missing-pattern hypothesis. -/
theorem holes_unique_in_scope {k n : ℕ} (P : PartialSystem n) (hP : LinearHoles P)
    (e : Scope k n) (hk : k ≤ 6) (a b : Cell n)
    (ha : taxa a ⊆ taxa e) (hb : taxa b ⊆ taxa e)
    (hpa : P a = none) (hpb : P b = none) : a = b := by
  by_contra hab
  have hi := hP a b hpa hpb hab
  have hu : (taxa a ∪ taxa b).card ≤ k := by
    simpa using card_le_card (union_subset ha hb)
  have hc := card_union_add_card_inter (taxa a) (taxa b)
  simp only [taxa_card] at hc
  omega

theorem pull_treeLike {k n : ℕ} (Q : System n) (e : Scope k n)
    (hQ : TreeLike Q) : TreeLike (pull Q e) := by
  intro f
  exact hQ (f.trans e)

theorem pull_threeCompatible {k n : ℕ} (P : PartialSystem n) (e : Scope k n)
    (hP : ThreeCompatible P) : ThreeCompatible (partialPull P e) := by
  intro a b c x y z ha hb hc
  obtain ⟨Q,hQ,hqa,hqb,hqc⟩ := hP (a.trans e) (b.trans e) (c.trans e) x y z ha hb hc
  exact ⟨pull Q e,pull_treeLike Q e hQ,hqa,hqb,hqc⟩

theorem pull_extends {k n : ℕ} (Q : System n) (P : PartialSystem n)
    (e : Scope k n) (h : Extends Q P) : Extends (pull Q e) (partialPull P e) := by
  intro c v hv
  exact h (c.trans e) v hv

end LinearQuartets
