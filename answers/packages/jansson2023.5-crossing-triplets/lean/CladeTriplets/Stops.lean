module
public import CladeTriplets.Covers
@[expose] public noncomputable section
namespace CladeTriplets
open scoped Classical
open Finset
variable {n : ℕ} {T S : Tree n} {U V A B H : Clade n} {a b c : Fin n}

def band (T : Tree n) (U : Clade n) : Clade n := parent T U \ U

theorem edge_info (e : U ∈ edges T) : U ∈ T.nodes ∧ U ≠ univ ∧ 1 < U.card := mem_filter.mp e

theorem stop_exists (h : 1 < U.card) (v : V ∈ T.nodes)
    (i : U ⊆ V) (m : c ∉ V) : ∃ W ∈ edges T, U ⊆ W ∧ c ∈ band T W := by
  let G := T.nodes.filter fun W => U ⊆ W ∧ c ∉ W
  obtain ⟨W,t,l⟩ := exists_max_image G card ⟨V,mem_filter.mpr ⟨v,i,m⟩⟩
  obtain ⟨p,k,g⟩ := mem_filter.mp t
  have e : W ≠ univ := by intro d;apply g;rw [d];exact mem_univ _
  have q := T.inhabited_nodes _ p
  have y := sub_parent T q e
  refine ⟨W,mem_filter.mpr ⟨p,e,h.trans_le (card_le_card k)⟩,k,mem_sdiff.mpr ⟨?_,g⟩⟩
  by_contra j
  exact (card_lt_card y).not_ge (l _ (mem_filter.mpr
    ⟨parent_node T q e,k.trans (ssubset_def.mp y).1,j⟩))

theorem stop_unique (e : U ∈ edges T) (f : V ∈ edges T) (i : a ∈ U) (j : a ∈ V)
    (p : c ∈ band T U) (q : c ∈ band T V) : U = V := by
  have l {H W} (u : H ∈ edges T) (v : W ∈ edges T)
      (x : c ∈ band T H) (y : c ∈ band T W) (k : H ⊆ W) : H = W := by
    by_contra ne
    exact (mem_sdiff.mp y).2 (parent_le (T.inhabited_nodes _ (edge_info u).1)
      (edge_info v).1 (Finset.ssubset_iff_subset_ne.mpr ⟨k,ne⟩) (mem_sdiff.mp x).1)
  exact (T.chain (edge_info e).1 (edge_info f).1 i j).elim
    (l e f p q) (fun k => (l f e q p k).symm)

theorem shows_strip (d : a ≠ b) :
    shows T a b c ↔ ∃ U ∈ edges T, a ∈ U ∧ b ∈ U ∧ c ∈ band T U := by
  constructor
  · rintro ⟨V,j,l,m,k⟩
    obtain ⟨W,e,i,p⟩ := stop_exists (U := {a,b}) (by rw [card_pair d];decide) j
      (insert_subset_iff.mpr ⟨l,singleton_subset_iff.mpr m⟩) k
    exact ⟨W,e,i (by simp),i (by simp),p⟩
  rintro ⟨U,e,h,g,t⟩
  exact ⟨U,(edge_info e).1,h,g,(mem_sdiff.mp t).2⟩

theorem shows_swap : shows T a b c ↔ shows T b a c := by
  constructor <;> rintro ⟨U,i,j,k,l⟩ <;> exact ⟨U,i,k,j,l⟩

theorem shows.exclusive (p : shows T a b c) : ¬shows T a c b := by
  obtain ⟨U,u,i,j,k⟩ := p
  rintro ⟨V,v,l,m,o⟩
  exact (T.chain u v i l).elim (fun t => o (t j)) (fun t => k (t m))

theorem shape_first : shape T a b c = 1 ↔ shows T a b c := by
  unfold shape
  split_ifs <;> simp_all

theorem shape_second : shape T a b c = 2 ↔ shows T a c b := by
  unfold shape
  have j : shows T a b c → ¬shows T a c b := shows.exclusive
  split_ifs <;> simp_all

theorem shape_third : shape T a b c = 3 ↔ shows T b c a := by
  have j : shows T a b c → ¬shows T b c a := fun e => (shows_swap.mp e).exclusive
  have k : shows T a c b → ¬shows T b c a :=
    fun e m => (shows_swap.mp e).exclusive (shows_swap.mp m)
  unfold shape
  split_ifs <;> simp_all

theorem shape_cases (T : Tree n) (a b c : Fin n) :
    shape T a b c = 0 ∨ shape T a b c = 1 ∨ shape T a b c = 2 ∨ shape T a b c = 3 := by
  unfold shape;split_ifs <;> simp

end CladeTriplets
