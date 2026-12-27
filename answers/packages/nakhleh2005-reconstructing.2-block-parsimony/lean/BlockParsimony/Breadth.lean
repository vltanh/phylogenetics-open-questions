module

public import BlockParsimony.Height

set_option autoImplicit false

@[expose] public section

namespace BlockParsimony

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

variable {V A B : Type} {g : Net V} {vs : List V} {P : Partition V B}
variable {k : ℕ} {b : B} {v u : V} {S : Finset V} {fixed : V → Prop}

theorem fibre_total (T S : Finset V) (pred : V → V) (h : ∀ u ∈ T, pred u ∈ S) :
    (∑ v ∈ S, (group T pred v).card) = T.card := by
  simpa [group] using sum_fiberwise_of_maps_to h (fun _ => (1 : ℕ))

theorem child_sum (g : Net V) (S : Finset V) :
    ∑ v ∈ S, (g.children S v).card =
      ∑ v ∈ S, (g.parents v ∩ S).card := by
  have h (v : V) : inflow g S (fun _ => 1) v = (g.parents v ∩ S).card := by
    unfold inflow
    rw [←sum_filter]
    simpa using congrArg Finset.card (show
      ({u ∈ g.parents v | u ∈ S} : Finset V) = g.parents v ∩ S from by ext; simp)
  simpa only [h,mul_one] using incidence g S (fun _ => 1)

theorem parent_count (g : Net V) (v : V) :
    (g.parents v).card = 1 + bit (g.retic v) := by
  by_cases h : g.parent v false = g.parent v true
  · simp [Net.retic,bit,Net.parents,h]
  · simp [Net.retic,bit,Net.parents,h]

theorem Split.total_degrees (H : Split P g vs k) (b : B) :
    ∑ v ∈ body P vs b, (g.near (body P vs b) v).card ≤
      2 * (body P vs b).card + 2 * k := by
  let S := body P vs b
  have hi : ∑ v ∈ S, (g.parents v ∩ S).card ≤ S.card + k := by
    have hu (v : V) : (g.parents v ∩ S).card ≤ 1 + bit (g.retic v) :=
      (card_le_card (inter_subset_left)).trans_eq (parent_count _ _)
    have h := sum_le_sum (s:=S) (fun v _ => hu v)
    rw [sum_add_distrib,sum_bit] at h
    simpa [S] using h.trans (Nat.add_le_add_left (H.width b) _)
  have h := sum_le_sum (s:=S)
    (fun v _ => card_union_le (g.parents v ∩ S) (g.children S v))
  rw [sum_add_distrib,child_sum] at h
  exact h.trans (by dsimp [S] at *;omega)

theorem Survey.adjacent (q : Survey P g vs) (hv : v ∈ vs)
    (hn : v ≠ P.entry (P.tag v)) :
    q.prev v ∈ g.near (body P vs (P.tag v)) v ∧ q.depth (q.prev v)+1 = q.depth v := by
  have hp : q.depth v ≠ 0 := fun h =>
    hn (q.origin _ hv (by have := q.high _ hv;omega))
  obtain ⟨he,hd⟩ := q.shorter v hv hp
  exact ⟨near_restrict he (q.own _ hv hn),hd⟩

variable [Fintype B]

theorem Binary.partial_degrees (H : Binary P g vs k fixed) {U : Finset V}
    (hS : 2 ≤ (body P vs b).card) (hU : U ⊆ body P vs b) :
    ∑ v ∈ U, (g.near (body P vs b) v).card ≤ 2*U.card + 2*k := by
  let S := body P vs b
  have ha : 2 * (S \ U).card ≤
      ∑ v ∈ S \ U, (g.near (body P vs b) v).card := by
    simpa [Nat.mul_comm] using sum_le_sum (s:=S \ U)
      (fun v hv => H.core b hS v (mem_sdiff.mp hv).1)
  have hb := sum_sdiff (f:=fun v => (g.near S v).card) hU
  have hc := card_sdiff_add_card_eq_card hU
  have hd := H.total_degrees b
  dsimp [S] at *
  omega

omit [Fintype B] in
theorem Survey.prefix (q : Survey P g vs) (b : B) (n : ℕ) :
    let S := body P vs b
    let U := S.filter (fun v => q.depth v < n)
    let T := (S.filter (fun v => q.depth v ≤ n)).erase (P.entry b)
    T.card + U.card ≤ (∑ u ∈ U, (g.near S u).card) + 1 := by
  intro S U T
  have prior (v) (hv : v ∈ T) :
      q.prev v ∈ g.near S v ∧ q.depth (q.prev v)+1 = q.depth v := by
    obtain ⟨hne,hv'⟩ := mem_erase.mp hv
    obtain ⟨hu,he⟩ := mem_body.mp (mem_filter.mp hv').1
    have hh := q.adjacent hu (by rwa [he])
    rwa [he] at hh
  have mapped (v) (hv : v ∈ T) : q.prev v ∈ U := by
    obtain ⟨hp,hd⟩ := prior v hv
    have hn := (mem_filter.mp (mem_erase.mp hv).2).2
    exact mem_filter.mpr ⟨near_mem hp,by omega⟩
  have one (u) (hu : u ∈ U) :
      (group T q.prev u).card + 1 ≤ (g.near S u).card + bit (u = P.entry b) := by
    have sub : group T q.prev u ⊆ g.near S u := by
      intro v hv
      obtain ⟨hv',he⟩ := mem_filter.mp hv
      have hh := near_symm (mem_filter.mp (mem_erase.mp hv').2).1 (prior _ hv').1
      rw [he] at hh
      exact hh
    by_cases hh : u = P.entry b
    · simpa [bit,hh] using card_le_card sub
    obtain ⟨hv,he⟩ := mem_body.mp (mem_filter.mp hu).1
    have hz := q.adjacent hv (by rwa [he])
    rw [he] at hz
    have outside : q.prev u ∉ group T q.prev u := by
      intro ha
      obtain ⟨h₀,h₁⟩ := mem_filter.mp ha
      have hx := (prior _ h₀).2
      rw [h₁] at hx
      omega
    have hc := card_le_card (insert_subset hz.1 sub)
    rw [card_insert_of_notMem outside] at hc
    simpa [S,bit,hh] using hc
  have hs := sum_le_sum one
  rw [sum_add_distrib,sum_add_distrib,fibre_total T U q.prev mapped,sum_bit] at hs
  have hb : (U.filter fun u => u = P.entry b).card ≤ 1 := by
    exact card_le_one.mpr fun _ hu _ hv =>
      (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm
  simpa using hs.trans (Nat.add_le_add_left hb _)

theorem Binary.slices (H : Binary P g vs k fixed) (q : Survey P g vs)
    (b : B) (n : ℕ) :
    (slice (body P vs b) q.depth n).card ≤ 2 * (k+1) := by
  let S := body P vs b
  by_cases hs : 2 ≤ S.card
  · let U := S.filter (fun v => q.depth v < n)
    let T := S.filter (fun v => q.depth v ≤ n)
    have hut : U ⊆ T := fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.le⟩
    have he : T \ U = slice S q.depth n := by
      ext v
      simp only [T,U,slice,mem_sdiff,mem_filter]
      by_cases hv : v ∈ S <;> simp [hv];omega
    have hc := card_sdiff_add_card_eq_card hut
    rw [he] at hc
    have ht : T.card ≤ (T.erase (P.entry b)).card + 1 := by
      by_cases h : P.entry b ∈ T
      · rw [card_erase_of_mem h]
        have : 0 < T.card := card_pos.mpr ⟨_,h⟩
        omega
      · rw [erase_eq_of_notMem h];omega
    have hp : (T.erase (P.entry b)).card + U.card ≤
      (∑ u ∈ U, (g.near S u).card)+1 := q.prefix b n
    have hh : (∑ u ∈ U, (g.near S u).card) ≤ 2*U.card+2*k :=
      H.partial_degrees hs (filter_subset _ _)
    change (slice S _ _).card ≤ _
    omega
  exact le_trans (card_le_card (filter_subset _ _)) (by dsimp [S] at hs;omega)

theorem Layers.size {h : ℕ} (L : Layers S k h) : S.card ≤ localSize k h := by
  let U := fun n => S.filter (fun v => L.depth v < n)
  have count (n : ℕ) : (U n).card + (k+1) ≤ (k+1)*2^n := by
    induction n with
    | zero => simp [U]
    | succ n ih =>
      let T := (U (n+1)).filter (fun v => L.depth v ≠ 0)
      have hp (v : V) (hv : v ∈ T) : L.shorter v ∈ U n := by
        obtain ⟨hh,he⟩ := mem_filter.mp hv
        obtain ⟨hs,hn⟩ := mem_filter.mp hh
        obtain ⟨hp,hd⟩ := L.prev _ hs he
        exact mem_filter.mpr ⟨hp,by omega⟩
      have bound (v) (hv : v ∈ U n) : (group T L.shorter v).card ≤ 2 := by
        refine le_trans (card_le_card ?_) (L.binary _ (mem_filter.mp hv).1)
        intro u hu
        obtain ⟨hu',he⟩ := mem_filter.mp hu
        obtain ⟨hu'',hd⟩ := mem_filter.mp hu'
        exact mem_filter.mpr ⟨(mem_filter.mp hu'').1,hd,he⟩
      have h₀ := sum_le_sum bound
      rw [fibre_total _ _ _ hp,sum_const,nsmul_eq_mul] at h₀
      simp only [Nat.cast_id] at h₀
      have h₁ : ((U (n+1)) \ T).card ≤ k+1 := by
        refine le_trans (card_le_card ?_) L.seeds
        intro v hv
        obtain ⟨hu,he⟩ := mem_sdiff.mp hv
        exact mem_filter.mpr ⟨(mem_filter.mp hu).1,
          by_contra fun e => he (mem_filter.mpr ⟨hu,e⟩)⟩
      have h₂ := card_sdiff_add_card_eq_card (show T ⊆ U (n+1) from filter_subset _ _)
      rw [pow_succ,← mul_assoc]
      omega
  have eh : U h = S := filter_true_of_mem L.limit
  have hh := count h
  rw [eh] at hh
  unfold localSize
  rw [Nat.mul_sub,mul_one]
  omega

end
end BlockParsimony
