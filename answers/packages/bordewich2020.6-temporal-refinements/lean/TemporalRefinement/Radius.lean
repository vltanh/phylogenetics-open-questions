module

public import TemporalRefinement.Bounds
public import TemporalRefinement.Locality

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace TemporalRefinement

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}


variable {U : Finset Row} {A : Finset ℕ} {d : ℕ}

theorem Traced.attach (h : Traced P U A) (hu : u ∈ U) (hy : y ∈ P.taxa) :
    ∃ a ∈ A, attached u a y := by
  let S := (insert P.taxa u).filter fun C => y ∈ C
  have hh : S.Nonempty := ⟨_,mem_filter.mpr ⟨mem_insert_self _ _,hy⟩⟩
  obtain ⟨B,hB,hmin⟩ := exists_min_image S Finset.card hh
  obtain ⟨hB',hyB⟩ := mem_filter.mp hB
  obtain ⟨a,ha,haA⟩ := (h.2 _ hu).2 B hB'
  refine ⟨a,haA,?_⟩
  intro C hc hyc
  have hc' : C ∈ insert P.taxa u := mem_insert_of_mem hc
  rcases laminar_top (h.2 _ hu).1 hB' hc' with hd | hd | hd
  · exact (disjoint_left.mp hd hyB hyc).elim
  · exact hd ha
  exact (eq_of_subset_of_card_le hd (hmin C (mem_filter.mpr ⟨hc',hyc⟩))).symm ▸ ha

theorem Traced.mates_bound (h : Traced P U A) (hU : U.card ≤ 2^k)
    (hA : A.card ≤ 3*k) (hw : Width P d) (x : ℕ) :
    (mates P x).card ≤ reachBound k d := by
  let pieces (u : Row) (a : ℕ) := P.taxa.filter fun y =>
    attached u a y ∧ ∃ t ∈ P.rows, t ⊆ u ∧ sib t x y
  have hbound (u : Row) (hu : u ∈ U) (a : ℕ) : (pieces u a).card ≤ 2*d := by
    apply class_bound (a := a) (x := x) (h.2 u hu).1 hw
    · exact fun _ hy => (mem_filter.mp hy).2.1
    exact fun _ hy => ⟨(mem_filter.mp hy).1,(mem_filter.mp hy).2.2⟩
  have hsub : mates P x ⊆ U.biUnion (fun u => A.biUnion (pieces u)) := by
    intro y hy
    obtain ⟨⟨_,hyp⟩,t,ht,hxy⟩ := mem_mates.mp hy
    obtain ⟨u,hu,htu⟩ := h.1 t ht
    obtain ⟨a,ha,hy⟩ := h.attach hu hyp
    exact mem_biUnion.mpr ⟨u,hu,mem_biUnion.mpr ⟨a,ha,mem_filter.mpr
      ⟨hyp,hy,t,ht,htu,hxy⟩⟩⟩
  refine (card_le_card hsub).trans ((card_biUnion_le_card_mul _ _ (A.card*(2*d)) ?_).trans
    (Nat.mul_le_mul hU (Nat.mul_le_mul_right _ hA)))
  exact fun u hu => card_biUnion_le_card_mul _ _ _ (fun a _ => hbound u hu a)

theorem Traced.small_bound (h : Traced P U A) (hU : U.card ≤ 2^k)
    (hA : A.card ≤ 3*k) : (small P k).card ≤ 2^k*(3*k*(k+1)) := by
  let parts (u : Row) (a : ℕ) := u.filter fun C => a ∈ C ∧ C.card ≤ k+1
  let piece (u : Row) (a : ℕ) := (parts u a).biUnion id
  have hbound (u : Row) (hu : u ∈ U) (a : ℕ) : (piece u a).card ≤ k+1 := by
    rcases (parts u a).eq_empty_or_nonempty with he | he
    · simp [piece,he]
    obtain ⟨B,hB,hmax⟩ := exists_max_image (parts u a) Finset.card he
    obtain ⟨hb,ha,hk⟩ := mem_filter.mp hB
    refine (card_le_card ?_).trans hk
    intro x hx
    obtain ⟨C,hC,hxc⟩ := mem_biUnion.mp hx
    obtain ⟨hc,hac,_⟩ := mem_filter.mp hC
    rcases (h.2 _ hu).1.2 C hc B hb with hh | hh | hh
    · exact (disjoint_left.mp hh hac ha).elim
    · exact hh hxc
    exact (eq_of_subset_of_card_le hh (hmax C hC)).symm ▸ hxc
  have hsub : small P k ⊆ U.biUnion (fun u => A.biUnion (piece u)) := by
    intro x hx
    obtain ⟨t,ht,C,hc,hk,hx⟩ := mem_small.mp hx
    obtain ⟨u,hu,htu⟩ := h.1 t ht
    obtain ⟨a,hac,ha⟩ := (h.2 _ hu).2 C (mem_insert_of_mem (htu hc))
    exact mem_biUnion.mpr ⟨u,hu,mem_biUnion.mpr ⟨a,ha,mem_biUnion.mpr
      ⟨C,mem_filter.mpr ⟨htu hc,hac,hk⟩,hx⟩⟩⟩
  refine (card_le_card hsub).trans ((card_biUnion_le_card_mul _ _ (A.card*(k+1)) ?_).trans
    (Nat.mul_le_mul hU (Nat.mul_le_mul_right _ hA)))
  exact fun u hu => card_biUnion_le_card_mul _ _ _ (fun a _ => hbound u hu a)

theorem grow_at_most {s b : ℕ} (h : A.card ≤ s) (hg : ∀ x, (mates P x).card ≤ b) (i : ℕ) :
    (expand P A i).card ≤ s * (1+b)^i := by
  induction i with
  | zero => simpa only [expand,pow_zero,mul_one] using h
  | succ i ih =>
    let Y := expand P A i
    have hle : (Y.biUnion (mates P)).card ≤ Y.card * b :=
      card_biUnion_le_card_mul _ _ _ (fun x _ => hg x)
    rw [pow_succ,← Nat.mul_assoc,expand]
    refine (card_union_le _ _).trans ((Nat.add_le_add (le_refl _) hle).trans ?_)
    rw [show Y.card + Y.card*b = Y.card * (1+b) by rw [mul_add,mul_one]]
    exact Nat.mul_le_mul_right _ ih

theorem mem_branches : (x,D) ∈ branches m P k ↔ x ∈ candidates P k ∧
    D ⊆ mates P x ∧ Move m P x D ∧ D.card - 1 ≤ k := by
  simp [branches,and_assoc]

theorem branching_bound (hp : good P) (hr : Reduced P) (hn : 2 ≤ P.taxa.card)
    (hf : Feasible m P k) (hs : Plays m P k) (hw : Width P d) :
    (branches m P k).card ≤ branching k d := by
  obtain ⟨U,A,h,hU,hA⟩ := trace_groups hp hr hn hf hs
  have hm := h.mates_bound hU hA hw
  have hc : (candidates P k).card ≤ candidateBound k d :=
    grow_at_most (h.small_bound hU hA) hm k
  unfold branches
  refine card_filter_le _ _ |>.trans ((card_biUnion_le_card_mul _ _
    (2^reachBound k d) ?_).trans (Nat.mul_le_mul_right _ hc))
  intro x _
  apply card_image_le.trans
  rw [card_powerset]
  exact Nat.pow_le_pow_right (by decide) (hm x)

theorem branch_exists (hp : good P) (hr : Reduced P) (hn : 2 ≤ P.taxa.card)
    (hs : Plays m P k) : ∃ a ∈ branches m P k,
    Plays m (restrict P a.1) (k - (a.2.card - 1)) := by
  obtain ⟨x,hx,D,hD,hm,j,hj,hb⟩ := first_local hp hr hs hn
  refine ⟨(x,D),mem_branches.mpr ⟨hx,hD,hm,by omega⟩,hj.weaken ?_⟩
  dsimp only
  omega

end TemporalRefinement
