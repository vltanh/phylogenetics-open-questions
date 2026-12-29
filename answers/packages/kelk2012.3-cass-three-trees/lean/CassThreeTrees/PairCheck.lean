module

public import CassThreeTrees.Cases

@[expose] public section
namespace CassThreeTrees

section

open Finset

theorem fold_bit {α : Type} (f : α → Nat) (xs : List α) (z c : Nat) :
    (xs.foldl (fun m a => m ||| f a) z).testBit c = true ↔
    z.testBit c = true ∨ ∃ a ∈ xs, (f a).testBit c = true := by
  induction xs generalizing z with
  | nil => simp
  | cons a xs ih =>
    rw [List.foldl_cons,ih,Nat.testBit_or,Bool.or_eq_true,or_assoc]
    simp

theorem marks_bit (xs : List Nat) (c : Nat) : (marks xs).testBit c = true ↔ c ∈ xs := by
  rw [marks,fold_bit mark]
  simp [mark,Nat.shiftLeft_eq,Nat.testBit_two_pow]

theorem mask_bit (p : Profile) (c : Nat) :
    (maskOf p).testBit c = true ↔ ∃ r ∈ p.rows, ∃ e ∈ r, e.clade = c := by
  rw [maskOf,fold_bit rowMask]
  simp [rowMask,marks_bit]

theorem carry_or (p i z x : Nat) : carry p i z x ||| x = z ||| x := by
  unfold carry
  split <;> simp [Nat.or_assoc,Nat.or_self]

theorem lower_contains {r : Row} {i : Nat} (hi : i < r.length) (path x : Nat) :
    carry path i r[i]!.clade x ∈ r.mapIdx (fun j e => carry path j e.clade x) :=
  List.mem_mapIdx.mpr ⟨i,hi,by rw [getElem!_pos r i hi]⟩

theorem lower_map (r : Row) (f : Nat → Position → Position)
    (path x : Nat) (h : ∀ i e, (f i e).clade = carry path i e.clade x) :
    (r.mapIdx f).map Position.clade = r.mapIdx fun j e => carry path j e.clade x := by
  apply List.ext_getElem
  · simp
  intro j hu hv
  rw [List.getElem_map,List.getElem_mapIdx,List.getElem_mapIdx,h]

theorem row_consistency (r : Row) (x i j : Nat) (side : Bool)
    (hi : i < r.length) (hj : j < r.length) :
    rowMask (attachRow x i j side r) = insertMask x (if side then j else i) r := by
  apply Nat.eq_of_testBit_eq
  intro c
  apply Bool.eq_iff_iff.mpr
  unfold rowMask insertMask attachRow
  dsimp only
  rw [marks_bit,marks_bit,List.map_append,lower_map _ _ (if side then r[j]!.path else r[i]!.path)
    x (by intro k e; rfl)]
  cases side
  · have mem := lower_contains (r := r) hj r[i]!.path x
    simp only [Bool.false_eq_true,↓reduceIte,List.mem_append,List.map_cons,List.map_nil,
      List.mem_cons,List.not_mem_nil,or_false,Nat.or_zero]
    rw [show (if i == j then x else x) = x by simp,carry_or]
    grind
  · by_cases he : i = j
    · subst j
      simp only [↓reduceIte,List.mem_append,List.map_cons,List.map_nil,
        List.mem_cons,List.not_mem_nil,or_false,beq_self_eq_true,carry_or]
      grind
    · have mem := lower_contains (r := r) hi r[j]!.path x
      simp only [↓reduceIte,List.mem_append,List.map_cons,List.map_nil,
        List.mem_cons,List.not_mem_nil,or_false,beq_iff_eq,he,Nat.or_zero,carry_or]
      grind

theorem pair_mask (p : Profile) (x i j : Nat)
    (rows : ∀ r ∈ p.rows, r.length = p.tags.length)
    (hi : i < p.tags.length) (hj : j < p.tags.length) :
    maskOf (attach p x i j) = profileAt p x i ||| profileAt p x j := by
  apply Nat.eq_of_testBit_eq
  intro c
  apply Bool.eq_iff_iff.mpr
  simp only [maskOf,attach,profileAt,fold_bit,Nat.testBit_or,Nat.zero_testBit,
    Bool.false_eq_true,false_or,Bool.or_eq_true]
  constructor
  · rintro ⟨t,h,ht⟩
    obtain ⟨r,hr,hs⟩ := List.mem_flatMap.mp h
    have len := rows _ hr
    rcases List.mem_cons.mp hs with rfl|hs
    · rw [row_consistency r _ _ _ _ (by omega) (by omega)] at ht
      exact .inl ⟨_,hr,ht⟩
    · obtain rfl := List.mem_singleton.mp hs
      rw [row_consistency r _ _ _ _ (by omega) (by omega)] at ht
      exact .inr ⟨_,hr,ht⟩
  · rintro (⟨r,hr,ht⟩|⟨r,hr,ht⟩)
    · have len := rows _ hr
      refine ⟨attachRow x i j false r,List.mem_flatMap.mpr ⟨r,hr,by simp⟩,?_⟩
      rw [row_consistency r _ _ _ _ (by omega) (by omega)]
      exact ht
    · have len := rows _ hr
      refine ⟨attachRow x i j true r,List.mem_flatMap.mpr ⟨r,hr,by simp⟩,?_⟩
      rw [row_consistency r _ _ _ _ (by omega) (by omega)]
      exact ht

theorem allowed_rows (p : Profile) (x : Cluster) (need : List Cluster) (i j : Nat)
    (rows : ∀ r ∈ p.rows, r.length = p.tags.length) :
    (i,j) ∈ allowed p x (marks need) ↔ i ≤ j ∧ j < p.tags.length ∧
      ∀ c ∈ need, ∃ r ∈ (attach p x i j).rows, ∃ e ∈ r, e.clade = c := by
  rw [allowed_iff]
  refine and_congr_right fun h => and_congr_right fun hj => ?_
  rw [coversPair, ← pair_mask p x i j rows (lt_of_le_of_lt h hj) hj,
    below, beq_iff_eq]
  constructor
  · intro he c hc
    apply (mask_bit _ _).mp
    have ht := congrArg (fun m : Nat => m.testBit c) he
    have hmem : (marks need).testBit c = true := (marks_bit need c).mpr hc
    simpa only [Nat.testBit_and,hmem,Bool.true_and] using ht
  · intro hall
    apply Nat.eq_of_testBit_eq
    intro c
    rw [Nat.testBit_and]
    cases h : (marks need).testBit c
    · rfl
    · rw [(mask_bit _ _).mpr (hall c ((marks_bit need c).mp h))]
      rfl

end

end CassThreeTrees
