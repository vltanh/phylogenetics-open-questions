module

public import GallConsensus.SliceDefs
public import GallConsensus.Decomposition

@[expose] public noncomputable section

namespace GallConsensus

open Finset

variable {m : ℕ}

def position (s : Slice m) (a : Fin m) :=
  repairRank s.width (s.anchor (s.block a)) (s.port a)

def key (s : Slice m) (a : Fin m) := toLex (position s a,a)

def earlier (s : Slice m) (a : Fin m) :=
  univ.filter (fun b => key s b < key s a)

lemma earlier_lt (s : Slice m) {a b : Fin m} (h : key s a < key s b) :
    (earlier s a).card < (earlier s b).card := by
  apply card_lt_card
  constructor
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _,lt_trans (mem_filter.mp hx).2 h⟩
  · intro hs
    exact (lt_irrefl _) (mem_filter.mp (hs (mem_filter.mpr ⟨mem_univ a,h⟩))).2

def linearize (s : Slice m) : Ranking m where
  rank a := ⟨(earlier s a).card, by
    refine lt_of_lt_of_eq (b := (univ : Finset (Fin m)).card) ?_ (by simp)
    exact card_lt_card ⟨subset_univ _,fun h =>
      (lt_irrefl _) (mem_filter.mp (h (mem_univ a))).2⟩⟩
  injective := by
    intro a b h
    have he : (earlier s a).card = (earlier s b).card := congrArg Fin.val h
    rcases lt_trichotomy (key s a) (key s b) with ha|ha|ha
    · exact ((earlier_lt s ha).ne he).elim
    · exact congrArg Prod.snd (toLex_inj.mp ha)
    exact ((earlier_lt s ha).ne he.symm).elim

lemma position_lt {s : Slice m} {a b : Fin m} (h : position s a < position s b) :
    (linearize s).rank a < (linearize s).rank b :=
  earlier_lt s (a := a) (b := b) (Prod.Lex.lt_iff.mpr (Or.inl h))

lemma pair_preserve (s : Slice m) (a b : Fin m) (r : Ranking m) :
    loss (pairCode (linearize s) a b) (pairCode r a b) ≤
      loss (sliceCode s a b) (pairCode r a b) := by
  rw [sliceCode]
  dsimp only
  split
  · rename_i h
    obtain ⟨he,_,ha,hb,hd⟩ := h
    have hne : position s a ≠ position s b := by
      unfold position
      rw [← he]
      exact fun hh => hd (repairRank_injective _ _ _ _ (s.boundAnchor _) (s.bound _) (s.bound _)
        ha hb hh)
    have hc : pairCode (linearize s) a b =
        if position s a < position s b then 1 else 2 := by
      unfold pairCode
      rcases lt_or_gt_of_ne hne with hl|hl
      · simp [hl, position_lt hl]
      simp [not_lt.mpr hl.le, not_lt.mpr (position_lt hl).le]
    rw [hc]
    unfold position
    rw [← he]
    exact repair_pair_loss _ _ _ _ (r.rank a).val (r.rank b).val
      (s.boundAnchor _) (s.bound _) (s.bound _) ha hb hd
  refine (loss_le_one _ _).trans_eq ?_
  unfold pairCode loss
  split <;> decide

theorem slice_ranking {m : ℕ} (s : Slice m) :
    ∃ t : Ranking m, ∀ profile : List (Ranking m),
      kendallScore t profile ≤ sliceScore s profile := by
  refine ⟨linearize s, fun profile => ?_⟩
  induction profile with
  | nil => simp [kendallScore,sliceScore]
  | cons r rs ih =>
    simp only [kendallScore,sliceScore,List.map_cons,List.sum_cons] at ih ⊢
    exact Nat.add_le_add (sum_le_sum (fun p _ => pair_preserve s p.1 p.2 r)) ih

theorem slice_threshold {m : ℕ} (profile : List (Ranking m)) (B : ℕ)
    (s : Fin (cloneSize m profile.length) → Fin (cloneSize m profile.length) → Slice m)
    (h : sliceSum s profile ≤
      cloneSize m profile.length * cloneSize m profile.length * B +
      residualCap m profile.length (cloneSize m profile.length)) :
    ∃ r : Ranking m, kendallScore r profile ≤ B := by
  by_contra hbad
  have h₁ (i j) : B+1 ≤ sliceScore (s i j) profile := by
    obtain ⟨t,ht⟩ := slice_ranking (s i j)
    exact le_trans (Nat.succ_le_of_lt (lt_of_not_ge (fun he => hbad ⟨t,he⟩))) (ht profile)
  have hx := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => h₁ i j
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hx
  unfold sliceSum at h
  have hu := hx.trans h
  have := residualCap_lt_square m profile.length
  nlinarith

theorem general_threshold {m : ℕ} (profile : List (Ranking m)) (B : ℕ)
    (D : Set ℕ)
    (upper : ∀ g : Gall m, rawScore (cloneSize m profile.length) g profile ∈ D)
    (lower : ∀ d ∈ D, ∃ s : Fin (cloneSize m profile.length) →
        Fin (cloneSize m profile.length) → Slice m, sliceSum s profile ≤ d) :
    (∃ d ∈ D, d ≤ cloneSize m profile.length * cloneSize m profile.length * B +
      residualCap m profile.length (cloneSize m profile.length)) ↔
    ∃ r : Ranking m, kendallScore r profile ≤ B := by
  constructor
  · rintro ⟨d,hd,h⟩
    obtain ⟨s,hs⟩ := lower d hd
    exact slice_threshold profile B s (hs.trans h)
  intro h
  obtain ⟨g,hg⟩ := (taxon_quartet_reduction profile B).mpr h
  exact ⟨_,upper g,hg⟩

end GallConsensus
