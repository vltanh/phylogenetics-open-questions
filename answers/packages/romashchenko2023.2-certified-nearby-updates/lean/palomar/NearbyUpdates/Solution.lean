import Mathlib

set_option autoImplicit false

open scoped NNRat

namespace NearbyUpdatesChallenge

abbrev Weight := ℚ≥0
abbrev Word := List ℕ
abbrev Matrix := ℕ → ℕ → Weight
abbrev Cut := Word × ℕ

inductive Mode where
  | all | common | born
  deriving DecidableEq

def words (sigma : ℕ) : ℕ → Finset Word
  | 0 => {[]}
  | h+1 => (Finset.range sigma).biUnion fun a =>
      (words sigma h).image (List.cons a)

def score (P : Matrix) (j : ℕ) : Word → Weight
  | [] => 1
  | a :: w => P j a * score P (j+1) w

def next (mode : Mode) (p : Weight) : Mode :=
  match mode with
  | .all => .all
  | .common => .common
  | .born => if p = 0 then .all else .born

def letterWeight (mode : Mode) (p q : Weight) : Weight :=
  match mode with
  | .common => if p = 0 then 0 else q
  | _ => q

def terminal : Mode → Weight
  | .born => 0
  | _ => 1

def pathScore (P Q : Matrix) (j : ℕ) (mode : Mode) : Word → Weight
  | [] => terminal mode
  | a :: w => letterWeight mode (P j a) (Q j a) *
      pathScore P Q (j+1) (next mode (P j a)) w

def qualifies (mode : Mode) (p : Weight) : Prop :=
  match mode with
  | .all => True
  | .common => p ≠ 0
  | .born => p = 0

def semantic (mode : Mode) (p q : Weight) : Weight :=
  match mode with
  | .all => q
  | .common => if p = 0 then 0 else q
  | .born => if p = 0 then q else 0

/-- Three values per suffix; a tabulation computes all modes together. -/
def bound (P Q : Matrix) (sigma : ℕ) : ℕ → ℕ → Mode → Weight
  | _, 0, mode => terminal mode
  | j, h+1, mode =>
      let rest := bound P Q sigma (j+1) h
      (Finset.range sigma).sup fun a =>
        letterWeight mode (P j a) (Q j a) * rest (next mode (P j a))

/-- Exact branch-and-bound; no supplied correctness oracle or cache. -/
def enumerate (P Q : Matrix) (sigma : ℕ) (eps : Weight) :
    ℕ → ℕ → Weight → Mode → Finset Word
  | j, 0, c, mode =>
      if c * bound P Q sigma j 0 mode ≤ eps then ∅ else {[]}
  | j, h+1, c, mode =>
      if c * bound P Q sigma j (h+1) mode ≤ eps then ∅ else
      (Finset.range sigma).biUnion fun a =>
        (enumerate P Q sigma eps (j+1) h
          (c * letterWeight mode (P j a) (Q j a)) (next mode (P j a))).image
          (List.cons a)

def visits (P Q : Matrix) (sigma : ℕ) (eps : Weight) :
    ℕ → ℕ → Weight → Mode → ℕ
  | j, 0, c, mode => 1
  | j, h+1, c, mode =>
      if c * bound P Q sigma j (h+1) mode ≤ eps then 1 else
      1 + ∑ a ∈ Finset.range sigma,
        visits P Q sigma eps (j+1) h
          (c * letterWeight mode (P j a) (Q j a)) (next mode (P j a))

def prependCut (a : ℕ) (b : Cut) : Cut := (a :: b.1, b.2)

/-- The rejected leaves retained during the original enumeration. -/
def frontier (P : Matrix) (sigma : ℕ) (eps : Weight) :
    ℕ → ℕ → Weight → Finset Cut
  | j, 0, c =>
      if c * bound P P sigma j 0 .all ≤ eps then {([],0)} else ∅
  | j, h+1, c =>
      if c * bound P P sigma j (h+1) .all ≤ eps then {([],h+1)} else
      (Finset.range sigma).biUnion fun a =>
        (frontier P sigma eps (j+1) h (c * P j a)).image (prependCut a)

def cutWords (sigma : ℕ) (b : Cut) : Finset Word :=
  (words sigma b.2).image fun w => b.1 ++ w

def cutBound (P : Matrix) (sigma j : ℕ) (b : Cut) : Weight :=
  score P j b.1 * bound P P sigma (j+b.1.length) b.2 .all

def ratioColumn (P Q : Matrix) (sigma j : ℕ) : Weight :=
  ((Finset.range sigma).filter fun a => P j a ≠ 0).sup fun a => Q j a / P j a

def ratioProduct (P Q : Matrix) (sigma : ℕ) : ℕ → ℕ → Weight
  | _, 0 => 1
  | j, h+1 => ratioColumn P Q sigma j * ratioProduct P Q sigma (j+1) h

def risky (P Q : Matrix) (sigma : ℕ) (eps : Weight) (j h : ℕ) : Finset Cut :=
  (frontier P sigma eps j h 1).filter fun b =>
    eps < ratioProduct P Q sigma j h * cutBound P sigma j b

def commonEntries (P Q : Matrix) (sigma : ℕ) (eps : Weight) (j h : ℕ) : Finset Word :=
  (risky P Q sigma eps j h).biUnion fun b =>
    (enumerate P Q sigma eps (j+b.1.length) b.2 (score Q j b.1) .common).image
      fun w => b.1 ++ w

def update (P Q : Matrix) (sigma : ℕ) (eps : Weight) (j h : ℕ) : Finset Word :=
  ((enumerate P P sigma eps j h 1 .all).filter fun w => eps < score Q j w) ∪
    commonEntries P Q sigma eps j h ∪ enumerate P Q sigma eps j h 1 .born

def changeFactor (P Q : Matrix) (changed : Finset ℕ) (j : ℕ) : Word → Weight
  | [] => 1
  | a :: w => (if j ∈ changed then Q j a / P j a else 1) *
      changeFactor P Q changed (j+1) w

def prefixClosure (S : Finset Word) : Finset Word :=
  S.biUnion fun w => (Finset.range (w.length+1)).image fun d => w.take d

def mergedScore (P : Matrix) (starts : Finset ℕ) (w : Word) : Weight :=
  starts.sup fun j => score P j w

def half : Weight := 1 / 2

def uniform : Matrix := fun _ a => if a < 2 then half else 0

def perturbed (delta : Weight) : Matrix := fun i a =>
  if i = 0 then
    if a = 0 then half+delta else if a = 1 then half-delta else 0
  else uniform i a

theorem lt_finset_sup {α : Type*} (s : Finset α) (f : α → Weight) (t : Weight) :
    t < s.sup f ↔ ∃ a ∈ s, t < f a := by
  simp only [← not_le, Finset.sup_le_iff, not_forall, exists_prop]

theorem mul_finset_sup {α : Type*} (s : Finset α) (f : α → Weight) (c : Weight) :
    c * s.sup f = s.sup (fun a => c * f a) := by
  exact Finset.apply_sup_eq_sup_comp_of_linearOrder (fun x : Weight => c*x)
    (fun _ _ h => mul_le_mul_of_nonneg_left h (show 0 ≤ c from zero_le)) (by simp)

theorem mem_words_succ (sigma h a : ℕ) (w : Word) :
    a :: w ∈ words sigma (h+1) ↔ a < sigma ∧ w ∈ words sigma h := by
  simp [words]

theorem words_length (sigma h : ℕ) (w : Word) (hw : w ∈ words sigma h) :
    w.length = h := by
  induction h generalizing w with
  | zero => simpa [words] using hw
  | succ h ih =>
      simp only [words,Finset.mem_biUnion,Finset.mem_range,Finset.mem_image] at hw
      obtain ⟨a,ha,u,hu,rfl⟩ := hw
      simp [ih u hu]

theorem cons_union_card (sigma : ℕ) (sets : ℕ → Finset Word) :
    ((Finset.range sigma).biUnion fun a => (sets a).image (List.cons a)).card =
      ∑ a ∈ Finset.range sigma, (sets a).card := by
  rw [Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro a ha
    exact Finset.card_image_of_injective _ (by intro x y h; exact (List.cons.inj h).2)
  · intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro w hw1 hw2
    obtain ⟨u,hu,heu⟩ := Finset.mem_image.mp hw1
    obtain ⟨v,hv,hev⟩ := Finset.mem_image.mp hw2
    exact hab (List.cons.inj (heu.trans hev.symm)).1

theorem words_card (sigma h : ℕ) : (words sigma h).card = sigma^h := by
  induction h with
  | zero => simp [words]
  | succ h ih =>
      rw [words,cons_union_card]
      simp [ih,pow_succ,Nat.mul_comm]

theorem score_append (P : Matrix) (j : ℕ) (u v : Word) :
    score P j (u++v) = score P j u * score P (j+u.length) v := by
  induction u generalizing j with
  | nil => simp [score]
  | cons a u ih =>
      simp [score,ih,mul_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem path_semantic (P Q : Matrix) (j : ℕ) (mode : Mode) (w : Word) :
    pathScore P Q j mode w = semantic mode (score P j w) (score Q j w) := by
  induction w generalizing j mode with
  | nil => cases mode <;> simp [pathScore,score,terminal,semantic]
  | cons a w ih =>
      cases mode <;>
        by_cases hp : P j a = 0 <;>
        by_cases ht : score P (j+1) w = 0 <;>
        simp [pathScore,ih,score,letterWeight,next,semantic,hp,ht,mul_eq_zero]

theorem path_threshold (P Q : Matrix) (j : ℕ) (mode : Mode) (w : Word)
    (eps c : Weight) :
    eps < c * pathScore P Q j mode w ↔
      qualifies mode (score P j w) ∧ eps < c * score Q j w := by
  rw [path_semantic]
  cases mode <;> by_cases hp : score P j w = 0 <;>
    simp [semantic,qualifies,hp]

theorem bound_exact (P Q : Matrix) (sigma j h : ℕ) (mode : Mode) (eps c : Weight) :
    eps < c * bound P Q sigma j h mode ↔
      ∃ w ∈ words sigma h, eps < c * pathScore P Q j mode w := by
  induction h generalizing j mode c with
  | zero => simp [bound,words,pathScore]
  | succ h ih =>
      rw [bound,mul_finset_sup,lt_finset_sup]
      simp only [words,Finset.mem_biUnion,Finset.mem_image]
      constructor
      · rintro ⟨a,ha,hlt⟩
        have hlt' : eps < (c * letterWeight mode (P j a) (Q j a)) *
            bound P Q sigma (j+1) h (next mode (P j a)) := by
          simpa [mul_assoc] using hlt
        obtain ⟨w,hw,hs⟩ := (ih (j+1) (next mode (P j a))
          (c*letterWeight mode (P j a) (Q j a))).mp hlt'
        exact ⟨a::w,⟨a,ha,w,hw,rfl⟩,by simpa [pathScore,mul_assoc] using hs⟩
      · rintro ⟨w,⟨a,ha,u,hu,rfl⟩,hs⟩
        refine ⟨a,ha,?_⟩
        have hlt := (ih (j+1) (next mode (P j a))
          (c*letterWeight mode (P j a) (Q j a))).mpr
          ⟨u,hu,by simpa [pathScore,mul_assoc] using hs⟩
        simpa [mul_assoc] using hlt

theorem path_le_bound (P Q : Matrix) (sigma j h : ℕ) (mode : Mode)
    (w : Word) (hw : w ∈ words sigma h) :
    pathScore P Q j mode w ≤ bound P Q sigma j h mode := by
  by_contra hn
  have hp : bound P Q sigma j h mode < pathScore P Q j mode w := lt_of_not_ge hn
  have hh := (bound_exact P Q sigma j h mode (bound P Q sigma j h mode) 1).mpr
    ⟨w,hw,by simpa using hp⟩
  simpa using hh

theorem enumerate_exact (P Q : Matrix) (sigma j h : ℕ) (mode : Mode)
    (eps c : Weight) (w : Word) :
    w ∈ enumerate P Q sigma eps j h c mode ↔
      w ∈ words sigma h ∧ eps < c * pathScore P Q j mode w := by
  induction h generalizing j mode c w with
  | zero =>
      by_cases hc : c * bound P Q sigma j 0 mode ≤ eps
      · simp only [enumerate,if_pos hc,Finset.notMem_empty,false_iff,not_and]
        intro hw
        have he : w = [] := by simpa [words] using hw
        subst w
        simpa [bound,pathScore] using (not_lt_of_ge hc)
      · rw [enumerate, ite_eq_right hc]
        cases w with
        | nil => simpa [words, pathScore, bound] using lt_of_not_ge hc
        | cons a w => simp [words]
  | succ h ih =>
      by_cases hc : c * bound P Q sigma j (h+1) mode ≤ eps
      · rw [enumerate,if_pos hc]
        simp only [Finset.notMem_empty,false_iff,not_and]
        intro hw hs
        have hb := mul_le_mul_of_nonneg_left (path_le_bound P Q sigma j (h+1) mode w hw)
          (show 0 ≤ c from zero_le)
        exact (not_lt_of_ge (hb.trans hc)) hs
      · rw [enumerate,if_neg hc]
        simp only [Finset.mem_biUnion,Finset.mem_range,Finset.mem_image]
        constructor
        · rintro ⟨a,ha,u,hu,rfl⟩
          obtain ⟨hu',hs⟩ := (ih (j+1) (next mode (P j a))
            (c*letterWeight mode (P j a) (Q j a)) u).mp hu
          exact ⟨(mem_words_succ sigma h a u).mpr ⟨ha,hu'⟩,
            by simpa [pathScore,mul_assoc] using hs⟩
        · rintro ⟨hw,hs⟩
          simp only [words,Finset.mem_biUnion,Finset.mem_range,Finset.mem_image] at hw
          obtain ⟨a,ha,u,hu,rfl⟩ := hw
          exact ⟨a,ha,u,(ih (j+1) (next mode (P j a))
            (c*letterWeight mode (P j a) (Q j a)) u).mpr
            ⟨hu,by simpa [pathScore,mul_assoc] using hs⟩,rfl⟩

theorem enumerate_probability (P Q : Matrix) (sigma j h : ℕ) (mode : Mode)
    (eps c : Weight) (w : Word) :
    w ∈ enumerate P Q sigma eps j h c mode ↔
      w ∈ words sigma h ∧ qualifies mode (score P j w) ∧ eps < c * score Q j w := by
  rw [enumerate_exact,path_threshold]

theorem enumerate_nonempty (P Q : Matrix) (sigma j h : ℕ) (mode : Mode)
    (eps c : Weight) (hlive : eps < c * bound P Q sigma j h mode) :
    (enumerate P Q sigma eps j h c mode).Nonempty := by
  obtain ⟨w,hw,hs⟩ := (bound_exact P Q sigma j h mode eps c).mp hlive
  exact ⟨w,(enumerate_exact P Q sigma j h mode eps c w).mpr ⟨hw,hs⟩⟩

theorem search_probe_bound (P Q : Matrix) (sigma j h : ℕ) (mode : Mode)
    (eps c : Weight) :
    visits P Q sigma eps j h c mode ≤
      1 + sigma * h * (enumerate P Q sigma eps j h c mode).card := by
  induction h generalizing j mode c with
  | zero => simp [visits]
  | succ h ih =>
      by_cases hc : c * bound P Q sigma j (h+1) mode ≤ eps
      · simp [visits,hc]
      · let sets := fun a => enumerate P Q sigma eps (j+1) h
          (c*letterWeight mode (P j a) (Q j a)) (next mode (P j a))
        have hcard : (enumerate P Q sigma eps j (h+1) c mode).card =
            ∑ a ∈ Finset.range sigma, (sets a).card := by
          rw [enumerate,if_neg hc,cons_union_card]
        have hsum := Finset.sum_le_sum (s := Finset.range sigma) (fun a ha =>
          ih (j+1) (next mode (P j a)) (c*letterWeight mode (P j a) (Q j a)))
        have hsum' : (∑ a ∈ Finset.range sigma,
            visits P Q sigma eps (j+1) h
              (c*letterWeight mode (P j a) (Q j a)) (next mode (P j a))) ≤
            sigma + sigma*h*(enumerate P Q sigma eps j (h+1) c mode).card := by
          simpa [sets,Finset.sum_add_distrib,← Finset.mul_sum,← hcard] using hsum
        have hpos := Finset.card_pos.mpr
          (enumerate_nonempty P Q sigma j (h+1) mode eps c (lt_of_not_ge hc))
        have hm : sigma ≤ sigma * (enumerate P Q sigma eps j (h+1) c mode).card := by
          simpa using Nat.mul_le_mul_left sigma hpos
        rw [visits,if_neg hc]
        nlinarith

theorem score_le_bound (P : Matrix) (sigma j h : ℕ) (w : Word)
    (hw : w ∈ words sigma h) : score P j w ≤ bound P P sigma j h .all := by
  simpa [path_semantic,semantic] using path_le_bound P P sigma j h .all w hw

theorem cut_score_le (P : Matrix) (sigma j : ℕ) (b : Cut) (w : Word)
    (hw : w ∈ cutWords sigma b) : score P j w ≤ cutBound P sigma j b := by
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
  rw [score_append]
  exact mul_le_mul_of_nonneg_left (score_le_bound P sigma (j+b.1.length) b.2 v hv) zero_le

/-- The retained cuts partition the rejected complement, rather than assuming it. -/
theorem frontier_partition (P : Matrix) (sigma j h : ℕ) (eps c : Weight) (w : Word) :
    (∃ b ∈ frontier P sigma eps j h c, w ∈ cutWords sigma b) ↔
      w ∈ words sigma h ∧ c * score P j w ≤ eps := by
  induction h generalizing j c w with
  | zero =>
      cases w <;> by_cases hc : c ≤ eps <;> simp [frontier, bound, terminal, hc, cutWords, words, score]
  | succ h ih =>
      by_cases hc : c * bound P P sigma j (h+1) .all ≤ eps
      · rw [frontier,if_pos hc]
        constructor
        · rintro ⟨b,hb,hw⟩
          have hb' : b = ([],h+1) := Finset.mem_singleton.mp hb
          subst b
          have hw' : w ∈ words sigma (h+1) := by simpa [cutWords] using hw
          exact ⟨hw',(mul_le_mul_of_nonneg_left (score_le_bound P sigma j (h+1) w hw')
            (show 0 ≤ c from zero_le)).trans hc⟩
        · rintro ⟨hw,hs⟩
          exact ⟨([],h+1),Finset.mem_singleton_self _,by simpa [cutWords] using hw⟩
      · rw [frontier,if_neg hc]
        constructor
        · rintro ⟨b,hb,hw⟩
          obtain ⟨a,ha,b',hb',rfl⟩ := by
            simpa only [Finset.mem_biUnion,Finset.mem_range,Finset.mem_image] using hb
          obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
          have hchild := (ih (j+1) (c*P j a) (b'.1++v)).mp
            ⟨b',hb',Finset.mem_image.mpr ⟨v,hv,rfl⟩⟩
          refine ⟨?_,?_⟩
          · exact (mem_words_succ sigma h a (b'.1++v)).mpr ⟨ha,hchild.1⟩
          · simpa [prependCut,score,mul_assoc] using hchild.2
        · rintro ⟨hw,hs⟩
          simp only [words,Finset.mem_biUnion,Finset.mem_range,Finset.mem_image] at hw
          obtain ⟨a,ha,u,hu,rfl⟩ := hw
          obtain ⟨b,hb,hbu⟩ := (ih (j+1) (c*P j a) u).mpr
            ⟨hu,by simpa [score,mul_assoc] using hs⟩
          obtain ⟨v,hv,he⟩ := Finset.mem_image.mp hbu
          refine ⟨prependCut a b,Finset.mem_biUnion.mpr
            ⟨a,Finset.mem_range.mpr ha,Finset.mem_image.mpr ⟨b,hb,rfl⟩⟩,?_⟩
          exact Finset.mem_image.mpr ⟨v,hv,by simp [prependCut,he]⟩

theorem frontier_bound (P : Matrix) (sigma j h : ℕ) (eps c : Weight) (b : Cut)
    (hb : b ∈ frontier P sigma eps j h c) : c * cutBound P sigma j b ≤ eps := by
  by_contra hn
  have hlive : eps < (c*score P j b.1) *
      bound P P sigma (j+b.1.length) b.2 .all := by
    simpa [cutBound,mul_assoc] using lt_of_not_ge hn
  obtain ⟨v,hv,hs⟩ := (bound_exact P P sigma (j+b.1.length) b.2 .all eps
    (c*score P j b.1)).mp hlive
  have hr := ((frontier_partition P sigma j h eps c (b.1++v)).mp
    ⟨b,hb,Finset.mem_image.mpr ⟨v,hv,rfl⟩⟩).2
  have hs' : eps < c * score P j (b.1++v) := by
    simpa [path_semantic,semantic,score_append,mul_assoc] using hs
  exact (not_lt_of_ge hr) hs'

theorem frontier_disjoint (P : Matrix) (sigma j h : ℕ) (eps c : Weight)
    (b d : Cut) (hb : b ∈ frontier P sigma eps j h c)
    (hd : d ∈ frontier P sigma eps j h c) (w : Word)
    (hwb : w ∈ cutWords sigma b) (hwd : w ∈ cutWords sigma d) : b = d := by
  induction h generalizing j c b d w with
  | zero =>
      simp only [frontier] at hb hd
      split_ifs at hb hd with hc
      · exact (Finset.mem_singleton.mp hb).trans (Finset.mem_singleton.mp hd).symm
      · exact False.elim (Finset.notMem_empty _ hb)
  | succ h ih =>
      by_cases hc : c * bound P P sigma j (h+1) .all ≤ eps
      · rw [frontier,if_pos hc] at hb hd
        exact (Finset.mem_singleton.mp hb).trans (Finset.mem_singleton.mp hd).symm
      · rw [frontier,if_neg hc] at hb hd
        obtain ⟨a,ha,b',hb',rfl⟩ := by
          simpa only [Finset.mem_biUnion,Finset.mem_range,Finset.mem_image] using hb
        obtain ⟨a',ha',d',hd',rfl⟩ := by
          simpa only [Finset.mem_biUnion,Finset.mem_range,Finset.mem_image] using hd
        obtain ⟨u,hu,heu⟩ := Finset.mem_image.mp hwb
        obtain ⟨v,hv,hev⟩ := Finset.mem_image.mp hwd
        have he : a :: (b'.1++u) = a' :: (d'.1++v) := by
          simpa [prependCut] using heu.trans hev.symm
        obtain ⟨haa,htt⟩ := List.cons.inj he
        subst a'
        have hbd := ih (j+1) (c*P j a) b' d' hb' hd' (b'.1++u)
          (Finset.mem_image.mpr ⟨u,hu,rfl⟩)
          (Finset.mem_image.mpr ⟨v,hv,htt.symm⟩)
        exact congrArg (prependCut a) hbd

theorem frontier_card_le_visits (P : Matrix) (sigma j h : ℕ) (eps c : Weight) :
    (frontier P sigma eps j h c).card ≤ visits P P sigma eps j h c .all := by
  induction h generalizing j c with
  | zero => simp only [frontier,visits]; split_ifs <;> simp
  | succ h ih =>
      by_cases hc : c * bound P P sigma j (h+1) .all ≤ eps
      · simp [frontier,visits,hc]
      · rw [frontier,if_neg hc,visits,if_neg hc]
        calc
          _ ≤ ∑ a ∈ Finset.range sigma,
              ((frontier P sigma eps (j+1) h (c*P j a)).image (prependCut a)).card :=
            Finset.card_biUnion_le
          _ ≤ ∑ a ∈ Finset.range sigma,
              (frontier P sigma eps (j+1) h (c*P j a)).card :=
            Finset.sum_le_sum (fun a ha => Finset.card_image_le)
          _ ≤ ∑ a ∈ Finset.range sigma, visits P P sigma eps (j+1) h (c*P j a) .all :=
            Finset.sum_le_sum (fun a ha => ih (j+1) (c*P j a))
          _ ≤ _ := by simp [letterWeight,next]

theorem frontier_storage_bound (P : Matrix) (sigma j h : ℕ) (eps : Weight) :
    (frontier P sigma eps j h 1).card ≤
      1 + sigma*h*(enumerate P P sigma eps j h 1 .all).card := by
  exact (frontier_card_le_visits P sigma j h eps 1).trans
    (search_probe_bound P P sigma j h .all eps 1)

theorem ratio_domination (P Q : Matrix) (sigma j h : ℕ) (w : Word)
    (hw : w ∈ words sigma h) (hp : score P j w ≠ 0) :
    score Q j w ≤ ratioProduct P Q sigma j h * score P j w := by
  induction h generalizing j w with
  | zero =>
      have he : w = [] := by simpa [words] using hw
      subst w
      simp [score,ratioProduct]
  | succ h ih =>
      simp only [words,Finset.mem_biUnion,Finset.mem_range,Finset.mem_image] at hw
      obtain ⟨a,ha,u,hu,rfl⟩ := hw
      have hparts : P j a ≠ 0 ∧ score P (j+1) u ≠ 0 := by
        simpa [score,mul_ne_zero_iff] using hp
      have hr : Q j a / P j a ≤ ratioColumn P Q sigma j :=
        Finset.le_sup (f := fun a => Q j a / P j a)
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha,hparts.1⟩)
      have hhead : Q j a ≤ ratioColumn P Q sigma j * P j a := by
        simpa [div_mul_cancel₀ _ hparts.1] using mul_le_mul_of_nonneg_right hr (show 0 ≤ P j a from zero_le)
      have htail := ih (j+1) u hu hparts.2
      calc
        score Q j (a::u) = Q j a * score Q (j+1) u := rfl
        _ ≤ (ratioColumn P Q sigma j * P j a) *
            (ratioProduct P Q sigma (j+1) h * score P (j+1) u) := by
          exact mul_le_mul hhead htail zero_le zero_le
        _ = ratioProduct P Q sigma j (h+1) * score P j (a::u) := by
          simp [ratioProduct,score,mul_assoc,mul_comm,mul_left_comm]

theorem risky_prefix_nonzero (P Q : Matrix) (sigma j h : ℕ) (eps : Weight)
    (b : Cut) (hb : b ∈ risky P Q sigma eps j h) : score P j b.1 ≠ 0 := by
  obtain ⟨hf,hr⟩ := Finset.mem_filter.mp hb
  intro hz
  simp [cutBound,hz] at hr

theorem common_entries_exact (P Q : Matrix) (sigma j h : ℕ) (eps : Weight) (w : Word) :
    w ∈ commonEntries P Q sigma eps j h ↔
      w ∈ words sigma h ∧ score P j w ≠ 0 ∧ score P j w ≤ eps ∧ eps < score Q j w := by
  constructor
  · intro hw
    obtain ⟨b,hb,v,hv,rfl⟩ := by
      simpa only [commonEntries,Finset.mem_biUnion,Finset.mem_image] using hw
    obtain ⟨hbf,hrisk⟩ := Finset.mem_filter.mp hb
    obtain ⟨hv',hps,hqs⟩ := (enumerate_probability P Q sigma (j+b.1.length) b.2
      .common eps (score Q j b.1) v).mp hv
    have hcut : b.1++v ∈ cutWords sigma b := Finset.mem_image.mpr ⟨v,hv',rfl⟩
    obtain ⟨hword,hold⟩ := (frontier_partition P sigma j h eps 1 (b.1++v)).mp
      ⟨b,hbf,hcut⟩
    have hprefix : score P j b.1 ≠ 0 := by
      intro hz
      have hz' : cutBound P sigma j b = 0 := by simp [cutBound,hz]
      simp [hz'] at hrisk
    refine ⟨hword,?_,by simpa using hold,?_⟩
    · rw [score_append]
      exact mul_ne_zero hprefix hps
    · simpa [score_append] using hqs
  · rintro ⟨hw,hp,hle,hq⟩
    obtain ⟨b,hb,hwb⟩ := (frontier_partition P sigma j h eps 1 w).mpr
      ⟨hw,by simpa using hle⟩
    have hrisk : eps < ratioProduct P Q sigma j h * cutBound P sigma j b :=
      hq.trans_le ((ratio_domination P Q sigma j h w hw hp).trans
        (mul_le_mul_of_nonneg_left (cut_score_le P sigma j b w hwb) zero_le))
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hwb
    have htail : score P (j+b.1.length) v ≠ 0 := by
      rw [score_append] at hp
      exact (mul_ne_zero_iff.mp hp).2
    apply Finset.mem_biUnion.mpr
    refine ⟨b,Finset.mem_filter.mpr ⟨hb,hrisk⟩,Finset.mem_image.mpr ⟨v,?_,rfl⟩⟩
    exact (enumerate_probability P Q sigma (j+b.1.length) b.2 .common eps
      (score Q j b.1) v).mpr ⟨hv,htail,by simpa [score_append] using hq⟩

theorem update_exact (P Q : Matrix) (sigma j h : ℕ) (eps : Weight) (w : Word) :
    w ∈ update P Q sigma eps j h ↔ w ∈ words sigma h ∧ eps < score Q j w := by
  simp only [update,Finset.mem_union,Finset.mem_filter,
    enumerate_probability,qualifies,one_mul,common_entries_exact]
  constructor
  · aesop
  · rintro ⟨hw,hq⟩
    by_cases hp : score P j w = 0
    · exact Or.inr ⟨hw,hp,hq⟩
    · by_cases hl : eps < score P j w
      · exact Or.inl (Or.inl ⟨⟨hw,True.intro,hl⟩,hq⟩)
      · exact Or.inl (Or.inr ⟨hw,hp,le_of_not_gt hl,hq⟩)

theorem no_risky_blocks (P Q : Matrix) (sigma j h : ℕ) (eps : Weight)
    (hsafe : ratioProduct P Q sigma j h *
      (frontier P sigma eps j h 1).sup (cutBound P sigma j) ≤ eps) :
    risky P Q sigma eps j h = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro b hb
  obtain ⟨hf,hr⟩ := Finset.mem_filter.mp hb
  have hbnd := mul_le_mul_of_nonneg_left (Finset.le_sup hf : cutBound P sigma j b ≤
    (frontier P sigma eps j h 1).sup (cutBound P sigma j))
    (show 0 ≤ ratioProduct P Q sigma j h from zero_le)
  exact (not_lt_of_ge (hbnd.trans hsafe)) hr

theorem risk_threshold_monotone (R eps x y : Weight) (hxy : x ≤ y)
    (hx : eps < R*x) : eps < R*y := by
  exact hx.trans_le (mul_le_mul_of_nonneg_left hxy zero_le)

theorem no_entrant_certificate (P Q : Matrix) (sigma j h : ℕ) (eps : Weight)
    (hsafe : ratioProduct P Q sigma j h *
      (frontier P sigma eps j h 1).sup (cutBound P sigma j) ≤ eps)
    (hborn : bound P Q sigma j h .born ≤ eps) :
    update P Q sigma eps j h =
      (enumerate P P sigma eps j h 1 .all).filter (fun w => eps < score Q j w) := by
  have hr := no_risky_blocks P Q sigma j h eps hsafe
  have he : enumerate P Q sigma eps j h 1 .born = ∅ := by
    cases h <;> simp [enumerate,hborn]
  simp [update,commonEntries,hr,he]

theorem changed_column_rescore (P Q : Matrix) (changed : Finset ℕ)
    (heq : ∀ i a, i ∉ changed → Q i a = P i a) (j : ℕ) (w : Word)
    (hp : score P j w ≠ 0) :
    score Q j w = score P j w * changeFactor P Q changed j w := by
  induction w generalizing j with
  | nil => simp [score,changeFactor]
  | cons a w ih =>
      have hp' : P j a ≠ 0 ∧ score P (j+1) w ≠ 0 := by
        simpa [score,mul_ne_zero_iff] using hp
      rw [score,ih (j+1) hp'.2,score,changeFactor]
      by_cases hc : j ∈ changed
      · rw [if_pos hc]
        calc
          Q j a * (score P (j+1) w * changeFactor P Q changed (j+1) w) =
              (P j a * (Q j a / P j a)) *
                (score P (j+1) w * changeFactor P Q changed (j+1) w) := by
            rw [mul_div_cancel₀ _ hp'.1]
          _ = _ := by ring
      · simp [hc,heq j a hc,mul_assoc]

theorem maximum_over_windows (P Q : Matrix) (sigma h : ℕ) (eps : Weight)
    (starts : Finset ℕ) (w : Word) (hw : w ∈ words sigma h) :
    eps < mergedScore Q starts w ↔ ∃ j ∈ starts, w ∈ update P Q sigma eps j h := by
  rw [mergedScore,lt_finset_sup]
  simp only [update_exact,hw,true_and]

theorem updated_maximum_score (P Q : Matrix) (sigma h : ℕ) (eps : Weight)
    (starts : Finset ℕ) (w : Word) (hw : w ∈ words sigma h)
    (hlive : eps < mergedScore Q starts w) :
    (starts.filter fun j => w ∈ update P Q sigma eps j h).sup (fun j => score Q j w) =
      mergedScore Q starts w := by
  simp only [update_exact,hw,true_and]
  have hne : starts.Nonempty := by
    obtain ⟨j,hj,hs⟩ := (lt_finset_sup starts (fun j => score Q j w) eps).mp hlive
    exact ⟨j,hj⟩
  obtain ⟨j,hj,he⟩ := Finset.exists_mem_eq_sup starts hne (fun j => score Q j w)
  apply le_antisymm (Finset.sup_mono (Finset.filter_subset _ _))
  change starts.sup (fun j => score Q j w) ≤ _
  rw [he]
  exact Finset.le_sup (f := fun j => score Q j w)
    (Finset.mem_filter.mpr ⟨hj,by simpa [mergedScore,he] using hlive⟩)

theorem frontier_shape (P : Matrix) (sigma j h : ℕ) (eps c : Weight) (b : Cut)
    (hb : b ∈ frontier P sigma eps j h c) : b.1.length + b.2 = h := by
  induction h generalizing j c b with
  | zero =>
      simp only [frontier] at hb
      split_ifs at hb with hc
      · have he := Finset.mem_singleton.mp hb
        subst b
        simp
      · exact False.elim (Finset.notMem_empty _ hb)
  | succ h ih =>
      by_cases hc : c * bound P P sigma j (h+1) .all ≤ eps
      · rw [frontier,if_pos hc] at hb
        have he := Finset.mem_singleton.mp hb
        subst b
        simp
      · rw [frontier,if_neg hc] at hb
        obtain ⟨a,ha,b',hb',rfl⟩ := by
          simpa only [Finset.mem_biUnion,Finset.mem_range,Finset.mem_image] using hb
        have hh := ih (j+1) (c*P j a) b' hb'
        simp only [prependCut,List.length_cons]
        omega

theorem common_card_sum (P Q : Matrix) (sigma j h : ℕ) (eps : Weight) :
    (commonEntries P Q sigma eps j h).card =
      ∑ b ∈ risky P Q sigma eps j h,
        (enumerate P Q sigma eps (j+b.1.length) b.2 (score Q j b.1) .common).card := by
  rw [commonEntries,Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro b hb
    exact Finset.card_image_of_injective _ (by
      intro u v he
      exact List.append_cancel_left he)
  · intro b hb d hd hbd
    apply Finset.disjoint_left.mpr
    intro w hwb hwd
    obtain ⟨u,hu,heu⟩ := Finset.mem_image.mp hwb
    obtain ⟨v,hv,hev⟩ := Finset.mem_image.mp hwd
    have hu' := ((enumerate_probability P Q sigma (j+b.1.length) b.2 .common eps
      (score Q j b.1) u).mp hu).1
    have hv' := ((enumerate_probability P Q sigma (j+d.1.length) d.2 .common eps
      (score Q j d.1) v).mp hv).1
    exact hbd (frontier_disjoint P sigma j h eps 1 b d
      (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hd).1 w
      (Finset.mem_image.mpr ⟨u,hu',heu⟩) (Finset.mem_image.mpr ⟨v,hv',hev⟩))

theorem common_probe_bound (P Q : Matrix) (sigma j h : ℕ) (eps : Weight) :
    (∑ b ∈ risky P Q sigma eps j h,
      visits P Q sigma eps (j+b.1.length) b.2 (score Q j b.1) .common) ≤
      (risky P Q sigma eps j h).card + sigma*h*(commonEntries P Q sigma eps j h).card := by
  calc
    _ ≤ ∑ b ∈ risky P Q sigma eps j h,
        (1 + sigma*b.2*
          (enumerate P Q sigma eps (j+b.1.length) b.2 (score Q j b.1) .common).card) :=
      Finset.sum_le_sum (fun b hb =>
        search_probe_bound P Q sigma (j+b.1.length) b.2 .common eps (score Q j b.1))
    _ ≤ ∑ b ∈ risky P Q sigma eps j h,
        (1 + sigma*h*
          (enumerate P Q sigma eps (j+b.1.length) b.2 (score Q j b.1) .common).card) := by
      apply Finset.sum_le_sum
      intro b hb
      have hs := frontier_shape P sigma j h eps 1 b (Finset.mem_filter.mp hb).1
      have hlen : b.2 ≤ h := by omega
      exact Nat.add_le_add_left
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left sigma hlen)) 1
    _ = (risky P Q sigma eps j h).card + sigma*h*
        (∑ b ∈ risky P Q sigma eps j h,
          (enumerate P Q sigma eps (j+b.1.length) b.2 (score Q j b.1) .common).card) := by
      simp [Finset.sum_add_distrib,Finset.mul_sum]
    _ = _ := by rw [common_card_sum]

theorem new_entries_exact (P Q : Matrix) (sigma j h : ℕ) (eps : Weight) (w : Word) :
    w ∈ commonEntries P Q sigma eps j h ∪ enumerate P Q sigma eps j h 1 .born ↔
      w ∈ words sigma h ∧ score P j w ≤ eps ∧ eps < score Q j w := by
  rw [Finset.mem_union,common_entries_exact,enumerate_probability]
  simp only [qualifies,one_mul]
  constructor
  · rintro (hc | hb)
    · exact ⟨hc.1,hc.2.2.1,hc.2.2.2⟩
    · exact ⟨hb.1,by rw [hb.2.1]; exact zero_le,hb.2.2⟩
  · rintro ⟨hw,hle,hq⟩
    by_cases hp : score P j w = 0
    · exact Or.inr ⟨hw,hp,hq⟩
    · exact Or.inl ⟨hw,hp,hle,hq⟩

theorem new_entries_card (P Q : Matrix) (sigma j h : ℕ) (eps : Weight) :
    (commonEntries P Q sigma eps j h ∪ enumerate P Q sigma eps j h 1 .born).card =
      (commonEntries P Q sigma eps j h).card +
        (enumerate P Q sigma eps j h 1 .born).card := by
  apply Finset.card_union_of_disjoint
  apply Finset.disjoint_left.mpr
  intro w hc hb
  have hp := ((common_entries_exact P Q sigma j h eps w).mp hc).2.1
  have hz := ((enumerate_probability P Q sigma j h .born eps 1 w).mp hb).2.1
  exact hp hz

theorem update_parts_disjoint (P Q : Matrix) (sigma j h : ℕ) (eps : Weight) :
    Disjoint ((enumerate P P sigma eps j h 1 .all).filter (fun w => eps < score Q j w))
      (commonEntries P Q sigma eps j h ∪ enumerate P Q sigma eps j h 1 .born) ∧
    Disjoint (commonEntries P Q sigma eps j h) (enumerate P Q sigma eps j h 1 .born) := by
  constructor
  · apply Finset.disjoint_left.mpr
    intro w ho hn
    have hpos := ((enumerate_probability P P sigma j h .all eps 1 w).mp
      (Finset.mem_filter.mp ho).1).2.2
    have hneg := ((new_entries_exact P Q sigma j h eps w).mp hn).2.1
    exact (not_lt_of_ge hneg) (by simpa using hpos)
  · apply Finset.disjoint_left.mpr
    intro w hc hb
    have hp := ((common_entries_exact P Q sigma j h eps w).mp hc).2.1
    have hz := ((enumerate_probability P Q sigma j h .born eps 1 w).mp hb).2.1
    exact hp hz

theorem total_entrant_probe_bound (P Q : Matrix) (sigma j h : ℕ) (eps : Weight) :
    (∑ b ∈ risky P Q sigma eps j h,
      visits P Q sigma eps (j+b.1.length) b.2 (score Q j b.1) .common) +
      visits P Q sigma eps j h 1 .born ≤
      (risky P Q sigma eps j h).card + 1 + sigma*h*
        (commonEntries P Q sigma eps j h ∪ enumerate P Q sigma eps j h 1 .born).card := by
  have hc := common_probe_bound P Q sigma j h eps
  have hb := search_probe_bound P Q sigma j h .born eps 1
  rw [new_entries_card]
  nlinarith

theorem uniform_score (j h : ℕ) (w : Word) (hw : w ∈ words 2 h) :
    score uniform j w = half^h := by
  induction h generalizing j w with
  | zero =>
      have he : w = [] := by simpa [words] using hw
      subst w
      simp [score]
  | succ h ih =>
      simp only [words,Finset.mem_biUnion,Finset.mem_range,Finset.mem_image] at hw
      obtain ⟨a,ha,v,hv,rfl⟩ := hw
      simp [score,uniform,ha,ih (j+1) v hv,pow_succ,mul_comm]

theorem perturbed_suffix (delta : Weight) (j h : ℕ) (hj : 0 < j)
    (w : Word) (hw : w ∈ words 2 h) : score (perturbed delta) j w = half^h := by
  induction h generalizing j w with
  | zero =>
      have he : w = [] := by simpa [words] using hw
      subst w
      simp [score]
  | succ h ih =>
      simp only [words,Finset.mem_biUnion,Finset.mem_range,Finset.mem_image] at hw
      obtain ⟨a,ha,v,hv,rfl⟩ := hw
      have hj0 : j ≠ 0 := by omega
      simp [score,perturbed,hj0,uniform,ha,ih (j+1) (by omega) v hv,pow_succ,mul_comm]

theorem uniform_columns (i : ℕ) : ∑ a ∈ Finset.range 2, uniform i a = 1 := by
  norm_num [Finset.sum_range_succ,uniform,half]

theorem perturbed_columns (delta : Weight) (hd : delta ≤ half) (i : ℕ) :
    ∑ a ∈ Finset.range 2, perturbed delta i a = 1 := by
  by_cases hi : i = 0
  · subst i
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,perturbed,if_pos rfl]
    norm_num only [Nat.zero_ne_one,Nat.one_ne_zero,if_false,if_true,zero_add]
    calc
      (half+delta)+(half-delta) = half+(delta+(half-delta)) := by ac_rfl
      _ = half+half := by rw [add_tsub_cancel_of_le hd]
      _ = 1 := by norm_num [half]
  · simpa [perturbed,hi] using uniform_columns i

theorem perturbed_positive (delta : Weight) (hd : delta < half) (i a : ℕ)
    (ha : a < 2) : 0 < perturbed delta i a := by
  have hp : 0 < half := by norm_num [half]
  by_cases hi : i = 0
  · subst i
    have haa : a = 0 ∨ a = 1 := by omega
    rcases haa with rfl | rfl
    · simpa [perturbed] using add_pos_of_pos_of_nonneg hp (show 0 ≤ delta from zero_le)
    · simpa [perturbed] using (tsub_pos_iff_lt.mpr hd : 0 < half-delta)
  · simpa [perturbed,hi,uniform,ha] using hp

theorem perturbation_distance (delta : Weight) (hd : delta ≤ half) (i a : ℕ) :
    |(perturbed delta i a : ℚ) - (uniform i a : ℚ)| ≤ (delta : ℚ) := by
  by_cases hi : i = 0
  · subst i
    by_cases ha : a = 0
    · subst a
      simp [perturbed,uniform,NNRat.coe_add,abs_of_nonneg (NNRat.coe_nonneg delta)]
    · by_cases ha1 : a = 1
      · subst a
        rw [perturbed,if_pos rfl,if_neg (by decide : (1:ℕ) ≠ 0),if_pos rfl]
        have hu : uniform 0 1 = half := by simp [uniform]
        rw [hu,NNRat.coe_sub hd]
        have he : ((half:Weight):ℚ) - (delta:ℚ) - (half:ℚ) = -(delta:ℚ) := by ring
        rw [he,abs_neg,abs_of_nonneg (NNRat.coe_nonneg delta)]
      · have ha2 : ¬ a < 2 := by omega
        simp [perturbed,uniform,ha,ha1,ha2]
  · simp [perturbed,hi]

theorem uniform_list_empty (h : ℕ) :
    enumerate uniform uniform 2 (half^h) 0 h 1 .all = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro w hw
  obtain ⟨hw',hq,hs⟩ := (enumerate_probability uniform uniform 2 0 h .all (half^h) 1 w).mp hw
  have he := uniform_score 0 h w hw'
  simpa [he] using hs

theorem perturbed_list (delta : Weight) (hd : 0 < delta) (n : ℕ) :
    update uniform (perturbed delta) 2 (half^(n+1)) 0 (n+1) =
      (words 2 n).image (List.cons 0) := by
  ext w
  rw [update_exact]
  constructor
  · rintro ⟨hw,hs⟩
    simp only [words,Finset.mem_biUnion,Finset.mem_range,Finset.mem_image] at hw
    obtain ⟨a,ha,v,hv,rfl⟩ := hw
    have ha' : a = 0 ∨ a = 1 := by omega
    rcases ha' with rfl | rfl
    · exact Finset.mem_image.mpr ⟨v,hv,rfl⟩
    · have ht := perturbed_suffix delta 1 n (by decide) v hv
      have hle : score (perturbed delta) 0 (1::v) ≤ half^(n+1) := by
        simp only [score,perturbed,if_pos rfl,if_neg (by decide : (1:ℕ) ≠ 0),ht]
        calc
          (half-delta)*half^n ≤ half*half^n := mul_le_mul_of_nonneg_right tsub_le_self zero_le
          _ = half^(n+1) := by rw [pow_succ]; ac_rfl
      exact False.elim ((not_lt_of_ge hle) hs)
  · intro hw
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
    refine ⟨(mem_words_succ 2 n 0 v).mpr ⟨by decide,hv⟩,?_⟩
    have ht := perturbed_suffix delta 1 n (by decide) v hv
    have hp : 0 < half^n := pow_pos (by norm_num [half]) _
    have hlt : half*half^n < (half+delta)*half^n :=
      mul_lt_mul_of_pos_right (lt_add_of_pos_right half hd) hp
    simpa [score,perturbed,ht,pow_succ,mul_comm] using hlt

theorem exponential_changes (delta : Weight) (hd : 0 < delta) (n : ℕ) :
    (enumerate uniform uniform 2 (half^(n+1)) 0 (n+1) 1 .all).card = 0 ∧
      (update uniform (perturbed delta) 2 (half^(n+1)) 0 (n+1)).card = 2^n := by
  constructor
  · rw [uniform_list_empty]
    rfl
  · rw [perturbed_list delta hd n,Finset.card_image_of_injective _ (by
      intro u v he
      exact (List.cons.inj he).2),words_card]

end NearbyUpdatesChallenge
