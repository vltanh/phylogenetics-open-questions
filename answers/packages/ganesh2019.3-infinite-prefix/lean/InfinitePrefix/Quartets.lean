import InfinitePrefix.Clades

set_option Elab.async false
set_option maxRecDepth 500
set_option maxHeartbeats 150000

noncomputable section

namespace InfinitePrefix
open Law
attribute [local instance] Classical.propDecidable
attribute [local irreducible] step

/-- `false` has clade split 01|23; `true` has split 02|13. -/
def route (p s : ℝ) (h : ℕ) (twist : Bool) (a b c d : Word) : Law QuadData :=
  if twist then fourClades p s h a c b d else fourClades p s h a b c d

/-- Actual evolution of one root site through six top edges, then four clades. -/
def family (p s : ℝ) (h : ℕ) (twist b : Bool) : Law QuadData :=
  bind (step p s [b]) fun u => bind (step p s [b]) fun v =>
    bind (step p s u) fun a => bind (step p s u) fun c =>
      bind (step p s v) fun d => bind (step p s v) fun e => route p s h twist a c d e

def quiet (p s : ℝ) : ℝ := (1-s)*(1-p)
def overlap (p s : ℝ) : ℝ := (quiet p s)^6

theorem quiet_nonneg (p s : ℝ) (hp1 : p ≤ 1) (hs1 : s ≤ 1) : 0 ≤ quiet p s := by
  unfold quiet
  exact mul_nonneg (by linarith) (by linarith)

theorem route_valid (p s : ℝ) (h : ℕ) (twist : Bool) (a b c d : Word)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Valid (route p s h twist a b c d) := by
  cases twist <;> exact four_valid p s h _ _ _ _ hp0 hp1 hs0 hs1

theorem family_valid (p s : ℝ) (h : ℕ) (twist b : Bool)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Valid (family p s h twist b) := by
  unfold family
  apply valid_bind _ _ (step_valid p s hp0 hp1 hs0 hs1 [b])
  apply holds_all; intro u
  apply valid_bind _ _ (step_valid p s hp0 hp1 hs0 hs1 [b])
  apply holds_all; intro v
  apply valid_bind _ _ (step_valid p s hp0 hp1 hs0 hs1 u)
  apply holds_all; intro a
  apply valid_bind _ _ (step_valid p s hp0 hp1 hs0 hs1 u)
  apply holds_all; intro c
  apply valid_bind _ _ (step_valid p s hp0 hp1 hs0 hs1 v)
  apply holds_all; intro d
  apply valid_bind _ _ (step_valid p s hp0 hp1 hs0 hs1 v)
  exact holds_all _ (fun e => route_valid p s h twist a c d e hp0 hp1 hs0 hs1)

/-- The common component has probability q^6 from the quiet top edges. -/
theorem family_domination (p s : ℝ) (h : ℕ) (twist b : Bool) (f : QuadData → ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hf : ∀ a, 0 ≤ f a) :
    overlap p s * expect (fourClades p s h [b] [b] [b] [b]) f ≤
      expect (family p s h twist b) f := by
  let D := step p s [b]
  let F := fun a c d e => expect (route p s h twist a c d e) f
  have hF : ∀ a c d e, 0 ≤ F a c d e := by
    intro a c d e
    exact expect_nonneg _ (route_valid p s h twist a c d e hp0 hp1 hs0 hs1)
      (holds_all _ hf)
  have nn (w : Word) (g : Word → ℝ) (hg : ∀ u, 0 ≤ g u) :
      0 ≤ expect (step p s w) g :=
    expect_nonneg _ (step_valid p s hp0 hp1 hs0 hs1 w) (holds_all _ hg)
  have hd : Valid D := step_valid p s hp0 hp1 hs0 hs1 [b]
  have hq := quiet_nonneg p s hp1 hs1
  have hpick : Selects D (quiet p s) [b] := by
    intro g hg
    exact singleton_domination p s b g hp0 hp1 hs0 hs1 hg
  have h4 := select_four D [b] (quiet p s) hd hq hpick F hF
  have h2 := select_two D [b] (quiet p s) hd hq hpick
    (fun u v => expect (step p s u) (fun a => expect (step p s u) (fun c =>
      expect (step p s v) (fun d => expect (step p s v) (fun e => F a c d e)))))
    (fun u v => nn u _ (fun a => nn u _ (fun c => nn v _ (fun d => nn v _ (hF a c d)))))
  have hsame : F [b] [b] [b] [b] = expect (fourClades p s h [b] [b] [b] [b]) f := by
    cases twist <;> rfl
  unfold overlap
  calc
    _ = (quiet p s)^2 * ((quiet p s)^4 * F [b] [b] [b] [b]) := by rw [hsame]; ring
    _ ≤ (quiet p s)^2 * expect D (fun a => expect D (fun c => expect D (fun d =>
        expect D (fun e => F a c d e)))) := mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
    _ ≤ _ := by simpa only [family, expect_bind, D, F] using h2

abbrev Observation := Fin 4 → List Word

def observe (h k : ℕ) (a : QuadData) : Observation :=
  fun j => (List.range (2^h)).map (fun i => (a j i).take k)

def catData (a b : QuadData) : QuadData := fun j i => a j i ++ b j i
def emptyData : QuadData := fun _ _ => []

/-- Prefixes cannot see later ancestral families once the first one covers them. -/
theorem prefix_absorbs_tail (h k : ℕ) (a b : QuadData) (ha : Good h k a) :
    observe h k (catData a b) = observe h k a := by
  funext j
  apply List.map_congr_left
  intro i hi
  exact List.take_append_of_le_length (ha j i (List.mem_range.mp hi))

/-- Independent fair root sites, evolved by their literal genealogical families. -/
def rootLaw (p s : ℝ) (h : ℕ) (twist : Bool) : ℕ → Law QuadData
  | 0 => .atom emptyData
  | k+1 => .coin (1 / ((2 : ℕ) : ℝ))
      (bind (family p s h twist false) fun a => map (catData a) (rootLaw p s h twist k))
      (bind (family p s h twist true) fun a => map (catData a) (rootLaw p s h twist k))

theorem valid_cat_coin (F : Bool → Law QuadData) (D : Law QuadData)
    (hf : ∀ b, Valid (F b)) (hd : Valid D) :
    Valid (.coin (1/2)
      (bind (F false) fun a => map (catData a) D)
      (bind (F true) fun a => map (catData a) D)) := by
  have hb (b : Bool) : Valid (bind (F b) fun a => map (catData a) D) :=
    valid_bind _ _ (hf b) (holds_all _ (fun a => valid_map _ (catData a) hd))
  exact ⟨by norm_num, by norm_num, hb false, hb true⟩

theorem rootLaw_valid (p s : ℝ) (h : ℕ) (twist : Bool) (k : ℕ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Valid (rootLaw p s h twist k) := by
  induction k with
  | zero => trivial
  | succ k ih =>
    rw [rootLaw]
    exact valid_cat_coin (family p s h twist) (rootLaw p s h twist k)
      (fun b => family_valid p s h twist b hp0 hp1 hs0 hs1) ih

/-- The observable common subexperiment: a fair first root bit, four independent clades,
and retention only when all prefixes are inside that first family. -/
def common (p s : ℝ) (h : ℕ) : Law QuadData :=
  .coin (1 / ((2 : ℕ) : ℝ)) (fourClades p s h [false] [false] [false] [false])
    (fourClades p s h [true] [true] [true] [true])

def commonRestricted (p s : ℝ) (h k : ℕ) (f : Observation → ℝ) : ℝ :=
  expect (common p s h) (fun a => if Good h k a then f (observe h k a) else 0)

theorem common_valid (p s : ℝ) (h : ℕ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Valid (common p s h) := by
  exact ⟨by norm_num, by norm_num,
    four_valid p s h _ _ _ _ hp0 hp1 hs0 hs1,
    four_valid p s h _ _ _ _ hp0 hp1 hs0 hs1⟩

theorem dom_coin_cat (F G : Bool → Law QuadData) (D : Law QuadData) (t : ℝ)
    (f g : QuadData → ℝ)
    (hb : ∀ b, t * expect (G b) g ≤
      expect (F b) (fun a => expect D (fun z => f (catData a z)))) :
    t * expect (.coin (1/2) (G false) (G true)) g ≤
      expect (.coin (1/2)
        (bind (F false) fun a => map (catData a) D)
        (bind (F true) fun a => map (catData a) D)) f := by
  simp only [expect_coin, expect_bind, expect_map]
  linarith only [hb false, hb true]

/-- The common subexperiment is dominated by each full tree law. -/
theorem observed_domination (p s : ℝ) (h k : ℕ) (twist : Bool) (f : Observation → ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hf : ∀ x, 0 ≤ f x) :
    overlap p s * commonRestricted p s h (k+1) f ≤
      expect (rootLaw p s h twist (k+1)) (fun a => f (observe h (k+1) a)) := by
  have hc0 : 0 ≤ overlap p s := pow_nonneg (quiet_nonneg p s hp1 hs1) 6
  have tailValid := rootLaw_valid p s h twist k hp0 hp1 hs0 hs1
  have hb (b : Bool) :
      overlap p s * expect (fourClades p s h [b] [b] [b] [b])
        (fun a => if Good h (k+1) a then f (observe h (k+1) a) else 0) ≤
      expect (family p s h twist b) (fun a =>
        expect (rootLaw p s h twist k) (fun z => f (observe h (k+1) (catData a z)))) := by
    have hn (a : QuadData) : 0 ≤ expect (rootLaw p s h twist k)
        (fun z => f (observe h (k+1) (catData a z))) :=
      expect_nonneg _ tailValid (holds_all _ (fun z => hf _))
    have hdom := family_domination p s h twist b
      (fun a => expect (rootLaw p s h twist k) (fun z => f (observe h (k+1) (catData a z))))
      hp0 hp1 hs0 hs1 hn
    apply le_trans _ hdom
    apply mul_le_mul_of_nonneg_left _ hc0
    apply expect_mono _ (four_valid p s h _ _ _ _ hp0 hp1 hs0 hs1)
    apply holds_all; intro a
    by_cases hg : Good h (k+1) a
    · simp only [hg, if_true]
      have he : (fun z => f (observe h (k+1) (catData a z))) =
          (fun _ : QuadData => f (observe h (k+1) a)) := by
        funext z
        rw [prefix_absorbs_tail h (k+1) a z hg]
      rw [he, expect_const]
    · simpa only [hg, if_false] using hn a
  rw [rootLaw]
  exact dom_coin_cat (family p s h twist)
    (fun b => fourClades p s h [b] [b] [b] [b]) (rootLaw p s h twist k) (overlap p s)
    (fun a => f (observe h (k+1) a))
    (fun a => if Good h (k+1) a then f (observe h (k+1) a) else 0) hb

/-- Observations consist of the full ordered prefixes. -/
theorem common_mass_lower (p s : ℝ) (h k r : ℕ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    1-4*(k:ℝ)^r*(2*contraction p r)^h ≤ commonRestricted p s h k (fun _ => 1) := by
  have h0 := four_bad_bound p s h k r false hp0 hp1 hs0 hs1
  have h1 := four_bad_bound p s h k r true hp0 hp1 hs0 hs1
  have he : (fun a : QuadData => if Good h k a then (1:ℝ) else 0) =
      (fun a => 1-(if Good h k a then (0:ℝ) else 1)) := by
    funext a
    split_ifs <;> norm_num
  simp only [commonRestricted, common, expect_coin, he, expect_sub, expect_const]
  linarith only [h0, h1]

def risk (p s : ℝ) (h k : ℕ) (twist : Bool) (decision : Observation → ℝ) : ℝ :=
  expect (rootLaw p s h twist k) (fun a =>
    if twist then 1-decision (observe h k a) else decision (observe h k a))

/-- Two-point minimax bound for arbitrary randomized decisions with values in [0,1]. -/
theorem prefix_testing_bound (p s : ℝ) (h k r : ℕ) (decision : Observation → ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hdec0 : ∀ x, 0 ≤ decision x) (hdec1 : ∀ x, decision x ≤ 1) :
    overlap p s / 2 * (1-4*((k+1:ℕ):ℝ)^r*(2*contraction p r)^h) ≤
      max (risk p s h (k+1) false decision) (risk p s h (k+1) true decision) := by
  have h0 := observed_domination p s h k false decision hp0 hp1 hs0 hs1 hdec0
  have h1 := observed_domination p s h k true (fun x => 1-decision x)
    hp0 hp1 hs0 hs1 (fun x => by linarith [hdec1 x])
  have hsum : commonRestricted p s h (k+1) decision +
      commonRestricted p s h (k+1) (fun x => 1-decision x) =
      commonRestricted p s h (k+1) (fun _ => 1) := by
    unfold commonRestricted
    rw [← expect_add]
    apply expect_eq
    apply holds_all; intro a
    split_ifs <;> ring
  have hc : 0 ≤ overlap p s := pow_nonneg (quiet_nonneg p s hp1 hs1) 6
  have hm := mul_le_mul_of_nonneg_left
    (common_mass_lower p s h (k+1) r hp0 hp1 hs0 hs1) hc
  have hmax0 := le_max_left (risk p s h (k+1) false decision) (risk p s h (k+1) true decision)
  have hmax1 := le_max_right (risk p s h (k+1) false decision) (risk p s h (k+1) true decision)
  have hsumc := congrArg (fun x : ℝ => overlap p s * x) hsum
  simp only [mul_add] at hsumc
  simp only [risk, Bool.false_eq_true, ↓reduceIte] at hmax0 hmax1 ⊢
  linarith only [h0,h1,hsumc,hm,hmax0,hmax1]

end InfinitePrefix
