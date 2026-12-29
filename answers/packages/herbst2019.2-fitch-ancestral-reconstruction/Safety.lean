import Fitch
import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.Order.Archimedean.Basic

/-! Sharp, deterministic substitution-spectrum safety radius for literal Fitch sets. -/
namespace Fitch.Safety
variable {α : Type} [DecidableEq α]

def combine (A B : Finset α) : Finset α := if (A ∩ B).Nonempty then A ∩ B else A ∪ B

inductive History (α : Type)
  | leaf (color : α)
  | fork (color : α) (left right : History α)
deriving Inhabited

def color : History α → α
  | .leaf x | .fork x _ _ => x

def rootSet : History α → Finset α
  | .leaf x => {x}
  | .fork _ l r => combine (rootSet l) (rootSet r)

def change (a b : α) : ℝ := if a=b then 0 else 1

noncomputable def budget (q : ℝ) : History α → ℝ
  | .leaf _ => 0
  | .fork a l r =>
    q*(change a (color l) + budget q l + (change a (color r) + budget q r))

noncomputable def potential (q : ℝ) (a : α) (S : Finset α) : ℝ :=
  if S={a} then 0 else if a ∈ S then q else 1

private theorem bounds (hq : 0 ≤ q) (h1 : q ≤ 1) (a : α) (S : Finset α) :
    0 ≤ potential q a S ∧ potential q a S ≤ 1 := by
  by_cases h : S={a} <;> by_cases m : a ∈ S <;> simp [potential,h,m,hq,h1]

private theorem arriving (hq : 0 ≤ q) (h1 : q ≤ 1) (a b : α) (S : Finset α) :
    potential q a S ≤ change a b + potential q b S := by
  by_cases h : a=b
  · simp [change,h]
  · simp only [change,if_neg h]
    linarith [(bounds hq h1 a S).2,(bounds hq h1 b S).1]

private theorem combine_comm (A B : Finset α) : combine A B = combine B A := by
  simp [combine,Finset.inter_comm A B,Finset.union_comm A B]

private theorem with_singleton (a : α) (B : Finset α) (h : a ∈ B) :
    combine {a} B = {a} := by
  have hi : ({a} : Finset α) ∩ B = {a} := by ext x; simp; aesop
  simp [combine,hi]

private theorem singleton_side (hq : 0 ≤ q) (a : α) (B : Finset α) :
    potential q a (combine {a} B) ≤ q * potential q a B := by
  by_cases hb : a ∈ B
  · rw [with_singleton a B hb]
    simp only [potential,if_pos rfl]
    split <;> simp_all
    positivity
  · have ne : B ≠ {a} := fun h => hb (by simp [h])
    have hz : ¬ (({a} : Finset α) ∩ B).Nonempty := by
      rintro ⟨x,hx⟩; rcases Finset.mem_inter.mp hx with ⟨h1,h2⟩
      exact hb ((Finset.mem_singleton.mp h1) ▸ h2)
    simp only [potential,combine,if_neg hz,if_neg ne,if_neg hb,mul_one]
    split <;> simp_all

theorem local_potential (hq : 0 ≤ q) (h1 : q ≤ 1) (hcrit : 1 ≤ q*(1+q))
    (a : α) (A B : Finset α) :
    potential q a (combine A B) ≤ q*(potential q a A + potential q a B) := by
  have hhalf : 1 ≤ 2*q := by nlinarith [mul_nonneg hq (sub_nonneg.mpr h1)]
  by_cases ha : A={a}
  · subst A
    simpa [potential] using singleton_side hq a B
  by_cases hb : B={a}
  · subst B
    rw [combine_comm]
    simpa [potential] using singleton_side hq a A
  by_cases ia : a ∈ A <;> by_cases ib : a ∈ B
  · have hi : (A∩B).Nonempty := ⟨a,Finset.mem_inter.mpr ⟨ia,ib⟩⟩
    simp only [combine,if_pos hi,potential,if_neg ha,if_neg hb,if_pos ia,if_pos ib,
      Finset.mem_inter.mpr ⟨ia,ib⟩,ite_true]
    split <;> nlinarith [mul_nonneg hq (sub_nonneg.mpr hhalf)]
  all_goals
    apply (bounds hq h1 _ _).2.trans
    simp [potential,ha,hb,ia,ib]
    nlinarith

theorem potential_le_budget (hq : 0 ≤ q) (h1 : q ≤ 1) (hcrit : 1 ≤ q*(1+q))
    (t : History α) : potential q (color t) (rootSet t) ≤ budget q t := by
  induction t with
  | leaf x => simp [color,rootSet,budget,potential]
  | fork a l r hl hr =>
    apply (local_potential hq h1 hcrit a (rootSet l) (rootSet r)).trans
    apply mul_le_mul_of_nonneg_left _ hq
    exact add_le_add ((arriving hq h1 a (color l) _).trans (add_le_add_left hl _))
      ((arriving hq h1 a (color r) _).trans (add_le_add_left hr _))

theorem unique_of_budget_lt (hq : 0 ≤ q) (h1 : q ≤ 1) (hcrit : 1 ≤ q*(1+q))
    (t : History α) (h : budget q t < q) : rootSet t = {color t} := by
  by_contra hn
  have hp := potential_le_budget hq h1 hcrit t
  simp only [potential,if_neg hn] at hp
  split at hp <;> linarith

private theorem singleton_present (a : α) (B : Finset α) : a ∈ combine {a} B := by
  by_cases h : a ∈ B
  · rw [with_singleton a B h]; simp
  · have hz : ¬ (({a} : Finset α) ∩ B).Nonempty := by
      rintro ⟨x,hx⟩; rcases Finset.mem_inter.mp hx with ⟨h1,h2⟩
      exact h ((Finset.mem_singleton.mp h1) ▸ h2)
    simp [combine,hz]

theorem exclusion_cost (hq : 0 ≤ q) (h1 : q ≤ 1) (hcrit : 1 ≤ q*(1+q))
    (t : History α) (ht : color t ∉ rootSet t) : q*(1+q) ≤ budget q t := by
  cases t with
  | leaf x => simp [color,rootSet] at ht
  | fork a l r =>
    change a ∉ combine (rootSet l) (rootSet r) at ht
    have hl : rootSet l ≠ {a} := fun h => ht (h ▸ singleton_present a (rootSet r))
    have hr : rootSet r ≠ {a} := by
      intro h; apply ht; rw [h,combine_comm]; apply singleton_present
    have needed : 1+q ≤ potential q a (rootSet l) + potential q a (rootSet r) := by
      by_cases il : a ∈ rootSet l <;> by_cases ir : a ∈ rootSet r
      · have hi := Finset.mem_inter.mpr ⟨il,ir⟩
        exact False.elim (ht (by simp [combine,show (rootSet l ∩ rootSet r).Nonempty from ⟨a,hi⟩,il,ir]))
      all_goals simp [potential,hl,hr,il,ir] <;> linarith
    have branch (u : History α) : potential q a (rootSet u) ≤ change a (color u) + budget q u :=
      (arriving hq h1 a (color u) _).trans (add_le_add_left (potential_le_budget hq h1 hcrit u) _)
    exact mul_le_mul_of_nonneg_left (needed.trans (add_le_add (branch l) (branch r))) hq

/-- A finite binary history that transmits the wrong singleton when viewed from
a false parent. Its incoming change is included in the cost identity below. -/
def wrongBlock : ℕ → History Bool
  | 0 => .leaf true
  | n+1 => .fork false (wrongBlock n) (.fork false (.leaf false) (wrongBlock n))

theorem block_set (n : ℕ) : rootSet (wrongBlock n) = {true} := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [wrongBlock,rootSet,ih]
    decide

theorem block_cost (q : ℝ) (n : ℕ) :
    change false (color (wrongBlock n)) + budget q (wrongBlock n) = (q*(1+q))^n := by
  induction n with
  | zero => simp [wrongBlock,color,change,budget]
  | succ n ih =>
    let b := wrongBlock n
    let x := change false (color b) + budget q b
    change 0 + q * (x + (0 + q * (0 + 0 + x))) = _
    have hx : x = (q*(1+q))^n := ih
    rw [hx,pow_succ]
    ring

def ambiguous (n : ℕ) : History Bool := .fork false (.leaf false) (wrongBlock n)

theorem ambiguous_set (n : ℕ) : rootSet (ambiguous n) ≠ {color (ambiguous n)} := by
  simp only [ambiguous,rootSet,color,block_set]; decide

theorem ambiguous_cost (q : ℝ) (n : ℕ) :
    budget q (ambiguous n) = q*(q*(1+q))^n := by
  simp only [ambiguous,budget,color,change,if_pos rfl,zero_add]
  simpa [change] using congrArg (fun x : ℝ => q*x) (block_cost q n)

theorem radii_attained (q : ℝ) :
    (∃ t : History Bool, rootSet t ≠ {color t} ∧ budget q t = q) ∧
    (∃ t : History Bool, color t ∉ rootSet t ∧ budget q t = q*(1+q)) := by
  constructor
  · exact ⟨ambiguous 0,ambiguous_set 0,by simp [ambiguous_cost]⟩
  · refine ⟨wrongBlock 1, ?_, ?_⟩
    · rw [block_set]; decide
    · simp [wrongBlock,color,change,budget]

theorem subcritical (hq : 0 ≤ q) (hc : q*(1+q)<1) {b : ℝ} (hb : 0 < b) :
    ∃ t : History Bool, budget q t < b ∧ rootSet t ≠ {color t} := by
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hb hc
  refine ⟨ambiguous n, ?_, ambiguous_set n⟩
  rw [ambiguous_cost]
  have h1 : q ≤ 1 := by nlinarith [sq_nonneg q]
  exact (mul_le_of_le_one_left (pow_nonneg (mul_nonneg hq (by linarith)) n) h1).trans_lt hn

noncomputable def golden : ℝ := (Real.sqrt 5 - 1)/2

theorem golden_properties : 0 < golden ∧ golden < 1 ∧ golden*(1+golden) = 1 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have hp := Real.sqrt_nonneg (5 : ℝ)
  unfold golden
  constructor
  · nlinarith
  constructor <;> nlinarith

/-- Necessary and sufficient condition for a positive uniform safety radius.
The lower direction already holds using two labels. -/
theorem sharp_threshold (hq : 0 ≤ q) (h1 : q ≤ 1) :
    (∃ b : ℝ, 0 < b ∧ ∀ t : History Bool, budget q t < b → rootSet t = {color t})
      ↔ golden ≤ q := by
  obtain ⟨g0,g1,ge⟩ := golden_properties
  constructor
  · rintro ⟨b,hb,hh⟩
    by_contra! lt
    have hc : q*(1+q)<1 := by nlinarith [mul_pos (sub_pos.mpr lt) (show 0 < 1+q+golden by linarith)]
    obtain ⟨t,ht,hn⟩ := subcritical hq hc hb
    exact hn (hh t ht)
  · intro l
    have hc : 1 ≤ q*(1+q) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr l) (show 0 ≤ 1+q+golden by linarith)]
    exact ⟨q,lt_of_lt_of_le g0 l,unique_of_budget_lt hq h1 hc⟩

end Fitch.Safety
