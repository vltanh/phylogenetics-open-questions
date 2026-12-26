module
public import GridSampling.Fees

/-! Bounds from column counts and the self scores of the input letters. -/
@[expose] public noncomputable section
namespace GridSampling
open Letter

abbrev pair (a b : Letter) : Col := (some a, some b)
abbrev hits (z : Alignment) (a b : Letter) := z.count (pair a b)
def bonus (m : Bool) (aa ab ba bb : ℕ) : ℕ :=
  if m then 10*aa + 2*(ab+ba) + 25*bb else aa+bb

theorem caps (z : Alignment) :
    hits z A A + hits z A B ≤ (Ls z).count A ∧
    hits z A A + hits z B A ≤ (Rs z).count A ∧
    hits z B B + hits z B A ≤ (Ls z).count B ∧
    hits z B B + hits z A B ≤ (Rs z).count B := by
  induction z with
  | nil => simp [Ls,Rs,hits]
  | cons c z ih =>
    rcases c with ⟨_ | a,_ | b⟩ <;> try cases a
    all_goals try cases b
    all_goals simp [Ls,Rs,hits,pair] at *
    all_goals omega

theorem raw_cap (m : Bool) (z : Alignment) :
    2*raw m z ≤ base m (Ls z) + base m (Rs z) +
      2*bonus m (hits z A A) (hits z A B) (hits z B A) (hits z B B) := by
  induction z with
  | nil => cases m <;> simp [bonus,Ls,Rs,hits,base,raw]
  | cons c z ih =>
    rcases c with ⟨_ | a,_ | b⟩ <;> try cases a
    all_goals try cases b
    all_goals cases m <;>
      simp [bonus,Ls,Rs,hits,pair,reward,credit,pamPair,pam,«matches»] at *
    all_goals omega

def worth (w : List Letter) := (w.map (fun a => pam a a)).sum
@[simp] theorem worth_cons (c : Letter) (w : List Letter) :
    worth (c::w) = pam c c + worth w := by simp [worth]
@[simp] theorem worth_app (u v : List Letter) :
    worth (u++v) = worth u + worth v := by simp [worth]

theorem loss_cap (z : Alignment) :
    2*raw true z + (Ls z).length ≤ worth (Ls z) + worth (Rs z) + eqs z := by
  induction z with
  | nil => simp [raw,Ls,Rs,worth,eqs]
  | cons c z ih =>
    rw [show eqs (c::z) = «matches» c + eqs z by simp [eqs]]
    rcases c with ⟨_ | a,_ | b⟩ <;> try cases a
    all_goals try cases b
    all_goals simp [Ls,Rs,reward,pamPair,pam,«matches»] at *
    all_goals omega

theorem guard_AB {w : List Letter} (h : Guard w) :
    w.count A = 0 ∧ w.count B = 0 := by
  constructor <;> rw [List.count_eq_zero] <;> intro e <;> simpa using h _ e

theorem guard_only {z : Alignment} {w : List Letter} (hl : Ls z = w) (hr : Rs z = w)
    (hg : Guard w) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (m a b : Bool) :
    net m x y z a b ≤ base m w := by
  apply (net_le hx hy m z a b).trans
  have cap := raw_cap m z
  have counts := caps z
  obtain ⟨ca,cb⟩ := guard_AB hg
  rw [hl,hr] at cap
  rw [hl,hr,ca,cb] at counts
  suffices raw m z ≤ base m w by exact_mod_cast this
  cases m <;> simp only [bonus,Bool.false_eq_true,ite_false,ite_true] at cap <;> omega

theorem guard_parts {U : ℕ} {d e : List Letter} (h : delimiter U = d ++ D::e) :
    Guard d ∧ Guard e := by
  have hg : Guard (delimiter U) := by
    intro c hc
    simp [delimiter,List.mem_flatten] at hc
    grind
  rw [h] at hg
  exact ⟨fun c hc => hg c (by simp [hc]), fun c hc => hg c (by simp [hc])⟩
end GridSampling
