module
public import ProjectedWavefront.Defs
@[expose] public section
noncomputable section
namespace ProjectedWavefront

def natCredit (l r gL gR : Nat) := (l-r)*gR + (r-l)*gL

@[simp] lemma natCredit_zero_left (r gL gR : Nat) : natCredit 0 r gL gR = r*gL := by
  simp [natCredit]
@[simp] lemma natCredit_zero_right (l gL gR : Nat) : natCredit l 0 gL gR = l*gR := by
  simp [natCredit]
@[simp] lemma natCredit_succ (l r gL gR : Nat) :
    natCredit (l+1) (r+1) gL gR = natCredit l r gL gR := by simp [natCredit]

lemma natCredit_left (l r gL gR : Nat) :
    natCredit l r gL gR ≤ natCredit (l+1) r gL gR + gL := by
  by_cases h : l < r
  · have h₁ : l-r = 0 := by omega
    have h₂ : l+1-r = 0 := by omega
    have h₃ : r-l = (r-(l+1))+1 := by omega
    simp only [natCredit,h₁,h₂,h₃,Nat.zero_mul,zero_add,Nat.add_mul,one_mul]
    omega
  · have h₁ : r-l = 0 := by omega
    have h₂ : r-(l+1) = 0 := by omega
    have h₃ : l+1-r = (l-r)+1 := by omega
    simp only [natCredit,h₁,h₂,h₃,Nat.zero_mul,add_zero,Nat.add_mul,one_mul]
    omega

lemma natCredit_right (l r gL gR : Nat) :
    natCredit l r gL gR ≤ natCredit l (r+1) gL gR + gR := by
  simpa only [natCredit,Nat.add_comm] using natCredit_left r l gR gL

def clipNat (pending : Nat) (v : Option α) := if pending = 0 then v else none
def nextNat (pending : Nat) (v : Option α) := if v.isSome then pending-1 else pending

lemma nat_column_credit (d : Price α) (gL gR : Nat) (hd : zeroDiag d)
    (hL : ∀ a, d (some a) none = gL) (hR : ∀ a, d none (some a) = gR)
    (l r : Nat) (x y : Option α) :
    d (clipNat l x) (clipNat r y) + natCredit (nextNat l x) (nextNat r y) gL gR ≤
      d x y + natCredit l r gL gR := by
  change ∀ x, d x x = 0 at hd
  cases l with
  | zero =>
    cases r with
    | zero => cases x <;> cases y <;> simp [clipNat,nextNat,hd]
    | succ r =>
      cases x <;> cases y <;>
        simp [clipNat,nextNat,hd,hL,hR,Nat.add_mul] <;> omega
  | succ l =>
    cases r with
    | zero =>
      cases x <;> cases y <;>
        simp [clipNat,nextNat,hd,hL,hR,Nat.add_mul] <;> omega
    | succ r =>
      cases x with
      | none =>
        cases y with
        | none => simp [clipNat,nextNat,hd]
        | some b =>
          simpa [clipNat,nextNat,hd,hR,Nat.add_comm] using natCredit_right (l+1) r gL gR
      | some a =>
        cases y with
        | none =>
          simpa [clipNat,nextNat,hd,hL,Nat.add_comm] using natCredit_left l (r+1) gL gR
        | some b =>
          simp [clipNat,nextNat,hd]

lemma gap_constants (d : Price α) (hc : sides d) :
    ∃ gL gR, (∀ a, d (some a) none = gL) ∧ (∀ a, d none (some a) = gR) := by
  by_cases h : Nonempty α
  · let a := Classical.choice h
    exact ⟨d (some a) none,d none (some a),fun b => hc.1 b a,fun b => hc.2 b a⟩
  · exact ⟨0,0,fun a => (h ⟨a⟩).elim,fun a => (h ⟨a⟩).elim⟩

end ProjectedWavefront
