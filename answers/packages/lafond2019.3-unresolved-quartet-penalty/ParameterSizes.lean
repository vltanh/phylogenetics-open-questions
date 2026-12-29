module
public import PhysicalBallots

@[expose] public section
namespace QuartetPenalty
open Finset

def corrections {n m:ℕ} (V:Fin m→Equiv.Perm (Fin n)) :ℕ :=
  ∑e:pairs (n*n+n),(correction V e).natAbs

theorem copies_eq {n m:ℕ} (B:ℕ) (V:Fin m→Equiv.Perm (Fin n)) :
    copies B V=B+corrections V:=by
  unfold copies;rw [Fintype.sum_option];rfl

def chooseBase {n m:ℕ} (V:Fin m→Equiv.Perm (Fin n)) (p:ℚ):ℕ:=
  max (max 1 m) (max ⌈((corrections V:ℚ)+1)/(2*p)⌉₊ ⌈((n*n:ℕ)+1)/(1-2*p)⌉₊)

def chooseClones {n m:ℕ} (V:Fin m→Equiv.Perm (Fin n)) (p:ℚ):ℕ:=
  2*copies (chooseBase V p) V*(n*(n*n)+(pairs n).card)+1

/-- Complete threshold for actual source ballots and actual expanded strict
ballots. All padding parameters are concrete functions of the instance. -/
theorem strict_to_weak {n m:ℕ} (V:Fin m→Equiv.Perm (Fin n)) (p K:ℚ) (positive:0<p) (small:p<1/2):
    let B:=chooseBase V p
    let F:=copies B V
    let M:=chooseClones V p
    ∃hM:0<M,
      (∃a v,physicalScore hM B V p a v≤
        2*(withinBase (n*n) M F p+(overhead n F p B M+(pairs n).card*(F-m)+2*K))) ↔
      ∃ord,mistakes V ord≤K := by
  dsimp only
  let B:=chooseBase V p
  let F:=copies B V
  let M:=chooseClones V p
  change ∃hM:0<M,(∃a v,physicalScore hM B V p a v≤_) ↔ _
  have hM:0<M:=by dsimp [M,chooseClones];omega
  refine ⟨hM,?_⟩
  have sz:F=B+corrections V:=copies_eq B V
  have posB:1≤B:=(le_max_left _ _).trans (le_max_left _ _)
  have sizeM:m≤B:=(le_max_right _ _).trans (le_max_left _ _)
  have lowT:(corrections V:ℚ)+1≤(B:ℚ)*(2*p):=by
    apply (div_le_iff₀ (by linarith only [positive])).mp
    apply (Nat.le_ceil _).trans
    exact_mod_cast (show ⌈((corrections V:ℚ)+1)/(2*p)⌉₊≤B from (le_max_left _ _).trans (le_max_right _ _))
  have lowS:((n*n:ℕ):ℚ)+1≤(B:ℚ)*(1-2*p):=by
    apply (div_le_iff₀ (by linarith only [small])).mp
    apply (Nat.le_ceil _).trans
    exact_mod_cast (show ⌈((n*n:ℕ)+1)/(1-2*p)⌉₊≤B from (le_max_right _ _).trans (le_max_right _ _))
  have bf:(B:ℚ)≤F:=by exact_mod_cast (show B≤F by omega)
  have oneF:(1:ℚ)≤F:=by exact_mod_cast (show 1≤F by omega)
  have add:(F:ℚ)=(B:ℚ)+corrections V:=by exact_mod_cast sz
  have room:((n*n:ℕ):ℚ)+1≤F-2*p*F:=by
    nlinarith only [lowS,mul_nonneg (sub_nonneg.mpr bf) (show 0≤1-2*p by linarith)]
  have base:1≤2*(B:ℚ):=by exact_mod_cast (show 1≤2*B by omega)
  have tie:1≤2*p*F-((F:ℚ)-B):=by
    nlinarith only [lowT,add,mul_nonneg (sub_nonneg.mpr bf) positive.le]
  have low:2*p*F≤F:=by linarith only [room,Nat.cast_nonneg (α:=ℚ) (n*n)]
  have large:((n*n:ℕ):ℚ)≤F:=by nlinarith only [room,mul_nonneg positive.le (show 0≤(F:ℚ) by positivity)]
  have dom:2*(F:ℚ)*n*(n*n:ℕ)+2*F*(pairs n).card<M :=by
    dsimp [M,chooseClones,F,B];push_cast;ring_nf;linarith
  have physical:=physical_threshold (M:=M) (F:ℚ) p B K V positive.le (by linarith) low large
    (by exact_mod_cast (show m≤F by omega)) room base tie hM dom
  rw [←physical]
  constructor <;> rintro ⟨a,v,le⟩ <;> refine ⟨a,v,?_⟩
  · rw [physical_score_eq] at le;linarith only [le]
  · rw [physical_score_eq];linarith only [le]

end QuartetPenalty
