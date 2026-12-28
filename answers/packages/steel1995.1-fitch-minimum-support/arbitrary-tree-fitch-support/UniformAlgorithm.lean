module
public import CappedProfiles
public import ProfileBounds
public import PhaseBoundary

@[expose] public section
namespace FitchExtremum.Profiles
open Finset

/-- Every coordinate of a capped profile has a universal integer power bound. -/
theorem cap_magnitude (r p : ℕ) (hp : 0<p) (room : 2*p≤r+1) (t : Shape) (i : Fin r) :
    (cap r t i)^p ≤ 2^(p-1)*leaves t := by
  obtain ⟨u,k,plan,size,cost⟩ := power_witness r p hp room t 1 le_rfl hp
  have c := cap_le_plan r t i plan (by omega)
  exact (Nat.pow_le_pow_left c p).trans (by simpa using cost)

private theorem power_count {M r p n : ℕ} (m : 3≤M) (hp : 0<p) (gap : r≤2*p)
    (budget : M^p ≤ 2^(p-1)*n) : (M+r-1).choose r ≤ n^2 := by
  let d := 2*p-r
  have span : r+d=2*p := by dsimp [d]; omega
  have mult : 2^d ≤ M^d := Nat.pow_le_pow_left (by omega) d
  have b := profile_binomial M m r
  have scaled : (2^(2*p))*((M+r-1).choose r) ≤ 3*M^(2*p) := calc
    _ = (2^r*(M+r-1).choose r)*2^d := by rw [←span,pow_add]; ring
    _ ≤ (3*M^r)*M^d := Nat.mul_le_mul b mult
    _ = _ := by rw [←span,pow_add]; ring
  have double : (2^(p-1)*n)^2*4 = 2^(2*p)*n^2 := by
    obtain ⟨q,rfl⟩ : ∃q,p=q+1 := ⟨p-1,by omega⟩
    rw [show 2*(q+1)=q+q+2 by omega,pow_add,pow_add]
    simp only [Nat.add_sub_cancel, Nat.reducePow]
    ring
  have sq := Nat.pow_le_pow_left budget 2
  have step : M^(2*p)=(M^p)^2 := by rw [←pow_mul,Nat.mul_comm]
  apply Nat.le_of_mul_le_mul_left (c:=2^(2*p)) _ (by positivity)
  calc
    _ ≤ 3*M^(2*p) := scaled
    _ ≤ (2^(p-1)*n)^2*4 := by rw [step]; omega
    _ = _ := double

private theorem alphabet_small (r : ℕ) : r+1 ≤ boundary r := by
  have a := Nat.lt_two_pow_self (n:=r/2)
  have b := Nat.lt_two_pow_self (n:=(r+1)/2)
  unfold boundary
  omega

/-- Each table row contains at most n² distinct capped profiles whenever
the algorithm needs enumeration on an n-leaf input. The bound is uniform in r. -/
theorem quadratic_table (r n : ℕ) (hr : 0<r) (enumerate : boundary r≤n)
    (m : ℕ) (size : m≤n) : (capTable r m).card ≤ n^2 := by
  let p := (r+1)/2
  have hp : 0<p := by dsimp [p]; omega
  have room : 2*p≤r+1 := by dsimp [p]; omega
  have gap : r≤2*p := by dsimp [p]; omega
  let T := capTable r m
  by_cases ne : T.Nonempty
  · let zero : Fin r := ⟨0,hr⟩
    let M := T.sup (fun f => f zero)
    obtain ⟨f,hf,att⟩ := sup_mem_of_nonempty (f:=fun f:Profile r => f zero) ne
    obtain ⟨t,sz,et⟩ := (cap_table_iff r m f).mp hf
    have capM : M^p ≤ 2^(p-1)*n := by
      change (T.sup _)^p ≤ _
      rw [←att,←et]
      exact (cap_magnitude r p hp room t zero).trans (Nat.mul_le_mul_left _ (sz ▸ size))
    have ordered (g) (hg:g∈T) : Antitone g := by
      obtain ⟨u,_,eu⟩ := (cap_table_iff r m g).mp hg
      rw [←eu]; exact cap_antitone ..
    have bounds (g) (hg:g∈T) (i:Fin r) : 0<g i ∧ g i≤M := by
      obtain ⟨u,_,eu⟩ := (cap_table_iff r m g).mp hg
      exact ⟨eu ▸ cap_pos r u i,(ordered g hg (show zero ≤ i from Nat.zero_le _)).trans
        (le_sup (f:=fun f => f zero) hg)⟩
    by_cases many : 3≤M
    · exact (ordered_profile_count T ordered bounds).trans (power_count many hp gap capM)
    · have count := ordered_profile_count (M:=2) T ordered (fun g hg i =>
        ⟨(bounds g hg i).1, (bounds g hg i).2.trans (by omega)⟩)
      have e : 2+r-1=r+1 := by omega
      rw [e,Nat.choose_succ_self_right] at count
      have rn := (alphabet_small r).trans enumerate
      exact count.trans (rn.trans (by nlinarith [Nat.zero_le ((n-1)^2),Nat.sub_add_cancel (show 1≤n by omega)]))
  · have empty : T=∅ := not_nonempty_iff_eq_empty.mp ne
    change T.card ≤ _
    simp [empty]

end FitchExtremum.Profiles
