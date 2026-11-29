module
public import SupportPlans

@[expose] public section
namespace FitchExtremum
open Finset

/-- A support witness with a quantitative cost bound for each of the first p caps.
All quantities in the bound are integers. -/
theorem power_witness (r p : ℕ) (hp : 0<p) (alphabet : 2*p  ≤  r+1) (t : Shape)
    (i : ℕ) (hi : 1 ≤ i) (ip : i ≤ p) : ∃ u k, Plan r t u k ∧ u ≤ i ∧
      2^(i-1)*k^p  ≤  2^(p-1)*leaves t := by
  induction t generalizing i with
  | tip =>
    exact ⟨1,1,.tip,hi,by simpa [leaves] using
      (Nat.pow_le_pow_right (n:=2) (by decide) (show i-1 ≤ p-1 by omega))⟩
  | fork l s il ir =>
    by_cases first : i=1
    · obtain ⟨u,k,pl,lu,cl⟩ := il p hp le_rfl
      obtain ⟨v,j,pr,rv,cr⟩ := ir p hp le_rfl
      have pos : 0 < 2^(p-1) := by positivity
      have lp : k^p  ≤  leaves l := Nat.le_of_mul_le_mul_left cl pos
      have rp : j^p  ≤  leaves s := Nat.le_of_mul_le_mul_left cr pos
      refine ⟨_,_,.both pl pr,by omega,?_⟩
      simp only [first,Nat.sub_self,pow_zero,one_mul,leaves]
      exact (add_pow_le (Nat.zero_le k) (Nat.zero_le j) p).trans
        (Nat.mul_le_mul_left _ (Nat.add_le_add lp rp))
    · obtain ⟨u,k,pl,lu,cl⟩ := il (i-1) (by omega) (by omega)
      obtain ⟨v,j,pr,rv,cr⟩ := ir (i-1) (by omega) (by omega)
      have diff : i-1=(i-1-1)+1 := by omega
      have both := Nat.add_le_add cl cr
      rw [←Nat.mul_add] at both
      rcases le_total k j with le|le
      · refine ⟨_,_,.left pl (by omega),by omega,?_⟩
        have powle := Nat.mul_le_mul_left (2^(i-1-1)) (Nat.pow_le_pow_left le p)
        rw [diff,pow_succ,leaves]
        nlinarith only [both,powle]
      · refine ⟨_,_,.right pr (by omega),by omega,?_⟩
        have powle := Nat.mul_le_mul_left (2^(i-1-1)) (Nat.pow_le_pow_left le p)
        rw [diff,pow_succ,leaves]
        nlinarith only [both,powle]

/-- Strictly increasing positions encode the successive entries of a weakly decreasing profile. -/
theorem ordered_profile_count {r M : ℕ} (T : Finset (Fin r → ℕ))
    (order : ∀ f ∈ T, Antitone f) (range' : ∀ f ∈ T, ∀ i, 0<f i ∧ f i ≤ M) :
    T.card  ≤  (M+r-1).choose r := by
  classical
  let code (f : Fin r → ℕ) (i : Fin r) := M-f i+i.val
  let imageCode (f : Fin r → ℕ) := univ.image (code f)
  have increasing (f) (hf : f∈T) : StrictMono (code f) := by
    intro i j h
    have := order f hf (le_of_lt h)
    change i.val < j.val at h
    dsimp [code]
    omega
  have belongs (f) (hf : f∈T) : imageCode f ∈ (range (M+r-1)).powersetCard r := by
    apply mem_powersetCard.mpr
    constructor
    · intro k hk
      obtain ⟨i,_,rfl⟩ := mem_image.mp hk
      apply mem_range.mpr
      have := range' f hf i
      have := i.isLt
      dsimp [code]; omega
    · change (univ.image (code f)).card = r
      rw [card_image_of_injective _ (increasing f hf).injective,card_univ,Fintype.card_fin]
  have inj : (T : Set (Fin r→ℕ)).InjOn imageCode := by
    intro f hf g hg h
    have ranges : Set.range (code f) = Set.range (code g) := by
      simpa [imageCode] using congrArg (fun S:Finset ℕ => (S:Set ℕ)) h
    have e := (StrictMono.range_inj_of_wellFoundedLT (increasing f hf) (increasing g hg)).mp ranges
    funext i
    have eq := congrFun e i
    dsimp [code] at eq
    have := range' f hf i
    have := range' g hg i
    omega
  simpa only [card_powersetCard,card_range] using card_le_card_of_injOn imageCode belongs inj

/-- A uniform geometric bound on combinations with repetition, including small r. -/
theorem profile_binomial (M : ℕ) (three : 3 ≤ M) (r : ℕ) :
    2^r*(M+r-1).choose r  ≤  3*M^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    by_cases small : r<3
    · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le three
      interval_cases r
      · simp
      · have h := Nat.ascFactorial_eq_factorial_mul_choose' (3+w) 2
        norm_num [Nat.ascFactorial_succ,Nat.factorial] at h ⊢
        nlinarith
      · have h := Nat.ascFactorial_eq_factorial_mul_choose' (3+w) 3
        norm_num [Nat.ascFactorial_succ,Nat.factorial] at h ⊢
        nlinarith [Nat.zero_le (w^3)]
    · have h := Nat.add_one_mul_choose_eq (M+r-1) r
      have e : M+r-1+1=M+r := by omega
      have e' : M+(r+1)-1=M+r := by omega
      rw [e] at h
      rw [e',pow_succ,pow_succ]
      apply Nat.le_of_mul_le_mul_right (c:=(r+1))
      · calc
          _ = 2^r * (2*(M+r)) * (M+r-1).choose r := by rw [show
                2^r*2*(M+r).choose (r+1)*(r+1) =
                  2^r*2*((M+r).choose (r+1)*(r+1)) by ring,←h]; ring
          _  ≤  2^r * ((r+1)*M) * (M+r-1).choose r := by
            apply Nat.mul_le_mul_right
            apply Nat.mul_le_mul_left
            obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le three
            obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le (show 3≤r by omega)
            nlinarith [Nat.zero_le (w*v)]
          _ = (2^r*(M+r-1).choose r)*M*(r+1) := by ring
          _  ≤  (3*M^r)*M*(r+1) := by gcongr
          _ = _ := by ring
      · omega

end FitchExtremum
