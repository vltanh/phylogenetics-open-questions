module
public import B1Count.Digits

public noncomputable section
namespace B1Count

private def pairs (d t : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (2^d)).product (Finset.range (2^d))).filter fun p =>
    (p.1 ||| p.2)=2^d-1 ∧ (p.1 &&& p.2)=t

private theorem mem_pairs {d t a b : ℕ} :
    (a,b) ∈ pairs d t ↔ a < 2^d ∧ b < 2^d ∧ (a ||| b)=2^d-1 ∧ (a &&& b)=t := by
  rw [pairs,Finset.mem_filter]
  constructor
  · rintro ⟨hp,ho,ha⟩
    obtain ⟨hA,hB⟩ := Finset.mem_product.mp hp
    exact ⟨Finset.mem_range.mp hA,Finset.mem_range.mp hB,ho,ha⟩
  · rintro ⟨hA,hB,ho,ha⟩
    exact ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hA,Finset.mem_range.mpr hB⟩,ho,ha⟩

private def appendBits (x y : ℕ) : (ℕ × ℕ) ↪ (ℕ × ℕ) where
  toFun p := (2*p.1+x,2*p.2+y)
  inj' := by
    rintro ⟨a,b⟩ ⟨c,d⟩ he
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    change 2*a+x=2*c+x at h₁
    change 2*b+y=2*d+y at h₂
    exact Prod.ext (by omega) (by omega)

private theorem mask_succ (d : ℕ) : 2^(d+1)-1=2*(2^d-1)+1 := by
  rw [pow_succ]
  have hp : 0 < (2^d : ℕ) := by positivity
  omega

private theorem kernel_bits {d t a b : ℕ} :
    (a,b) ∈ pairs (d+1) t ↔
      (a/2,b/2) ∈ pairs d (t/2) ∧
      (a%2 ||| b%2)=1 ∧ (a%2 &&& b%2)=t%2 := by
  have and_mod : (a &&& b)%2 = (a%2 &&& b%2) := Nat.and_mod_two_pow (n := 1)
  rw [mem_pairs, mem_pairs, mask_succ]
  have hA : a < 2^(d+1) ↔ a/2 < 2^d := by rw [pow_succ,Nat.div_lt_iff_lt_mul (by decide)]
  have hB : b < 2^(d+1) ↔ b/2 < 2^d := by rw [pow_succ,Nat.div_lt_iff_lt_mul (by decide)]
  rw [hA,hB, ← Nat.or_div_two, ← Nat.and_div_two, ← Nat.or_mod_two,← and_mod]
  constructor
  · rintro ⟨ha,hb,ho,he⟩
    exact ⟨⟨ha,hb,by rw [ho]; omega, by rw [he]⟩,
      by rw [ho]; omega, by rw [he]⟩
  · rintro ⟨⟨ha,hb,ho,he⟩,hom,hem⟩
    have h₁ := Nat.mod_add_div (a ||| b) 2
    have h₂ := Nat.mod_add_div (a &&& b) 2
    have ht := Nat.mod_add_div t 2
    exact ⟨ha,hb,by omega,by omega⟩

private theorem lift_mem {d t x y a b : ℕ} (hx : x < 2) (hy : y < 2) :
    (a,b) ∈ (pairs d (t/2)).map (appendBits x y) ↔
      (a/2,b/2) ∈ pairs d (t/2) ∧ a%2=x ∧ b%2=y := by
  constructor
  · intro hm
    obtain ⟨⟨u,v⟩, hp, eq⟩ := Finset.mem_map.mp hm
    change (2*u+x,2*v+y)=(a,b) at eq
    obtain ⟨ha,hb⟩ := Prod.mk.inj eq
    have h₁ : a/2=u := by omega
    have h₂ : b/2=v := by omega
    exact ⟨by simpa [h₁,h₂] using hp, by omega, by omega⟩
  · rintro ⟨hp,ha,hb⟩
    refine Finset.mem_map.mpr ⟨(a/2,b/2),hp,?_⟩
    change (2*(a/2)+x,2*(b/2)+y)=(a,b)
    exact Prod.ext (by omega) (by omega)

private theorem pairs_succ_even {d t : ℕ} (ht : t%2=0) :
    pairs (d+1) t = (pairs d (t/2)).map (appendBits 0 1) ∪
      (pairs d (t/2)).map (appendBits 1 0) := by
  ext ⟨a,b⟩
  rw [kernel_bits, Finset.mem_union, lift_mem (by decide) (by decide),
    lift_mem (by decide) (by decide),ht]
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;> simp [ha,hb]

private theorem pairs_succ_odd {d t : ℕ} (ht : t%2=1) :
    pairs (d+1) t = (pairs d (t/2)).map (appendBits 1 1) := by
  ext ⟨a,b⟩
  rw [kernel_bits, lift_mem (by decide) (by decide),ht]
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;> simp [ha,hb]

private theorem ordered_card {d t : ℕ} (ht : t < 2^d) :
    (pairs d t).card = 2^(d-popcount t) := by
  induction d generalizing t with
  | zero =>
    have hz : t=0 := by simpa using ht
    subst t
    rw [show pairs 0 0 = {(0,0)} by decide +kernel]
    simp [popcount,Nat.digits_zero]
  | succ d ih =>
    have hhalf : t/2 < 2^d :=
      (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa [pow_succ] using ht)
    have hp := popcount_pow_bound hhalf
    rcases Nat.mod_two_eq_zero_or_one t with he | ho
    · have hdis : Disjoint ((pairs d (t/2)).map (appendBits 0 1))
          ((pairs d (t/2)).map (appendBits 1 0)) := by
        apply Finset.disjoint_left.mpr
        rintro ⟨a,b⟩ hl hr
        have hl₀ := (lift_mem (d := d) (t := t) (by decide) (by decide)).mp hl
        have hr₀ := (lift_mem (d := d) (t := t) (by decide) (by decide)).mp hr
        omega
      rw [pairs_succ_even he,Finset.card_union_of_disjoint hdis,Finset.card_map,Finset.card_map,
        ih hhalf,popcount_div t,he,zero_add,show d+1-popcount (t/2)=d-popcount (t/2)+1 by omega,
        pow_succ,Nat.mul_two]
    · rw [pairs_succ_odd ho,Finset.card_map,ih hhalf,popcount_div t,ho]
      congr 1
      omega

private theorem sum_eq_or_and (a b : ℕ) : a+b = (a ||| b)+(a &&& b) := by
  induction b using Nat.div2Induction generalizing a with
  | ind b ih =>
    by_cases hb : b=0
    · simp [hb]
    · have hh := ih (Nat.pos_of_ne_zero hb) (a := a/2)
      have hor := Nat.mod_add_div (a ||| b) 2
      have han := Nat.mod_add_div (a &&& b) 2
      have hmod : (a &&& b)%2 = (a%2 &&& b%2) := Nat.and_mod_two_pow (n := 1)
      rw [Nat.or_div_two,Nat.or_mod_two] at hor
      rw [Nat.and_div_two,hmod] at han
      have low : a%2+b%2 = (a%2 ||| b%2)+(a%2 &&& b%2) := by
        rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
          rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;> simp [ha,hb]
      have ha := Nat.mod_add_div a 2
      have hb := Nat.mod_add_div b 2
      omega

private theorem popcount_full {d t : ℕ} (ht : t < 2^d) :
    popcount t = d ↔ t=2^d-1 := by
  induction d generalizing t with
  | zero =>
    have hz : t=0 := by simpa using ht
    simp [hz,popcount,Nat.digits_zero]
  | succ d ih =>
    have hhalf : t/2<2^d := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa [pow_succ] using ht)
    have hb := popcount_pow_bound hhalf
    have h := ih hhalf
    rw [popcount_div t, mask_succ]
    constructor
    · intro he
      have hm : t%2 < 2 := Nat.mod_lt _ (by decide)
      have hs : popcount (t/2)=d := by omega
      have hq := h.mp hs
      omega
    · intro he
      have hq : t/2=2^d-1 := by omega
      have hs := h.mpr hq
      omega

private def sortedPairs (d t : ℕ) : Finset (ℕ × ℕ) :=
  (pairs d t).filter fun p => p.1≤p.2

private theorem pair_swap {d t : ℕ} {p : ℕ × ℕ} :
    p.swap ∈ pairs d t ↔ p ∈ pairs d t := by
  cases p with
  | mk a b =>
    rw [Prod.swap, mem_pairs,mem_pairs,Nat.lor_comm b a,Nat.land_comm b a]
    tauto

private theorem sortedPairs_card {d t : ℕ} (ht : t < 2^d) :
    (sortedPairs d t).card = 2^(d-popcount t-1) := by
  classical
  let S := sortedPairs d t
  have hcount := ordered_card ht
  by_cases he : t=2^d-1
  · have hb := (popcount_full ht).2 he
    rw [hb] at hcount ⊢
    simp only [Nat.sub_self,Nat.zero_sub,pow_zero] at hcount ⊢
    have hmem : (t,t) ∈ pairs d t := mem_pairs.mpr ⟨ht,ht,by simp [he],by simp⟩
    have h : (t,t) ∈ S := Finset.mem_filter.mpr ⟨hmem,le_rfl⟩
    have h₁ := Finset.card_pos.mpr ⟨(t,t),h⟩
    have h₂ := Finset.card_le_card (show S ⊆ pairs d t from Finset.filter_subset _ _)
    change S.card = 1
    exact le_antisymm (h₂.trans (le_of_eq hcount)) h₁
  · have hne (p : ℕ×ℕ) (hp : p ∈ pairs d t) : p.1≠p.2 := by
      rcases p with ⟨a,b⟩
      intro he'
      change a=b at he'
      subst b
      obtain ⟨_,_,ho,ha⟩ := mem_pairs.mp hp
      simp at ho ha
      exact he (ha.symm.trans ho)
    have hset : pairs d t = S ∪ S.image Prod.swap := by
      ext p
      rw [Finset.mem_union, Finset.mem_image]
      constructor
      · intro hp
        by_cases hl : p.1≤p.2
        · exact Or.inl (Finset.mem_filter.mpr ⟨hp,hl⟩)
        · exact Or.inr ⟨p.swap,Finset.mem_filter.mpr ⟨pair_swap.mpr hp, by
                change p.2≤p.1
                omega⟩,Prod.swap_swap _⟩
      · rintro (hp | ⟨q,hq,rfl⟩)
        · exact (Finset.mem_filter.mp hp).1
        · exact pair_swap.mpr (Finset.mem_filter.mp hq).1
    have hd : Disjoint S (S.image Prod.swap) := by
      apply Finset.disjoint_left.mpr
      intro p hp h'
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp h'
      have h₁ := (Finset.mem_filter.mp hp).2
      have h₂ := (Finset.mem_filter.mp hq).2
      have he' := hne q (Finset.mem_filter.mp hq).1
      change q.2≤q.1 at h₁
      exact he' (le_antisymm h₂ h₁)
    rw [hset,Finset.card_union_of_disjoint hd,Finset.card_image_of_injective
      _ Prod.swap_injective] at hcount
    have hn := popcount_pow_bound ht
    have hg : popcount t ≠ d := fun h => he ((popcount_full ht).1 h)
    have hq : d-popcount t = (d-popcount t-1)+1 := by omega
    rw [hq,pow_succ,Nat.mul_two] at hcount
    change S.card = _
    omega

private theorem normalized_size {n : ℕ} (hn : 2≤n) :
    2^(h n)+remainder n=n-1 ∧ remainder n<2^(h n) := by
  have hlo : 2^(h n)≤n-1 := Nat.pow_log_le_self 2 (by omega)
  have hhi : n-1<2^(h n+1) := Nat.lt_pow_succ_log_self (by decide) (n-1)
  rw [pow_succ] at hhi
  unfold remainder
  omega

private theorem sums_of_pairs {n a b : ℕ} (hn : 2≤n) (hp : (a,b) ∈ pairs (h n) (remainder n)) :
    a+b+2=n := by
  obtain ⟨_,_,ho,ha⟩ := mem_pairs.mp hp
  have hs := sum_eq_or_and a b
  rw [ho,ha] at hs
  have hp := (normalized_size hn).1
  have hpow : 0 < (2^(h n) : ℕ) := by positivity
  omega

private theorem split_image (n : ℕ) (hn : 2≤n) :
    splits n = (sortedPairs (h n) (remainder n)).image (fun p => p.1+1) := by
  classical
  ext i
  constructor
  · intro hi
    have ha : allowed n i (n-i) := (Finset.mem_filter.mp hi).2
    obtain ⟨hl,hu,hs,ho,ha⟩ := ha
    let a := i-1
    let b := n-i-1
    have h₂ : a ||| b = 2^(h n)-1 := ho
    have hA := Nat.left_le_or (n := a) (m := b)
    have hB := Nat.right_le_or (n := a) (m := b)
    rw [h₂] at hA hB
    have hpow : 0 < (2^(h n) : ℕ) := by positivity
    refine Finset.mem_image.mpr ⟨(a,b),Finset.mem_filter.mpr ⟨?_ ,?_⟩,?_⟩
    · exact mem_pairs.mpr ⟨by omega,by omega,ho,ha⟩
    · change a≤b
      dsimp [a,b]
      omega
    · change a+1=i
      dsimp [a]
      omega
  · intro hi
    obtain ⟨⟨a,b⟩, hp, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨hp,hab⟩ := Finset.mem_filter.mp hp
    have hsum := sums_of_pairs hn hp
    have he : n-(a+1)=b+1 := by omega
    obtain ⟨_,_,ho,ha⟩ := mem_pairs.mp hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    rw [he]
    exact ⟨by omega,by omega,by omega,by simpa using ho,by simpa using ha⟩

theorem split_count (n : ℕ) (hn : 2≤n) :
    (splits n).card = 2^(freeBits n-1) := by
  classical
  rw [split_image n hn,Finset.card_image_of_injOn]
  · exact sortedPairs_card (normalized_size hn).2
  · rintro ⟨a,b⟩ hp ⟨c,d⟩ hq he
    have ha := sums_of_pairs hn (Finset.mem_filter.mp hp).1
    have hb := sums_of_pairs hn (Finset.mem_filter.mp hq).1
    change a+1=c+1 at he
    exact Prod.ext (by omega) (by omega)

@[expose] def carry (a b k : ℕ) : ℕ :=
  (a+b+1)/2^k-a/2^k-b/2^k

private theorem first_carry (a b : ℕ) :
    carry a b 1 = 1 ↔ (a ||| b)%2=1 := by
  unfold carry
  rw [pow_one,Nat.or_mod_two]
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
    simp [ha,hb] <;> omega

private theorem carry_shift {a b : ℕ} (h : carry a b 1=1) (k : ℕ) :
    carry a b (k+1)=carry (a/2) (b/2) k := by
  have he : (a+b+1)/2=a/2+b/2+1 := by
    unfold carry at h
    rw [pow_one] at h
    omega
  unfold carry
  rw [show 2^(k+1)=2*2^k by rw [pow_succ,mul_comm]]
  simp only [← Nat.div_div_eq_div_mul,he]

/-- An initial carry of one propagates through all occupied positions exactly
when the bitwise union fills their mask. -/
theorem full_carry_pattern {a b d : ℕ} (ha : a<2^d) (hb : b<2^d) :
    (∀ k, carry a b k = if k≤d then 1 else 0) ↔
      (a ||| b)=2^d-1 := by
  induction d generalizing a b with
  | zero =>
    have he : a=0 ∧ b=0 := by simpa using And.intro ha hb
    obtain ⟨rfl,rfl⟩ := he
    simp only [Nat.zero_or,pow_zero,Nat.sub_self]
    constructor
    · intro _
      trivial
    · intro _ k
      cases k with
      | zero => decide
      | succ k =>
        have hp : 1 < (2^(k+1) : ℕ) := by
          rw [pow_succ]
          have hh : 0 < (2^k : ℕ) := by positivity
          omega
        simp [carry,Nat.div_eq_of_lt hp]
  | succ d ih =>
    have ha' : a/2<2^d := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa [pow_succ] using ha)
    have hb' : b/2<2^d := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa [pow_succ] using hb)
    have hi := ih ha' hb'
    constructor
    · intro h
      have h₁ : carry a b 1=1 := by simpa using h 1
      have h₂ := (first_carry a b).mp h₁
      have hnext : ∀ k, carry (a/2) (b/2) k = if k≤d then 1 else 0 := by
        intro k
        rw [← carry_shift h₁]
        simpa using h (k+1)
      have hq := hi.mp hnext
      have hsplit := Nat.mod_add_div (a ||| b) 2
      rw [Nat.or_div_two,hq,h₂] at hsplit
      rw [mask_succ]
      omega
    · intro h k
      have h₁ : carry a b 1=1 := (first_carry a b).mpr (by rw [h,mask_succ]; omega)
      have hh : (a/2 ||| b/2)=2^d-1 := by rw [← Nat.or_div_two,h,mask_succ]; omega
      cases k with
      | zero => simp [carry] <;> omega
      | succ k => simpa [carry_shift h₁] using (hi.mpr hh) k

end B1Count
