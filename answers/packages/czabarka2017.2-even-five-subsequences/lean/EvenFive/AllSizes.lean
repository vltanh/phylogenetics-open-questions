import EvenFive.Extremizers

/-!
Finite E5 extremality at every host size. This is a source-reviewed Lean draft,
not an elaborated or kernel-checked proof. All parent/child comparisons are
made on the primitive RTree datatype, without an assumed optimality axiom.
-/
namespace EvenFive
open RTree

/-- A recursively size-balanced tree, the ordered representative of Eₙ. -/
def IsEven : RTree → Prop
  | .leaf => True
  | .node l r =>
      (leaves l ≤ leaves r+1 ∧ leaves r ≤ leaves l+1) ∧ IsEven l ∧ IsEven r

/-- All five-leaf extremizers: only four-leaf terminal trees are free. -/
def BalancedFromFive : RTree → Prop
  | .leaf => True
  | .node l r =>
      (5≤leaves l+leaves r →
        leaves l ≤ leaves r+1 ∧ leaves r ≤ leaves l+1) ∧
      BalancedFromFive l ∧ BalancedFromFive r

theorem BalancedFromFive.small (t : RTree) (h : leaves t≤4) :
    BalancedFromFive t := by
  induction t with
  | leaf => trivial
  | node l r ihl ihr =>
      refine ⟨?_, ihl (by have := leaves_pos r; simp only [leaves] at h; omega),
        ihr (by have := leaves_pos l; simp only [leaves] at h; omega)⟩
      intro hn
      simp only [leaves] at h
      omega

theorem gap_comm (a b : ℕ) : G a b=G b a := by
  unfold G
  ring

private theorem near_balanced_pairs (a b c d : ℕ)
    (heq : a+b=c+d)
    (hab : a≤b+1 ∧ b≤a+1)
    (hcd : c≤d+1 ∧ d≤c+1) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  omega

/-- The exact multiplicative gap identity used to exclude every genuinely
unequal split. It holds even when a,b are not size-balanced. -/
theorem gap_product_identity (a b : ℕ) :
    (a:ℚ)*(b:ℚ)*((a:ℚ)-(b:ℚ))^2 -
      (((a+b:ℕ):ℚ)^2-4) =
      ((a:ℚ)*(b:ℚ)-1)*(((a:ℚ)-(b:ℚ))^2-4) := by
  push_cast
  ring

private theorem gap_unbalanced_lower (a b : ℕ)
    (ha : 0<a) (hb : 0<b) (hlarge : 7≤a+b)
    (himb : a+2≤b ∨ b+2≤a) :
    (((a+b:ℕ):ℚ)^2-4)*(7*((a+b:ℕ):ℚ)-27)/252 ≤ G a b := by
  have hap : (1:ℚ)≤a := by exact_mod_cast ha
  have hbp : (1:ℚ)≤b := by exact_mod_cast hb
  have hp : (1:ℚ)≤(a:ℚ)*(b:ℚ) := by nlinarith [mul_nonneg (sub_nonneg.mpr hap) (sub_nonneg.mpr hbp)]
  have hd : (4:ℚ)≤((a:ℚ)-(b:ℚ))^2 := by
    rcases himb with he | he
    · have he' : (a:ℚ)+2≤b := by exact_mod_cast he
      nlinarith [sq_nonneg ((a:ℚ)-(b:ℚ)+2)]
    · have he' : (b:ℚ)+2≤a := by exact_mod_cast he
      nlinarith [sq_nonneg ((a:ℚ)-(b:ℚ)-2)]
  have hm := mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hd)
  have hprod := gap_product_identity a b
  have hfac : (0:ℚ)≤7*((a+b:ℕ):ℚ)-27 := by
    have h : 27≤7*(a+b) := by omega
    apply sub_nonneg.mpr
    exact_mod_cast h
  have hh : (((a+b:ℕ):ℚ)^2-4) ≤
      (a:ℚ)*(b:ℚ)*((a:ℚ)-(b:ℚ))^2 := by
    nlinarith only [hm,hprod]
  have ht := mul_le_mul_of_nonneg_right hh hfac
  unfold G
  push_cast at ht ⊢
  nlinarith only [ht]

/-- For every n≥7 the nonbalanced penalty beats both the universal
-n/63 energy allowance and the cubic cap for a balanced host. -/
theorem gap_nonbalanced_beats_cubic (a b : ℕ)
    (ha : 0<a) (hb : 0<b) (hn : 7≤a+b)
    (himb : a+2≤b ∨ b+2≤a) :
    ((a+b:ℕ):ℚ)^3/108+((a+b:ℕ):ℚ)/63 < G a b := by
  have hl := gap_unbalanced_lower a b ha hb hn himb
  have hnq : (7:ℚ)≤a+b := by exact_mod_cast hn
  let n : ℚ := a+b
  have hpos : (0:ℚ) < (n-7)*(14*n^2+17*n+23)+485 := by
    have h1 : 0≤n-7 := by dsimp [n]; linarith
    have h2 : 0≤14*n^2+17*n+23 := by dsimp [n]; positivity
    have h3 := mul_nonneg h1 h2
    linarith
  unfold n at hpos
  push_cast at hl ⊢
  nlinarith only [hl,hpos]

private theorem gap_near_balanced_upper (a b : ℕ) (ha : 0<a) (hb : 0<b)
    (hbal : a≤b+1 ∧ b≤a+1) :
    G a b ≤ (a:ℚ)*(b:ℚ)*((a:ℚ)+(b:ℚ))/36 := by
  have hl : (0:ℚ)≤(a:ℚ)-(b:ℚ)+1 := by
    have he : (b:ℚ)≤a+1 := by exact_mod_cast hbal.2
    linarith
  have hr : (0:ℚ)≤(b:ℚ)-(a:ℚ)+1 := by
    have he : (a:ℚ)≤b+1 := by exact_mod_cast hbal.1
    linarith
  have hs : ((a:ℚ)-(b:ℚ))^2≤1 := by
    have hh := mul_nonneg hl hr
    nlinarith only [hh]
  have hsq : (0:ℚ)≤((a:ℚ)-(b:ℚ))^2 := sq_nonneg _
  have hf : ((a:ℚ)-(b:ℚ))^2 *
      (7*((a:ℚ)+(b:ℚ))-27) ≤ 7*((a:ℚ)+(b:ℚ)) := by
    by_cases hh : 0≤7*((a:ℚ)+(b:ℚ))-27
    · have hp := mul_nonneg (sub_nonneg.mpr hs) hh
      nlinarith only [hp]
    · have hneg := mul_nonpos_of_nonneg_of_nonpos hsq (le_of_not_ge hh)
      have hp : 0≤(a:ℚ)+(b:ℚ) := by positivity
      linarith
  have hab : (0:ℚ)≤(a:ℚ)*(b:ℚ) := by positivity
  have hh := mul_le_mul_of_nonneg_left hf hab
  unfold G
  nlinarith only [hh]

/-- A cubic upper bound on the energy of every recursively balanced host.
No finite extremality assertion is used as a premise. -/
theorem even_energy_cubic (e : RTree) (he : IsEven e) :
    energy e ≤ (leaves e:ℚ)^3/108 := by
  induction e with
  | leaf => norm_num [energy,P,q5,leaves]
  | node l r ihl ihr =>
      rcases he with ⟨hbal,hel,her⟩
      have hp := leaves_pos l
      have hq := leaves_pos r
      have hL := ihl hel
      have hR := ihr her
      have hg := gap_near_balanced_upper (leaves l) (leaves r) hp hq hbal
      rw [energy_split]
      simp only [leaves] at *
      push_cast at *
      nlinarith only [hL,hR,hg]

private theorem small_even_energy_five (e : RTree) (he : IsEven e)
    (hn : leaves e=5) : energy e = (1/7:ℚ) := by
  cases e with
  | leaf => simp only [leaves] at hn; omega
  | node l r =>
      rcases he with ⟨hb,_,_⟩
      have hp := leaves_pos l
      have hq := leaves_pos r
      have hc : (leaves l=2 ∧ leaves r=3) ∨
          (leaves l=3 ∧ leaves r=2) := by
        simp only [leaves] at hn
        omega
      rcases hc with ⟨h1,h2⟩|⟨h1,h2⟩
      · rw [energy_split,energy_small l (by omega),energy_small r (by omega)]
        norm_num [h1,h2,G]
      · rw [energy_split,energy_small l (by omega),energy_small r (by omega)]
        norm_num [h1,h2,G]

private theorem small_even_energy_six (e : RTree) (he : IsEven e)
    (hn : leaves e=6) : energy e = -(2/21:ℚ) := by
  cases e with
  | leaf => simp only [leaves] at hn; omega
  | node l r =>
      rcases he with ⟨hb,_,_⟩
      have hc : leaves l=3 ∧ leaves r=3 := by
        simp only [leaves] at hn
        omega
      rw [energy_split,energy_small l (by omega),energy_small r (by omega)]
      norm_num [hc.1,hc.2,G]

private theorem strict_bad_root (e l r : RTree) (he : IsEven e)
    (hn : leaves e=leaves l+leaves r)
    (hsize : 5≤leaves l+leaves r)
    (himb : leaves l+2≤leaves r ∨ leaves r+2≤leaves l) :
    energy e < energy (.node l r) := by
  have ha := leaves_pos l
  have hb := leaves_pos r
  have hl:=energy_lower l
  have hr:=energy_lower r
  have hcubic:=even_energy_cubic e he
  by_cases hlarge : 7≤leaves l+leaves r
  · have hgap := gap_nonbalanced_beats_cubic (leaves l) (leaves r) ha hb hlarge himb
    rw [energy_split]
    rw [hn] at hcubic
    push_cast at *
    linarith
  · have hsmall : leaves l+leaves r=5 ∨ leaves l+leaves r=6 := by omega
    have hg : (0:ℚ)≤G (leaves l) (leaves r) :=
      gap_nonneg (leaves l) (leaves r) ha hb (by omega)
    rcases hsmall with h5 | h6
    · have he5 := small_even_energy_five e he (hn.trans h5)
      have hdiff : (2/3:ℚ)≤G (leaves l) (leaves r) := by
        -- The only nonbalanced split at size five is 1+4.
        have hc : (leaves l=1 ∧ leaves r=4) ∨ (leaves l=4 ∧ leaves r=1) := by omega
        rcases hc with ⟨ha',hb'⟩|⟨ha',hb'⟩ <;> norm_num [G,ha',hb']
      rw [he5, energy_split]
      have hsum : (leaves l : ℚ) + (leaves r : ℚ) = 5 := by exact_mod_cast h5
      linarith only [hl, hr, hdiff, hsum]
    · have he6 := small_even_energy_six e he (hn.trans h6)
      have hdiff : (40/21:ℚ)≤G (leaves l) (leaves r) := by
        have hc : (leaves l=1 ∧ leaves r=5) ∨
            (leaves l=2 ∧ leaves r=4) ∨
            (leaves l=4 ∧ leaves r=2) ∨
            (leaves l=5 ∧ leaves r=1) := by omega
        rcases hc with ⟨ha',hb'⟩|⟨ha',hb'⟩|⟨ha',hb'⟩|⟨ha',hb'⟩ <;>
          norm_num [G,ha',hb']
      rw [he6, energy_split]
      have hsum : (leaves l : ℚ) + (leaves r : ℚ) = 6 := by exact_mod_cast h6
      linarith only [hl, hr, hdiff, hsum]

/-- For ordered tree representatives, every even-shaped host maximizes
induced E₅ copies among *all* rooted binary trees of its leaf count.
The equality classification allows any four-leaf terminal shape. -/
theorem finite_even_five_all_sizes (e : RTree) :
    IsEven e → ∀ t : RTree, leaves t=leaves e →
      q5 t≤q5 e ∧ (q5 t=q5 e ↔ BalancedFromFive t) := by
  induction e with
  | leaf =>
      intro he t ht
      have hleaf : t=.leaf := by
        cases t with
        | leaf => rfl
        | node l r =>
            have hl:=leaves_pos l
            have hr:=leaves_pos r
            simp only [leaves] at ht
            omega
      subst t
      simp [q5, BalancedFromFive]
  | node el er ihel iher =>
      intro he t hsize
      rcases he with ⟨hbe,hel,her⟩
      cases t with
      | leaf =>
          have hl:=leaves_pos el
          have hr:=leaves_pos er
          simp only [leaves] at hsize
          omega
      | node l r =>
          have hl:=leaves_pos l
          have hr:=leaves_pos r
          have hn : leaves l+leaves r=leaves el+leaves er := by simpa only [leaves] using hsize
          by_cases hsmall : leaves l+leaves r≤4
          · have htq := q5_small (.node l r) (by simpa only [leaves] using hsmall)
            have heq := q5_small (.node el er) (by simp only [leaves]; omega)
            have hbal := BalancedFromFive.small (.node l r) (by simpa only [leaves] using hsmall)
            rw [htq,heq]
            simp [hbal]
          · have hn5 : 5≤leaves l+leaves r := by omega
            by_cases hbt : leaves l≤leaves r+1 ∧ leaves r≤leaves l+1
            · rcases near_balanced_pairs (leaves l) (leaves r)
                  (leaves el) (leaves er) hn hbt hbe with hh | hh
              · rcases hh with ⟨hll,hrr⟩
                obtain ⟨hL,hLe⟩ := ihel hel l hll
                obtain ⟨hR,hRe⟩ := iher her r hrr
                have hg : G (leaves el) (leaves er)=G (leaves l) (leaves r) := by
                  rw [hll,hrr]
                have hegy : energy (.node el er)≤energy (.node l r) := by
                  rw [energy_split, energy_split,hg]
                  unfold energy
                  rw [hll,hrr]
                  linarith
                have hrec : BalancedFromFive (.node l r) ↔
                    BalancedFromFive l ∧ BalancedFromFive r := by
                  simp [BalancedFromFive,hn5,hbt]
                rw [hrec]
                constructor
                · unfold energy at hegy
                  rw [hsize] at hegy
                  linarith
                · constructor
                  · intro hEq
                    have sameEnergy : energy (.node l r) = energy (.node el er) := by
                      unfold energy
                      rw [hsize, hEq]
                    rw [energy_split, energy_split,hg] at sameEnergy
                    unfold energy at sameEnergy
                    rw [hll,hrr] at sameEnergy
                    have hlEq : q5 l = q5 el := by linarith
                    have hrEq : q5 r = q5 er := by linarith
                    exact ⟨hLe.mp hlEq,hRe.mp hrEq⟩
                  · rintro ⟨hlb,hrb⟩
                    have hlEq:=hLe.mpr hlb
                    have hrEq:=hRe.mpr hrb
                    rw [q5]
                    rw [q5]
                    simp only [hll,hrr,hlEq,hrEq]
              · rcases hh with ⟨hlr,hrl⟩
                obtain ⟨hR,hRe⟩ := ihel hel r hrl
                obtain ⟨hL,hLe⟩ := iher her l hlr
                have hrec : BalancedFromFive (.node l r) ↔
                    BalancedFromFive l ∧ BalancedFromFive r := by
                  simp [BalancedFromFive,hn5,hbt]
                rw [hrec]
                have hsum : q5 (.node el er) = q5 el+q5 er+cross (leaves el) (leaves er) := rfl
                have hsumt : q5 (.node l r) = q5 l+q5 r+cross (leaves l) (leaves r) := rfl
                have hc : cross (leaves el) (leaves er)=cross (leaves l) (leaves r) := by
                  rw [hlr,hrl]
                  unfold cross
                  ring
                constructor
                · rw [hsumt, hsum, hc]
                  linarith
                · constructor
                  · intro hEq
                    have hlEq : q5 l=q5 er := by
                      rw [hsum,hsumt,hc] at hEq
                      linarith
                    have hrEq : q5 r=q5 el := by
                      rw [hsum,hsumt,hc] at hEq
                      linarith
                    exact ⟨hLe.mp hlEq,hRe.mp hrEq⟩
                  · rintro ⟨hlb,hrb⟩
                    have hlEq:=hLe.mpr hlb
                    have hrEq:=hRe.mpr hrb
                    rw [hsumt,hsum,hc,hlEq,hrEq]
                    ring
            · have hbad : leaves l+2≤leaves r ∨ leaves r+2≤leaves l := by omega
              have hstrict := strict_bad_root (.node el er) l r ⟨hbe,hel,her⟩
                (by simpa only [leaves] using hn.symm) hn5 hbad
              have hQ : q5 (.node l r)<q5 (.node el er) := by
                unfold energy at hstrict
                rw [hsize] at hstrict
                linarith
              have hnot : ¬ BalancedFromFive (.node l r) := by
                intro hh
                exact hbt (hh.1 hn5)
              exact ⟨le_of_lt hQ,
                ⟨fun hh => (ne_of_lt hQ hh).elim, fun hh => (hnot hh).elim⟩⟩

end EvenFive
