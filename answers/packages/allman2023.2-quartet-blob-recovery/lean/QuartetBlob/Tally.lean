module

public import QuartetBlob.Cyclic
public import QuartetBlob.Lift

set_option autoImplicit false

@[expose] public section

namespace QuartetBlobProof

open QuartetBlob

variable {n : ℕ}

open Finset

def mark (i : ℕ) (x : Gap n) := if x.val < i then 1 else 0

def pulse (i j : ℕ) (x : Gap n) := if i ≤ x.val ∧ x.val < j then 1 else 0

def tally (a b c d : Gap n) (i : ℕ) := mark i a + mark i b + mark i c + mark i d

lemma progress {i j : ℕ} (h : i ≤ j) (x : Gap n) :
    mark j x = mark i x + pulse i j x := by
  unfold pulse mark
  split_ifs <;> omega

lemma jump {i j : ℕ} (h : i ≤ j) (a b c d : Gap n) :
    tally a b c d j = tally a b c d i + (pulse i j a + pulse i j b + pulse i j c + pulse i j d) := by
  unfold tally
  rw [progress h,progress h,progress h,progress h]
  omega

lemma one_jump {i j : ℕ} (h : i ≤ j) (k : j ≤ i+1) {a b c d : Gap n} (p : Spaced a b c d) :
    tally a b c d j ≤ tally a b c d i + 1 := by
  rw [jump h]
  unfold pulse
  unfold Spaced at p
  unfold Gap at *
  split_ifs <;> omega

lemma first_zero (a b c d : Gap n) : tally a b c d 0 = 0 := by simp [tally,mark]

lemma last_four (a b c d : Gap n) : tally a b c d n = 4 := by
  simp [tally,mark,a.isLt,b.isLt,c.isLt,d.isLt]

lemma hit_segment {cap a b k : ℕ} {P : Drawing} (r : Region cap a b P k)
    (w : Switch) {x y z t : Gap n} (p : Spaced x y z t)
    (high : tally x y z t (lift w a) + 2 ≤ tally x y z t (lift w b)) :
    ∃ d ∈ P, tally x y z t (lift w d.1) + 2 = tally x y z t (lift w d.2) := by
  induction r with
  | border h =>
    have lt : _ := h
    unfold Border at lt
    have := one_jump (lift_mono w (by omega)) (border_width w h) p
    omega
  | @join a b c L R j k h g legal ih jh =>
    by_cases left : tally x y z t (lift w a) + 2 ≤ tally x y z t (lift w c)
    · obtain ⟨d,hd,s⟩ := ih left
      exact ⟨d,mem_insert_of_mem (mem_union_left _ hd),s⟩
    by_cases right : tally x y z t (lift w c) + 2 ≤ tally x y z t (lift w b)
    · obtain ⟨d,hd,s⟩ := jh right
      exact ⟨d,mem_insert_of_mem (mem_union_right _ hd),s⟩
    exact ⟨(a,b),mem_insert_self _ _,by dsimp; omega⟩

lemma two_inside {i j : ℕ} (ij : i ≤ j) (jn : j ≤ n)
    {a b c d : Gap n} (p : Turn a b c d) (h : tally a b c d i + 2 = tally a b c d j) :
    (i + 2 ≤ j ∧ j + 2 ≤ i + n) := by
  have h1 := spaced p
  by_contra h0
  by_cases s : j ≤ i+1
  · have := one_jump ij s h1
    omega
  have cut : i ≤ 1 ∧ n ≤ j+1 := by omega
  have m := one_jump (Nat.zero_le i) cut.1 h1
  have t := one_jump jn cut.2 h1
  rw [first_zero] at m
  rw [last_four] at t
  have : i = 0 ∨ j=n := by omega
  rcases this with rfl | rfl
  · rw [first_zero] at h
    omega
  rw [last_four] at h
  omega

open scoped Classical

lemma inside_cases (e : Key n) (a b c d : Gap n)
    (f : Gap n → ℕ) (h : ∀ x, f x = (if halfOpenArc e.1 e.2 x then 1 else 0))
    (sum : f a + f b + f c + f d = 2) (miss : ¬ separates e a c b d) :
    separates e a b c d ∨ separates e a d c b := by
  simp only [h] at sum
  unfold separates at *
  by_cases ha : halfOpenArc e.1 e.2 a <;> by_cases hb : halfOpenArc e.1 e.2 b <;>
    by_cases hc : halfOpenArc e.1 e.2 c <;> by_cases hd : halfOpenArc e.1 e.2 d <;> simp [ha,hb,hc,hd] at sum miss ⊢

variable [NeZero n]

noncomputable def belongs (e : Key n) (x : Gap n) : ℕ := by
  classical
  exact if halfOpenArc e.1 e.2 x then 1 else 0

lemma rewrite_mark {i j : ℕ} (ij : i + 2 ≤ j) (jn : j ≤ n) (x : Gap n) :
    belongs (key (pos n i) (pos n j)) x + (if j = n then pulse i j x else 0) =
    if j = n then 1 else pulse i j x := by
  classical
  have := pos_values i (show i ≤ n by omega)
  have := pos_values j jn
  simp only [belongs,key,min_def,max_def,halfOpenArc,pulse]
  unfold Gap at *
  split_ifs <;> omega


lemma two_separate {i j : ℕ} (ij : i ≤ j) (jn : j ≤ n)
    {a b c d : Gap n} (p : Turn a b c d) (h : tally a b c d i + 2 = tally a b c d j) :
    separates (key (pos n i) (pos n j)) a b c d ∨
    separates (key (pos n i) (pos n j)) a d c b := by
  have t := two_inside ij jn p h
  rw [jump ij] at h
  have hit : pulse i j a + pulse i j b + pulse i j c + pulse i j d = 2 := by omega
  let e := key (pos n i) (pos n j)
  have kn := (region_key _ _ ij jn).mpr t
  have miss := no_cross p kn
  refine inside_cases e a b c d (belongs e) (fun _ => rfl) ?_ miss
  have u := rewrite_mark t.1 jn a
  have v := rewrite_mark t.1 jn b
  have s := rewrite_mark t.1 jn c
  have y := rewrite_mark t.1 jn d
  unfold e
  split_ifs at * <;> omega

theorem switching_resolves {P : Drawing} {k : ℕ} (hP : Polygon n P k)
    (w : Switch) {a b c d : Gap n} (p : Turn a b c d) :
    ∃ e ∈ imageAt n w P, separates e a b c d ∨ separates e a d c b := by
  obtain ⟨cap,hcap,r⟩ := hP
  have high : tally a b c d (lift w 0) + 2 ≤ tally a b c d (lift w cap) := by
    have endPt := lifting w cap
    have up := lift_upper w hcap le_rfl
    unfold FullRange at hcap
    have f := one_jump up (by omega) (spaced p)
    rw [last_four] at f
    rw [show lift w 0 = 0 by simp [lift],first_zero]
    omega
  obtain ⟨e,he,v⟩ := hit_segment r w (spaced p) high
  obtain ⟨_,t,h,_⟩ := (segment_bounds r).2 e he
  have ij := lift_mono w t.le
  have jn := lift_upper w hcap h
  exact ⟨face n w e, mem_imageAt.mpr ⟨⟨e,he,rfl⟩,
    (region_key _ _ ij jn).mpr (two_inside ij jn p v)⟩, two_separate ij jn p v⟩

end QuartetBlobProof
