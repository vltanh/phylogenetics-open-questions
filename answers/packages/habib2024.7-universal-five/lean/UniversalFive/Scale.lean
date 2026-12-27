module
public import UniversalFive.Cover
@[expose] public noncomputable section
namespace UniversalFive
open scoped Classical
open Finset

variable {n : ℕ} {T : Profile n} {X Y : Finset (Fin n)} {f : Fin n → Fin n}
    {r : Fin n} {h L k t b : ℕ}

def height (X : Finset (Fin n)) := Nat.clog 2 X.card

theorem height_le : height X ≤ h ↔ X.card ≤ 2^h := Nat.clog_le_iff_le_pow (by decide)

theorem height_pos (hx : 1 < X.card) : 0 < height X := by
  by_contra! bad
  have e := height_le.mp bad
  simp at e
  omega

theorem smaller (p : Spine T r X f) (hx : 1 < X.card) {i : Fin n} (hi : i ∈ X.image f) :
    height (Slice X f i) < height X := by
  have hu := height_pos hx
  have half := (p.half i hi).resolve_right (by omega)
  have h₁ := height_le (X := X) |>.mp le_rfl
  have e : 2^height X = 2^(height X-1)*2 := by
    rw [← pow_succ,Nat.sub_add_cancel hu]
  exact lt_of_le_of_lt (height_le.mpr (by rw [e] at h₁; omega :
    (Slice X f i).card ≤ 2^(height X-1))) (by omega)

def normal (X : Finset (Fin n)) (f : Fin n → Fin n) (t : ℕ) :=
  (X.image f).filter fun i => height X < height (Slice X f i) + t

theorem few_normal (X : Finset (Fin n)) (f : Fin n → Fin n) (t : ℕ) :
    (normal X f t).card ≤ 2^t := by
  by_cases e : height X ≤ t
  · exact (card_filter_le _ _).trans (card_image_le.trans (height_le.mp e))
  have h₁ : 2^(height X-t) * (normal X f t).card ≤ X.card := by
    calc
      _ = ∑ _i ∈ normal X f t, 2^(height X-t) := by simp [mul_comm]
      _ ≤ ∑ i ∈ normal X f t, (Slice X f i).card := by
        apply sum_le_sum
        intro i hi
        have g := (mem_filter.mp hi).2
        exact le_of_not_ge (fun a => by have := height_le.mpr a; omega)
      _ ≤ ∑ i ∈ X.image f, (Slice X f i).card :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; exact Nat.zero_le _)
      _ = _ := slices
  have h₂ : X.card ≤ 2^(height X-t)*2^t := by
    rw [← pow_add,Nat.sub_add_cancel (by omega)]
    exact height_le.mp le_rfl
  exact Nat.le_of_mul_le_mul_left (h₁.trans h₂) (by positivity)

def blockBound (L t : ℕ) := 1+2*(L * 2^t)
def cost (L t : ℕ) := blockBound L t * (2*L+4)
def budget (L t b : ℕ) := (2*L+4) * cost L t ^ b

theorem cost_pos (L t : ℕ) : 0 < cost L t := by unfold cost blockBound; positivity

theorem Cover.weaken (c : Cover T X Y h k) {Z : Finset (Fin n)} (s : Z ⊆ Y)
    {j : ℕ} (le : h ≤ j) : Cover T X Z j k := by
  obtain ⟨g,hg,b,c⟩ := c
  exact ⟨g,fun _ a => hg _ (s a),fun i => (b i).mono (slice_sub s g i) le_rfl,
    fun _ a d E e => (c _ (a.trans s) d E e).trans (by gcongr)⟩

theorem Cover.bound (c : Cover T X Y (height X * 2^t) (budget L t b)) (ht : binary T)
    (hx : height X ≤ L) : Avoid T Y (cost L t ^ (b+1)) := by
  apply (c.use ht).mono (Subset.refl _)
  rw [pow_succ',cost,budget,← mul_assoc]
  unfold cost blockBound
  gcongr

def Level (T : Profile n) (L : ℕ) (I : Finset ℕ) (X : Finset (Fin n))
    (c : Fin n → ℕ → ℕ) : Prop :=
  (∀ x ∈ X, ∑ t ∈ I, c x t ≤ height X) ∧
  ∀ t ∈ I, ∀ b, Cover T X (X.filter fun x => c x t ≤ b) (height X * 2^t) (budget L t b)

theorem level (ht : binary T) (hn : n ≤ 2^L) (cl : Clade T r X) (I : Finset ℕ)
    (ip : ∀ t ∈ I, 0 < t) : ∃ c, Level T L I X c := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    by_cases sm : X.card ≤ 1
    · refine ⟨fun _ _ => 0,by simp,?_⟩
      intro t _ b
      have h := cost_pos L t
      exact Cover.base (filter_subset _ _) sm (by unfold budget; positivity)
    obtain ⟨f,p⟩ := make_spine ht cl
    have big : 1 < X.card := by omega
    have hX : height X ≤ L :=
      height_le.mpr ((card_le_univ X).trans (by simpa using hn))
    have child (i : Fin n) : ∃ c, i ∈ X.image f → Level T L I (Slice X f i) c := by
      by_cases e : i ∈ X.image f
      · have sub : Slice X f i ⊂ X := by
          have half := p.half i e
          exact ssubset_iff_of_subset (filter_subset _ _) |>.mpr
            (by by_contra bad
                have h' : X ⊆ Slice X f i := by
                  intro a ha; by_contra g; exact bad ⟨a,ha,g⟩
                have sz := card_le_card h'
                omega)
        obtain ⟨c,hc⟩ := ih _ sub (p.clade i e)
        exact ⟨c,fun _ => hc⟩
      exact ⟨fun _ _ => 0,fun z => (e z).elim⟩
    choose g hg using child
    let c (x : Fin n) (t : ℕ) :=
      g (f x) x t + if f x ∈ normal X f t then 0 else 1
    refine ⟨c,?_,?_⟩
    · intro x hx
      have hi := mem_image_of_mem f hx
      have w := (hg _ hi).1 x (slice_mem.mpr ⟨hx,rfl⟩)
      have hl := smaller p big hi
      have cap : (I.filter fun t => f x ∉ normal X f t).card ≤
          height X - height (Slice X f (f x)) := by
        rw [← card_range (height X - height (Slice X f (f x)))]
        apply card_le_card_of_injOn (fun t => t-1)
        · intro a ha
          obtain ⟨ha,hb⟩ := mem_filter.mp ha
          have pos := ip _ ha
          have h₀ : ¬ height X < height (Slice X f (f x))+a :=
            fun z => hb (mem_filter.mpr ⟨hi,z⟩)
          apply mem_range.mpr
          change a-1 < height X-height (Slice X f (f x))
          omega
        intro a ha b hb eq
        have h₁ := ip _ (mem_filter.mp ha).1
        have h₂ := ip _ (mem_filter.mp hb).1
        change a-1 = b-1 at eq
        omega
      unfold c
      rw [sum_add_distrib]
      have eq : (∑ t ∈ I, if f x ∈ normal X f t then 0 else 1 : ℕ) =
          (I.filter fun t => f x ∉ normal X f t).card := by
        rw [card_filter]
        simp
      rw [eq]
      omega
    intro t ti b
    let Y := X.filter fun x => c x t ≤ b
    let J := normal X f t
    have ys : Y ⊆ X := filter_subset _ _
    have step (i : Fin n) (a : ℕ) (le : ∀ x ∈ Slice Y f i, g i x t ≤ a)
        (hi : i ∈ X.image f) :
        Cover T (Slice X f i) (Slice Y f i) (height (Slice X f i)*2^t) (budget L t a) := by
      apply ((hg _ hi).2 t ti a).weaken _ le_rfl
      exact fun x hx => mem_filter.mpr ⟨slice_sub ys f i hx,le x hx⟩
    have shift {i x} (hx : x ∈ Slice Y f i) : g i x t + (if i ∈ J then 0 else 1) ≤ b := by
      obtain ⟨hy,e⟩ := slice_mem.mp hx
      have w := (mem_filter.mp hy).2
      unfold c at w
      rw [e] at w
      exact w
    have wide : Avoid T (Y.filter fun x => f x ∉ J) (budget L t b) := by
      unfold budget
      apply gather ht hn p.chain ((filter_subset _ _).trans ys)
      intro i hi
      obtain ⟨x,hx,eq⟩ := mem_image.mp hi
      obtain ⟨hy,hj⟩ := mem_filter.mp hx
      rw [eq] at hj
      have key := mem_image.mpr ⟨x,ys hy,eq⟩
      have low (x) (hx : x ∈ Slice Y f i) : g i x t + 1 ≤ b := by
        simpa [hj] using shift hx
      have bpos := low x (slice_mem.mpr ⟨hy,eq⟩)
      have d := (step i (b-1) (fun z e => by have := low z e; omega) key).bound ht
        ((smaller p big key).le.trans hX)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ b)] at d
      exact d.mono (slice_sub (filter_subset _ _) _ _) le_rfl
    have parts (i) (hi : i ∈ J) :
        Cover T (Slice X f i) (Slice Y f i) ((height X-1)*2^t) (budget L t b) := by
      have key := (mem_filter.mp hi).1
      have v := step i b (fun x hx => by have := shift hx; omega) key
      have lt := smaller p big key
      exact v.weaken (Subset.refl _) (Nat.mul_le_mul_right _ (by omega))
    apply (merge_cover ht cl ys f J wide parts).weaken (Subset.refl _)
    have bound : J.card ≤ 2^t := few_normal X f t
    have hi := height_pos big
    calc
      _ ≤ (height X - 1)*2^t+2^t := by omega
      _ = _ := by rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hi]

end UniversalFive
