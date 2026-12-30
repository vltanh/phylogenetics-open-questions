module

public import QuartetBlob.PolygonDefs

set_option autoImplicit false

@[expose] public section

namespace QuartetBlobProof

open QuartetBlob

variable {n : ℕ}

open Finset

variable {cap a b c j k : ℕ} {P L R : Drawing}

lemma segment_bounds (p : Region cap a b P k) : a < b ∧ ∀ d ∈ P,
    a ≤ d.1 ∧ d.1 < d.2 ∧ d.2 ≤ b ∧ (Border d.1 d.2 ∨ Legal cap d.1 d.2) := by
  induction p with
  | border h =>
    have lt : _ := h
    unfold Border at lt
    refine ⟨by omega,?_⟩
    intro d hd
    obtain rfl := mem_singleton.mp hd
    exact ⟨le_rfl,by dsimp; omega,le_rfl,Or.inl h⟩
  | join left right h ih jk =>
    refine ⟨ih.1.trans jk.1,?_⟩
    intro d hd
    rcases mem_insert.mp hd with rfl|q
    · exact ⟨le_rfl,ih.1.trans jk.1,le_rfl,Or.inr h⟩
    rcases mem_union.mp q with q|q
    · obtain ⟨m,g,u,v⟩ := ih.2 _ q
      exact ⟨m,g,u.trans jk.1.le,v⟩
    obtain ⟨m,g,u,v⟩ := jk.2 _ q
    exact ⟨ih.1.le.trans m,g,u,v⟩

lemma lifting (w : Switch) (a : ℕ) : a ≤ 2 * lift w a + 1 ∧ 2 * lift w a ≤ a + 1 := by
  unfold lift
  split <;> omega

lemma lift_mono (w : Switch) (ab : a ≤ b) : lift w a ≤ lift w b := by
  rcases ab.eq_or_lt with rfl|h
  · exact le_rfl
  have := lifting w a
  have := lifting w b
  omega

lemma border_width (w : Switch) (ab : Border a b) : lift w b ≤ lift w a + 1 := by
  have := lifting w a
  have := lifting w b
  unfold Border at ab
  omega

variable [NeZero n]

lemma pos_values (i : ℕ) (hi : i ≤ n) :
    (i < n ∧ (pos n i).val = i) ∨ (i = n ∧ (pos n i).val = 0) := by
  by_cases h : i < n
  · simp [pos,h]
  simp [pos,show i = n by omega]

omit [NeZero n] in
lemma lift_upper (w : Switch) (h : FullRange n cap) (hb : b ≤ cap) : lift w b ≤ n := by
  have := lifting w b
  unfold FullRange at h
  omega

lemma region_key (i j : ℕ) (ij : i ≤ j) (hj : j ≤ n) :
    nontrivial (key (pos n i) (pos n j)) ↔ i + 2 ≤ j ∧ j + 2 ≤ i + n := by
  have := pos_values _ (ij.trans hj)
  have := pos_values _ hj
  simp only [nontrivial,key,min_def,max_def]
  unfold Gap at *
  split_ifs <;> omega

lemma endpoints (w : Switch) (h : FullRange n cap)
    (hab : a < b) (hb : b ≤ cap) (ok : Border a b ∨ Legal cap a b)
    (ne : nontrivial (face n w (a,b))) : a % 2 = 1 ∨ b % 2 = 1 := by
  rw [face,region_key _ _ (lift_mono w hab.le) (lift_upper w h hb)] at ne
  rcases ok with ab|ab
  · have := border_width w ab
    omega
  rcases ab with g|g|⟨rfl,rfl⟩
  · exact Or.inl g
  · exact Or.inr g
  unfold FullRange at h
  have := lifting w 0
  have := lifting w b
  omega

lemma mem_imageAt {w : Switch} {e : Key n} :
    e ∈ imageAt n w P ↔ (∃ d ∈ P, face n w d = e) ∧ nontrivial e := by
  classical
  simp [imageAt]

lemma mem_imageSet {e : Key n} :
    e ∈ imageSet n P ↔ ∃ w, e ∈ imageAt n w P := by
  classical
  simp [imageSet]

lemma nontriv_support (P : Drawing) (e : Key n) (h : e ∈ imageSet n P) : nontrivial e := by
  obtain ⟨_,hw⟩ := mem_imageSet.mp h
  exact (mem_imageAt.mp hw).2

theorem projection_support (P : Drawing) (a b c d : Gap n) :
    fromChoices P a b c d ↔ displayed (imageSet n P) a b c d := by
  constructor
  · rintro ⟨w,e,he,h⟩
    exact ⟨e,mem_imageSet.mpr ⟨w,he⟩,h⟩
  rintro ⟨e,he,h⟩
  obtain ⟨w,hw⟩ := mem_imageSet.mp he
  exact ⟨w,e,hw,h⟩

end QuartetBlobProof
