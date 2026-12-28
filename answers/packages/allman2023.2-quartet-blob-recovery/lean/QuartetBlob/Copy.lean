module

public import QuartetBlob.Cyclic
public import QuartetBlob.Lift

set_option autoImplicit false

@[expose] public section

namespace QuartetBlobProof

open QuartetBlob

variable {n : ℕ}

variable {t i j : ℕ}

lemma copy_lt (w : Switch) (x : Gap n) (t : ℕ) :
    copyAt w x < t ↔ x.val < lift w t := by
  by_cases ht : t = 2*x.val+1
  · subst t
    simp only [copyAt,lift,show (2*x.val+1)/2=x.val by omega,
      show (2*x.val+1)%2=1 by omega,true_and]
    split_ifs <;> omega
  unfold copyAt lift
  split_ifs <;> omega

lemma copy_interval (w : Switch) (e : Chord) (x : Gap n) :
    coversCopy w e x ↔ lift w e.1 ≤ x.val ∧ x.val < lift w e.2 := by
  rw [coversCopy,←not_lt,copy_lt,copy_lt,not_lt]

lemma sep_count {a b c d : Gap n} (p : Spaced a b c d) (jN : j ≤ n)
    (h : ((i ≤ a.val ∧ a.val < j) ∧ (i ≤ b.val ∧ b.val < j) ∧
       ¬ (i ≤ c.val ∧ c.val < j) ∧ ¬(i ≤ d.val ∧ d.val < j)) ∨
       ((i ≤ c.val ∧ c.val < j) ∧ (i ≤ d.val ∧ d.val < j) ∧
       ¬ (i ≤ a.val ∧ a.val < j) ∧ ¬(i ≤ b.val ∧ b.val < j))) :
    i + 2 ≤ j ∧ j + 2 ≤ i + n := by
  unfold Spaced at p
  unfold Gap at *
  omega

variable [NeZero n]

lemma cut_repr {x : Gap n} (p : i+2 ≤ j) (r : j+2 ≤ i+n) (jN : j ≤ n) :
    halfOpenArc (key (pos n i) (pos n j)).1 (key (pos n i) (pos n j)).2 x ↔
    (if j = n then ¬(i ≤ x.val ∧ x.val < j) else (i ≤ x.val ∧ x.val < j)) := by
  have := pos_values i (show i ≤ n by omega)
  have := pos_values j jN
  simp only [key,min_def,max_def,halfOpenArc]
  unfold Gap at *
  split_ifs <;> omega

lemma cut_iff {a b c d : Gap n} (p : i+2 ≤ j) (r : j+2 ≤ i+n) (jN : j ≤ n) :
    separates (key (pos n i) (pos n j)) a b c d ↔
    ((i ≤ a.val ∧ a.val < j) ∧ (i ≤ b.val ∧ b.val < j) ∧
       ¬ (i ≤ c.val ∧ c.val < j) ∧ ¬(i ≤ d.val ∧ d.val < j)) ∨
       ((i ≤ c.val ∧ c.val < j) ∧ (i ≤ d.val ∧ d.val < j) ∧
       ¬ (i ≤ a.val ∧ a.val < j) ∧ ¬(i ≤ b.val ∧ b.val < j)) := by
  simp only [separates,cut_repr p r jN]
  split_ifs
  · simp only [not_not]
    constructor <;> rintro (⟨u,v,w,z⟩|⟨u,v,w,z⟩)
    · exact Or.inr ⟨w,z,u,v⟩
    · exact Or.inl ⟨w,z,u,v⟩
    · exact Or.inr ⟨w,z,u,v⟩
    exact Or.inl ⟨w,z,u,v⟩
  rfl

theorem copy_projection {P : Drawing} {k : ℕ} (hP : Polygon n P k) (w : Switch)
    {a b c d : Gap n} (p : Spaced a b c d) :
    copyQuartet P w a b c d ↔ displayed (imageAt n w P) a b c d := by
  obtain ⟨cap,hcap,hr⟩ := hP
  simp only [copyQuartet,copy_interval]
  constructor
  · rintro ⟨e,he,h⟩
    obtain ⟨_,lt,t,_⟩ := (segment_bounds hr).2 _ he
    have g := lift_upper w hcap t
    obtain ⟨i,j⟩ := sep_count p g h
    have ne := (region_key _ _ (lift_mono w lt.le) g).mpr ⟨i,j⟩
    exact ⟨face n w e,mem_imageAt.mpr ⟨⟨_,he,rfl⟩,ne⟩,(cut_iff i j g).mpr h⟩
  rintro ⟨f,hf,h⟩
  obtain ⟨⟨e,he,rfl⟩,ne⟩ := mem_imageAt.mp hf
  obtain ⟨_,lt,t,_⟩ := (segment_bounds hr).2 _ he
  have g := lift_upper w hcap t
  obtain ⟨i,j⟩ := (region_key _ _ (lift_mono w lt.le) g).mp ne
  exact ⟨e,he,(cut_iff i j g).mp h⟩

end QuartetBlobProof
