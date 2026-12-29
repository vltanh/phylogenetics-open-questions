module

public import QuartetBlob.ExperimentDefs
public import QuartetBlob.Scarcity
public import QuartetBlob.Ambiguity

set_option autoImplicit false

@[expose] public section

namespace QuartetBlobProof

open QuartetBlob Finset

variable {q i n m cap k : ℕ} {P : Drawing} {b : ℕ → Bool}

def scaffold : ℕ → Drawing
  | 0 => {(1,2),(2,4),(1,4)}
  | r+1 => scaffold r ∪
    {(4*r+4,4*r+6),(4*r+6,handle r),(handle r,4*r+8),(1,handle r),(1,4*r+8)}

def strip (q : ℕ) (b : ℕ → Bool) :=
  scaffold q ∪ (range q).image fun i => blade i (b i)

lemma strip_step (q : ℕ) (b : ℕ → Bool) :
    strip (q+1) b = strip q b ∪
      {(4*q+4,4*q+6),(4*q+6,handle q),(handle q,4*q+8),
        (1,handle q),(1,4*q+8),blade q (b q)} := by
  ext v
  rw [strip,strip,scaffold,range_add_one,image_insert]
  simp only [mem_union,mem_insert,mem_singleton]
  grind

lemma strip_valid (cap q : ℕ) (b : ℕ → Bool) :
    Region cap 1 (4*q+4) (strip q b) (3*q+2) := by
  induction q with
  | zero =>
    have left : Region cap 1 2 {(1,2)} 1 := Region.border (.inl rfl)
    have right : Region cap 2 4 {(2,4)} 1 := Region.border (.inr ⟨rfl,rfl⟩)
    convert Region.join left right (.inl rfl) using 1
    ext d
    simp [strip,scaffold]
    grind
  | succ q ih =>
    have p : Region cap (4*q+4) (4*q+6) {(4*q+4,4*q+6)} 1 :=
      Region.border (.inr ⟨by omega,rfl⟩)
    have t : Region cap (4*q+6) (handle q) {(4*q+6,handle q)} 1 :=
      Region.border (.inl rfl)
    have f : Region cap (handle q) (4*q+8) {(handle q,4*q+8)} 1 :=
      Region.border (.inl rfl)
    rw [strip_step]
    by_cases d : b q = true
    · have l := Region.join p t (Or.inr (Or.inl (by unfold handle;omega)))
      have g := Region.join (Region.join ih l (Or.inl rfl)) f (Or.inl rfl)
      convert g using 1
      ext v
      simp only [blade,d,ite_true,mem_union,mem_insert,mem_singleton]
      grind
    have h := Region.join (Region.join (Region.join ih p (Or.inl rfl)) t
        (Or.inl rfl)) f (Or.inl rfl)
    convert h using 1
    ext v
    simp only [blade,d,mem_union,mem_insert,mem_singleton]
    grind


def pad (q n : ℕ) : Drawing :=
  if n = 2*q+3 then ∅ else {(4*q+4,4*q+6),(1,4*q+6)}

def frame (q n : ℕ) : Drawing :=
  insert (0,2*n-2) ({(0,1)} ∪ (scaffold q ∪ pad q n))

def panels (q n : ℕ) (b : ℕ → Bool) : Drawing :=
  frame q n ∪ (range q).image fun i => blade i (b i)

def Fit (q n : ℕ) := 2*q+3 ≤ n ∧ n ≤ 2*q+4

lemma panel_valid (h : Fit q n) (b : ℕ → Bool) : Polygon n (panels q n b) (q+n) := by
  have whole : Region (2*n-2) 1 (2*n-2) (strip q b ∪ pad q n) (q+n-1) := by
    have r := strip_valid (2*n-2) q b
    unfold Fit at h
    unfold pad
    split
    · rw [union_empty]
      convert r using 1 <;> omega
    have t : Region (2*n-2) (4*q+4) (4*q+6) {(4*q+4,4*q+6)} 1 :=
      Region.border (.inr ⟨by omega,rfl⟩)
    convert Region.join r t (Or.inl rfl) using 1
    · omega
    · ext d; simp only [mem_insert,mem_union,mem_singleton];grind
    omega
  have l : Region (2*n-2) 0 1 {(0,1)} 1 := Region.border (.inl rfl)
  unfold Fit at h
  refine ⟨2*n-2,Or.inl (by omega),?_⟩
  convert Region.join l whole (Or.inr (Or.inr ⟨rfl,rfl⟩)) using 1
  · ext d; simp only [panels,frame,strip,mem_insert,mem_union];grind
  omega

lemma handle_mem (hi : i < q) : (1,handle i) ∈ scaffold q := by
  induction q with
  | zero => omega
  | succ q ih =>
    rw [scaffold]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|h
    · simp
    exact mem_union_left _ (ih h)

lemma front_mem (hi : i ≤ q) : (1,4*i+4) ∈ scaffold q := by
  induction q with
  | zero => have : i = 0 := by omega
            simp [this,scaffold]
  | succ q ih =>
    rw [scaffold]
    rcases Nat.eq_or_lt_of_le hi with rfl|h
    · rw [show 4*(q+1)+4=4*q+8 by omega];simp
    exact mem_union_left _ (ih (by omega))

lemma scaffold_shape (d : Chord) (m : d ∈ scaffold q) :
    d.1 = 1 ∨ Border d.1 d.2 := by
  induction q with
  | zero =>
    simp only [scaffold,mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl <;> unfold Border <;> decide
  | succ q ih =>
    rw [scaffold] at m
    rcases mem_union.mp m with g|g
    · exact ih g
    simp only [mem_insert,mem_singleton] at g
    rcases g with rfl|rfl|rfl|rfl|rfl <;> simp [Border,handle];omega


lemma panel_hybrids (h : Fit q n) (b : ℕ → Bool) : hybrids (panels q n b) = ears q := by
  have len := hybrid_count (panel_valid h b)
  have cnt : (ears q).card = q+1 := by
    rw [ears,card_insert_of_notMem]
    · rw [card_image_iff.mpr,card_range]
      intro i _ j _ e
      change 2*i+3 = 2*j+3 at e
      omega
    simp
  refine (eq_of_subset_of_card_le ?_ (by omega : (hybrids (panels q n b)).card ≤ (ears q).card)).symm
  intro i m
  rw [ears,mem_insert] at m
  rw [hybrid_iff]
  rcases m with rfl|m
  · exact ⟨(0,1),by simp [panels,frame],rfl⟩
  obtain ⟨j,v,rfl⟩ := mem_image.mp m
  exact ⟨(1,handle j),by simp [panels,frame,handle_mem (mem_range.mp v)],by change handle j = _;unfold handle;omega⟩

end QuartetBlobProof
