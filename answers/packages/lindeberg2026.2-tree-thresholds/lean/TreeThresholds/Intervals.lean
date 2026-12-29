module

public import TreeThresholds.Optimum
public import TreeThresholds.Complete

set_option autoImplicit false

@[expose] public section

namespace TreeThresholdsDraft.Proof
open Finset Relation
open scoped Classical

namespace Intervals

variable {X : Type*} [LinearOrder X] {x y z : X} {s : Finset X} {p q : Label X}

def interval (s : Finset X) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, ∀ t, a ≤ t → t ≤ b → t ∈ s

def ends (x y : X) : Label X :=
  ⟨{x,y},card_pos.mpr (insert_nonempty _ _),card_le_two⟩

def lo (p : Label X) := p.val.min' (card_pos.mp p.property.1)

def hi (p : Label X) := p.val.max' (card_pos.mp p.property.1)

lemma lo_mem (p : Label X) : lo p ∈ p.val := min'_mem _ _

lemma hi_mem (p : Label X) : hi p ∈ p.val := max'_mem _ _

lemma endpoints (p : Label X) : p.val = {lo p,hi p} := by
  have sub : ({lo p,hi p} : Finset X) ⊆ p.val :=
    insert_subset (lo_mem p) (singleton_subset_iff.mpr (hi_mem p))
  by_cases h : lo p = hi p
  · apply Subset.antisymm _ sub
    intro a ha
    have eq : lo p = a := le_antisymm (min'_le _ _ ha) (h ▸ le_max' _ _ ha)
    exact mem_insert.mpr (.inl eq.symm)
  exact (eq_of_subset_of_card_le sub (by rw [card_pair h];exact p.property.2)).symm

variable [Fintype X]

def hull (p : Label X) := univ.filter fun x => lo p ≤ x ∧ x ≤ hi p

lemma between : x ∈ hull p ↔ lo p ≤ x ∧ x ≤ hi p := by simp [hull]

lemma into (p : Label X) : p.val ⊆ hull p := by
  intro t ht
  exact between.mpr ⟨min'_le _ _ ht,le_max' _ _ ht⟩

lemma convex (p : Label X) : interval (hull p) :=
  fun _ ha _ hb _ l r => between.mpr ⟨(between.mp ha).1.trans l,r.trans (between.mp hb).2⟩

lemma smallest (h : interval s) (hp : p.val ⊆ s) : hull p ⊆ s :=
  fun t ht => h _ (hp (lo_mem p)) _ (hp (hi_mem p)) t (between.mp ht).1 (between.mp ht).2

lemma singleton_hull (x : X) : hull (single x) = {x} := by
  refine Subset.antisymm (smallest ?_ Subset.rfl) (into (single x))
  intro a ha b hb t l r
  rw [mem_singleton.mp ha] at l
  rw [mem_singleton.mp hb] at r
  exact mem_singleton.mpr (le_antisymm r l)

lemma unique : Function.Injective (hull (X:=X)) := by
  intro p q eq
  have sub : p.val ⊆ hull q := eq ▸ into p
  have rev : q.val ⊆ hull p := eq.symm ▸ into q
  have l := le_antisymm (between.mp (rev (lo_mem q))).1 (between.mp (sub (lo_mem p))).1
  have r := le_antisymm (between.mp (sub (hi_mem p))).2 (between.mp (rev (hi_mem q))).2
  apply Subtype.ext
  exact (endpoints p).trans (by rw [l,r];exact (endpoints q).symm)

lemma named (h : interval s) (ne : s.Nonempty) : s ∈ univ.image hull := by
  let a := s.min' ne
  let b := s.max' ne
  have sub : (ends a b).val ⊆ s :=
    insert_subset (min'_mem _ _) (singleton_subset_iff.mpr (max'_mem _ _))
  refine mem_image.mpr ⟨ends a b,mem_univ _,Subset.antisymm (smallest h sub) ?_⟩
  intro t ht
  exact convex _ a (into _ (mem_insert_self a _)) b (into _ (by simp [ends])) t
    (min'_le _ _ ht) (le_max' _ _ ht)

lemma split {i : Input X} (h : interval s) (ne : s.Nonempty) :
    ∃ B : Finset (Finset X), B ⊆ univ.image hull ∧ B.card ≤ 2 ∧
      (∀ t ∈ B, t ⊂ s) ∧ Fits i hull s B := by
  let a := s.min' ne
  let b := s.max' ne
  have ha : a ∈ s := min'_mem _ _
  have hb : b ∈ s := max'_mem _ _
  have span (p : Label X) (sub : p.val ⊆ s) (l : a ∈ p.val) (r : b ∈ p.val) :
      hull p = s := by
    refine Subset.antisymm (smallest h sub) ?_
    intro t ht
    exact convex p a (into p l) b (into p r) t (min'_le _ _ ht) (le_max' _ _ ht)
  by_cases e : a = b
  · refine ⟨∅,empty_subset _,by simp,by simp,?_⟩
    intro p _ sub hn
    obtain ⟨z,hz⟩ := card_pos.mp p.property.1
    have ez : a = z := le_antisymm (min'_le _ _ (sub hz))
      ((show z ≤ b from le_max' _ _ (sub hz)).trans_eq e.symm)
    exact (hn (span p sub (ez ▸ hz) (e ▸ ez ▸ hz))).elim
  have left : interval (s.erase a) := by
    intro x hx y hy t l r
    obtain ⟨nx,mx⟩ := mem_erase.mp hx
    have lt : a < x := lt_of_le_of_ne (min'_le _ _ mx) nx.symm
    exact mem_erase.mpr ⟨(lt.trans_le l).ne',h x mx y (mem_erase.mp hy).2 t l r⟩
  have right : interval (s.erase b) := by
    intro x hx y hy t l r
    obtain ⟨ny,my⟩ := mem_erase.mp hy
    have lt : y < b := lt_of_le_of_ne (le_max' _ _ my) ny
    exact mem_erase.mpr ⟨(r.trans_lt lt).ne,h x (mem_erase.mp hx).2 y my t l r⟩
  have la := named left ⟨b,mem_erase.mpr ⟨Ne.symm e,hb⟩⟩
  have rb := named right ⟨a,mem_erase.mpr ⟨e,ha⟩⟩
  refine ⟨{s.erase a,s.erase b},insert_subset la (singleton_subset_iff.mpr rb),card_le_two,?_,?_⟩
  · intro t ht
    rcases mem_insert.mp ht with rfl | hr
    · exact erase_ssubset ha
    rw [mem_singleton.mp hr]
    exact erase_ssubset hb
  intro p _ sub hn
  by_cases pa : a ∈ p.val
  · exact ⟨s.erase b,by simp,subset_erase.mpr ⟨sub,fun pb => hn (span p sub pa pb)⟩⟩
  exact ⟨s.erase a,by simp,subset_erase.mpr ⟨sub,pa⟩⟩

def instanceOf (X : Type*) [Fintype X] [LinearOrder X] : Input X := fullInput univ hull

lemma full (p : Label X) : Support (instanceOf X) p :=
  .inr ⟨p,.inl (.inl (full_raw.mpr ⟨⟨mem_univ _,mem_univ _⟩,Subset.rfl⟩))⟩

lemma admissible : Admissible (instanceOf X) hull :=
  ⟨fun p _ => into p,singleton_hull,fun p _ _ _ => smallest (convex p),full_tests _ _⟩

lemma table [Nonempty X] : PairTable (instanceOf X) hull := by
  refine ⟨named (fun _ _ _ _ _ _ _ => mem_univ _) univ_nonempty,?_⟩
  intro s hs
  obtain ⟨p,_,rfl⟩ := mem_image.mp hs
  exact split (convex p) ((card_pos.mp p.property.1).mono (into p))

end Intervals

/-- `thm:sharp` Interval profiles require the quadratic number of vertices. -/
theorem sharp_binary (n : ℕ) (hn : 0 < n) :
    ∃ i : Input (Fin n), (∀ p, Support i p) ∧ BinaryBounded i (n * (n - 1) + 1) ∧
      ¬ BinaryBounded i (n * (n - 1)) := by
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let μ := Intervals.hull (X:=Fin n)
  let i := Intervals.instanceOf (Fin n)
  have all : ∀ p, Support i p := Intervals.full
  have a : Admissible i μ := Intervals.admissible
  have eq : domain i = univ := by
    ext p
    rw [domain_mem]
    exact iff_of_true (all p) (mem_univ _)
  have h := (quadratic_bound i all).mp
    ((binary_pairs i all).mpr ⟨μ,a,Intervals.table⟩)
  rw [Fintype.card_fin] at h
  refine ⟨i,all,h,?_⟩
  rintro ⟨V,_,G,cap,b,r⟩
  obtain ⟨ν,c,C,l,k⟩ := (local_criterion G i).mp r
  have s := (domain_shape.mp a).1
  have t := (domain_shape.mp c).1
  rw [eq] at s t
  have he : ν = μ := funext fun p => match_sets s t c.tests (mem_univ p)
  subst ν
  have low := binary_lower i μ a all _ ⟨V,inferInstance,G,rfl,b,C,l,k⟩
  have inj : Function.Injective μ := Intervals.unique
  rw [card_image_of_injective _ inj,card_univ,label_count,Fintype.card_fin] at low
  omega

end TreeThresholdsDraft.Proof
