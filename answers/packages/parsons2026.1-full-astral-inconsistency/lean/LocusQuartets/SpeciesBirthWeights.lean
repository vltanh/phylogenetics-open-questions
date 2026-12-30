module

public import LocusQuartets.SpeciesBirthTagged

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets.Species.Tagged

open Root
open scoped Classical

variable {α : Type*} [DecidableEq α] {k : ℕ} (g : Tagged α k)

def sides (f : Frame α) : Set (Set α) := {{f.x,f.y},{f.z,f.w}}

private structure Compatible (p q : Pattern) : Prop where
  colors : ∀ m, Root.colors p m = Root.colors q m
  choices : ∀ m, Root.choices p m = Root.choices q m
  hidden : p.hidden = q.hidden
  paired : ∀ m, Root.colors p m = 2 → (pairing p m = .xy ↔ pairing q m = .xy)

private theorem pairing_iff (p : Pattern) (m : ℕ) :
    pairing p m = .xy ↔ present m p.x = present m p.y := by
  simp only [pairing,beq_iff_eq]
  split_ifs <;> simp_all

private theorem opposite (p : Pattern) (m : ℕ) (hc : colors p m = 2) :
    present m p.x = present m p.y ↔ present m p.z = present m p.w := by
  have hb (i : ℕ) : present m i ≤ 1 := by unfold present; split <;> omega
  unfold colors at hc
  have := hb p.x
  have := hb p.y
  have := hb p.z
  have := hb p.w
  omega

private theorem compatible {f h : Frame α} (he : sides f = sides h) :
    Compatible (g.locus.pattern f) (g.locus.pattern h) := by
  simp only [sides,Set.pair_eq_pair_iff] at he
  refine ⟨?_,?_,rfl,?_⟩
  · intro m
    rcases he with ⟨⟨a,b⟩|⟨a,b⟩,⟨c,d⟩|⟨c,d⟩⟩|⟨⟨a,b⟩|⟨a,b⟩,⟨c,d⟩|⟨c,d⟩⟩ <;>
      simp only [Root.colors,Locus.pattern,a,b,c,d] <;> ac_rfl
  · intro m
    rcases he with ⟨⟨a,b⟩|⟨a,b⟩,⟨c,d⟩|⟨c,d⟩⟩|⟨⟨a,b⟩|⟨a,b⟩,⟨c,d⟩|⟨c,d⟩⟩ <;>
      simp only [Root.choices,Locus.pattern,a,b,c,d] <;> ac_rfl
  · intro m hc
    rw [pairing_iff,pairing_iff]
    rcases he with ⟨e,_⟩ | ⟨_,e⟩
    · rcases e with ⟨a,b⟩|⟨a,b⟩ <;> simp only [Locus.pattern,a,b,eq_comm]
    · rw [opposite _ _ hc]
      rcases e with ⟨a,b⟩|⟨a,b⟩ <;> simp only [Locus.pattern,a,b,eq_comm]

private theorem Compatible.accept {p q : Pattern} (h : Compatible p q) (a b e : ℕ) :
    accepts p .xy a b e = accepts q .xy a b e := by
  have s (i j : Split) : (i == j) = true ↔ i = j := by cases i <;> cases j <;> decide
  apply Bool.eq_iff_iff.mpr
  simp only [accepts,Bool.and_eq_true,Bool.or_eq_true,s,beq_iff_eq,← h.colors]
  have := h.paired a
  have := h.paired b
  tauto

private theorem Compatible.scores {p q : Pattern} (h : Compatible p q)
    (agg : Bool) (t : Root.Tree) (e w : ℕ) :
    score p agg .xy t e w = score q agg .xy t e w := by
  induction t generalizing e w with
  | leaf => rfl
  | join l r ih jh => simp only [score,spec,h.hidden,h.colors,h.choices,h.accept,ih,jh]; rfl

private theorem same {f h : Frame α} (he : sides f = sides h) (agg : Bool) :
    g.weight agg f = g.weight agg h := by
  have ht := g.leaves
  unfold weight
  cases hg : g.genealogy with
  | none => rfl
  | some t =>
    rw [hg] at ht
    cases agg
    · simpa only [Bool.false_eq_true,ite_false,score_exclusion ht] using
        (g.compatible he).scores false t 0 1
    · simpa only [ite_true,score_locus ht] using (g.compatible he).scores true t 0 1

/-- The vector of split weights read from a single tagged genealogy.
Both the order of the sides and the order within a side are immaterial. -/
def weights (agg : Bool) : Weights α := fun A C =>
  if h : ∃ f : Frame α, sides f = {A,C} then g.weight agg h.choose else 0

theorem symmetric (agg : Bool) (A C : Set α) :
    g.weights agg A C = g.weights agg C A := by
  unfold weights
  rw [Set.pair_comm A C]

theorem frame (agg : Bool) (f : Frame α) :
    f.weight (g.weights agg) = (g.weight agg f : ℝ) := by
  have h : ∃ h : Frame α, sides h = {{f.x,f.y},{f.z,f.w}} := ⟨f,rfl⟩
  rw [Frame.weight,weights,dite_eq_left h,g.same (h := f) h.choose_spec]

end LocusQuartets.Species.Tagged
