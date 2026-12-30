module

public import LocusQuartets.SpeciesBirthMarks

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets.Species

open Kingman.Bounded
open Root (lineages birth score Split)
open scoped Classical

variable {α : Type*} [DecidableEq α] [Finite α] {B : Full α}

/-- The ranked ancestral genealogy carries one score contrast per test. -/
def ancestral (m : ℕ) (G : Root.Tree → ℝ) :=
  ((Root.histories (Root.size m - 1) m).map (fun h => (h.1 : ℝ) * G h.2)).sum / Root.count m

theorem ancestral_mean {β : Type*} (a : Draw β) (m : ℕ) (G : β → Root.Tree → ℝ) :
    a.mean (fun i => ancestral m (G i)) = ancestral m (fun g => a.mean (fun i => G i g)) := by
  simp only [Draw.mean,ancestral,← mul_div_assoc,← Finset.sum_div]
  congr 1
  generalize Root.histories (Root.size m - 1) m = L
  induction L with
  | nil => simp
  | cons h L ih =>
    simp only [List.map_cons,List.sum_cons,mul_add,Finset.sum_add_distrib,ih]
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring

namespace Mother

def miss (B : Full α) (f : Frame α) (agg : Bool) (F : ℝ → ℝ) :=
  rootTest Kingman.unmerged (mask f B.tree.tips) agg .xy .xz F

theorem miss_fair (B : Full α) (f : Frame α) (agg : Bool) (F : ℝ → ℝ) :
    miss B f agg F = fair F :=
  Kingman.unmerged_fair (all_four f (fun a _ => B.covers a)) _ _ _ (by decide) _

def fairMenu : Menu 1 := (⟨1,0,0⟩ : Report 1).pure
def erasedMenu : Menu 1 := (⟨0,0,0⟩ : Report 1).pure

theorem fair_cycle (F : ℝ → ℝ) : fairMenu.cycle F = fair F := by
  simp [fairMenu,Menu.cycle,Report.pure,← Finset.sum_div,ite_mul,fair]
  ring

theorem erased_cycle (F : ℝ → ℝ) : erasedMenu.cycle F = F 0 := by
  simp [erasedMenu,Menu.cycle,Report.pure,← Finset.sum_div,ite_mul]
  ring

private theorem light {S m : ℕ} (hm : lineages 31 ⊆ lineages m)
    (hy : 1 ∉ lineages S) (hz : 2 ∉ lineages S) (hw : 3 ∉ lineages S) :
    Kingman.Ordinary (birth S) m 1 2 3 := by
  obtain ⟨_,h₁,h₂,h₃,_⟩ := Root.Birth.slots hm
  refine ⟨by decide,by decide,by decide,?_,?_,?_,⟨h₁,h₂,h₃⟩,?_,?_⟩
  · simp only [birth,Root.Birth.carriers,← Root.mem_lineages,hy,↓reduceIte,Nat.or_zero]
  · simp only [birth,Root.Birth.carriers,← Root.mem_lineages,hz,↓reduceIte,Nat.or_zero]
  · simp only [birth,Root.Birth.carriers,← Root.mem_lineages,hw,↓reduceIte,Nat.or_zero]
  · simp only [birth,Root.Birth.mem_carriers]; omega
  intro a b c d ha hb
  have he : 4 ∈ lineages a ↔ 4 ∈ lineages c := ha 4 (by decide) (by decide) (by decide)
  have hd : Disjoint (lineages b) (lineages S) ↔ Disjoint (lineages d) (lineages S) := by
    have h (i : ℕ) (hi : i ∈ lineages S) : i ∈ lineages b ↔ i ∈ lineages d :=
      hb i (by rintro rfl; contradiction) (by rintro rfl; contradiction)
        (by rintro rfl; contradiction)
    rw [Finset.disjoint_right,Finset.disjoint_right]
    exact ⟨fun v i hi h' => v hi ((h _ hi).mpr h'),fun v i hi h' => v hi ((h _ hi).mp h')⟩
  have hc : Root.Birth.conflict S a b = false ↔ Root.Birth.conflict S c d = false := by
    rw [Root.Birth.conflict_iff,Root.Birth.conflict_iff,he,hd]
  change Root.Birth.conflict S a b = Root.Birth.conflict S c d
  exact Bool.eq_iff_iff.mpr (by simpa using not_congr hc)

omit [DecidableEq α] [Finite α] in
theorem light_menu {S m : ℕ} (hm : lineages 31 ⊆ lineages m)
    (hy : 1 ∉ lineages S) (hz : 2 ∉ lineages S) (hw : 3 ∉ lineages S) (agg : Bool) :
    ∃ d : Menu 1, ∀ F, d.cycle F = rootTest (birth S) m agg .xy .xz F := by
  have h := light hm hy hz hw
  have hg : Kingman.BoundedReport m 1 (fun s g => score (birth S) agg s g 0 1) := by
    intro g hg s
    apply (Root.score_bound hg).trans
    rw [h.copies_card]
    have hs : Kingman.carriers (birth S) m ⊆ {0,4} := by
      intro i hi
      rcases Root.Birth.mem_carriers.mp (Kingman.carrier_mem hi).2 with hi | ⟨hi,_⟩ <;> simp [hi]
    exact (Finset.card_le_card hs).trans (by decide)
  obtain ⟨d,hd⟩ := Kingman.cyclic_menu h.pos hg (h.cycle_law agg)
  exact ⟨d,fun F => (hd F).2⟩

end Mother

namespace Site

variable (s : Site B) (f : Frame α) (agg : Bool)

/-- A loss erases all marked species below its branch. If all four marks
survive, the ancestral coalescent runs on the surviving mothers. -/
def loss (F : ℝ → ℝ) :=
  if s.tree.count (focus f) = 0 then
    rootTest Kingman.unmerged (Mother.mask f (B.tree.tips \ s.tree.tips)) agg .xy .xz F
  else F 0

theorem loss_quiet : ∃ q : Quiet, ∀ F, q.run agg F = s.loss f agg F := by
  by_cases h : s.tree.count (focus f) = 0
  · have hs : focus f ⊆ B.tree.tips \ s.tree.tips := by
      intro a ha
      apply Finset.mem_sdiff.mpr
      refine ⟨B.covers a, fun he => ?_⟩
      have hm : a ∈ s.tree.marks (focus f) := Finset.mem_inter.mpr ⟨he,ha⟩
      rw [Finset.card_eq_zero.mp h] at hm
      contradiction
    refine ⟨.ordinary Mother.fairMenu,fun F => ?_⟩
    simp only [Quiet.run,Mother.fair_cycle,loss,h,↓reduceIte]
    exact (Kingman.unmerged_fair (Mother.all_four f hs) agg _ _ (by decide) F).symm
  · exact ⟨.ordinary Mother.erasedMenu,fun F => by
      simp [Quiet.run,loss,h,Mother.erased_cycle]⟩

variable {f} (hf : f.Shows B.topology)

/-- One bit for every affected mother, including unmarked species. -/
def affected := Mother.mask (s.order hf).frame s.tree.tips

def input := Mother.input (s.order hf).frame B

theorem covers : lineages 31 ⊆ lineages (s.input hf) := Mother.contains _ _

theorem affected_count :
    (lineages (s.affected hf) ∩ lineages 15).card = s.tree.count (focus f) := by
  rw [affected,Mother.focal_count,(s.order hf).aligned.1]
  rfl

theorem affected_pair (h : 2 ≤ s.tree.count (focus f)) :
    0 ∈ lineages (s.affected hf) ∧ 1 ∈ lineages (s.affected hf) := by
  rw [affected,Mother.zero,Mother.one]
  exact (s.order hf).shared h

theorem no_daughter_anchor (h : s.tree.count (focus f) = 2) (g : Root.Tree) :
    Root.Birth.eligible (s.affected hf) g = false := by
  obtain ⟨hx,hy⟩ := s.affected_pair hf h.ge
  obtain ⟨hz,hw⟩ := (s.order hf).pair h
  exact Root.Birth.eligible_xy hx hy (fun h => hz ((Mother.two _ _).mp h))
    (fun h => hw ((Mother.three _ _).mp h)) g

/-- The daughter has one lineage at the ancestral population. At most
two affected marks rule out every daughter-internal anchor. -/
def external (F : ℝ → ℝ) := rootTest (birth (s.affected hf)) (s.input hf) agg .xy .xz F

def shared (h : 2 ≤ s.tree.count (focus f)) (d : Horizon)
    (σ : Kingman.Bounded.Schedule) : SharedBirth :=
  ⟨s.input hf,s.affected hf,s.covers hf,(s.affected_pair hf h).1,
    (s.affected_pair hf h).2,.xz,by decide,σ,consecutive,d⟩

theorem external_quiet (h : s.tree.count (focus f) ≤ 2) :
    ∃ q : Quiet, ∀ F, q.run agg F = s.external agg hf F := by
  by_cases he : s.tree.count (focus f) = 2
  · let a := s.shared hf he.ge .unbounded (B.schedule (.separate α) f)
    refine ⟨.shared a,fun F => ?_⟩
    simp only [Quiet.run,a,shared,SharedBirth.run,SharedBirth.atTree,s.no_daughter_anchor hf he,
      Bool.false_eq_true,ite_false,external,rootTest]
  · obtain ⟨hy,hz,hw⟩ := (s.order hf).rare (by omega)
    obtain ⟨d,hd⟩ := Mother.light_menu (S := s.affected hf) (s.covers hf)
      (fun h => hy ((Mother.one _ _).mp h)) (fun h => hz ((Mother.two _ _).mp h))
      (fun h => hw ((Mother.three _ _).mp h)) agg
    exact ⟨.ordinary d,hd⟩

variable (hm : s.tree.count (focus f) = 3 ∨ s.tree.count (focus f) = 4)

def daughter (d : Horizon) (ν : Counts α) :=
  s.shared hf (by omega) d (Tree.restrict ν s.valid hm).2

/-- Test the full score by adding the daughter vote only on eligible
ancestral genealogies. -/
def internal (d : Horizon) (F : ℝ → ℝ) :=
  ancestral (s.input hf) fun g =>
    let y := (score (birth (s.affected hf)) agg .xy g 0 1 : ℝ) -
      score (birth (s.affected hf)) agg .xz g 0 1
    if Root.Birth.eligible (s.affected hf) g then
      Tree.coalescent s.valid hm consecutive d .xz (fun x => F (y+x))
    else F y

theorem internal_eq (d : Horizon) (F : ℝ → ℝ) :
    s.internal agg hf hm d F = (Tree.conditionedInputs s.valid hm consecutive d).mean
      (fun ν => (s.daughter hf hm d ν).run agg F) := by
  let a := s.shared hf (by omega) d (B.schedule (.separate α) f)
  unfold internal
  rw [show (fun ν => (s.daughter hf hm d ν).run agg F) =
    (fun ν => ancestral (s.input hf) (fun g => (s.daughter hf hm d ν).atTree agg g F)) from rfl]
  rw [ancestral_mean]
  apply congrArg (ancestral (s.input hf))
  funext g
  exact (Tree.shared_at_tree s.valid hm a agg g F).symm

end Site
end LocusQuartets.Species
