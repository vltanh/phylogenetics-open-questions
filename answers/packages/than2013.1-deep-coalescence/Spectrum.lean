import Attainment
import Skeleton

namespace HeightProfile
namespace Skeleton

def height : Skeleton → Nat
  | .empty => 0
  | .node l r => max l.height r.height + 1

def layer (s : Skeleton) (h : Nat) : Nat :=
  match s with
  | .empty => 0
  | .node l r => (if s.height = h then 1 else 0) + l.layer h + r.layer h

def profile (s : Skeleton) := (List.range s.height).map (fun i => s.layer (i+1))

theorem height_zero (s : Skeleton) : s.height = 0 ↔ s = .empty := by
  cases s <;> simp [height]

theorem trim_height (s : Skeleton) : s.trim.height = s.height-1 := by
  induction s with
  | empty => rfl
  | node l r hl hr =>
    by_cases e : l=.empty ∧ r=.empty
    · obtain ⟨rfl,rfl⟩ := e; rfl
    · have hz : ¬(l.height=0 ∧ r.height=0) := by simpa [height_zero] using e
      simp only [trim,if_neg e,height,hl,hr]; omega

theorem trim_layer (s : Skeleton) (h : Nat) (hh : 0<h) :
    s.trim.layer h = s.layer (h+1) := by
  induction s with
  | empty => rfl
  | node l r hl hr =>
    by_cases e : l=.empty ∧ r=.empty
    · obtain ⟨rfl,rfl⟩ := e
      have nz : h ≠ 0 := by omega
      simp [trim,layer,height,nz]
    · have H := trim_height (node l r)
      have hp : 0 < (node l r).height := by simp [height]
      rw [trim,if_neg e] at H ⊢
      simp only [layer,hl,hr]
      split <;> split <;> omega

theorem buds_layer_one (s : Skeleton) : s.buds = s.layer 1 := by
  induction s with
  | empty => rfl
  | node l r hl hr =>
    by_cases e : l=.empty ∧ r=.empty
    · obtain ⟨rfl,rfl⟩ := e; rfl
    · have hz : ¬(l.height=0 ∧ r.height=0) := by simpa [height_zero] using e
      have hh : (node l r).height ≠ 1 := by simp only [height]; omega
      simp [buds,layer,hh,e,hl,hr]

theorem profile_cons (s : Skeleton) (ne : s ≠ .empty) :
    s.profile = s.buds :: s.trim.profile := by
  have hz : 0<s.height := by
    have hn : s.height ≠ 0 := fun z => ne (s.height_zero.mp z)
    omega
  have he : s.height = s.trim.height+1 := by have := trim_height s; omega
  unfold profile
  conv => lhs; arg 2; rw [he,List.range_succ_eq_map]
  simp only [List.map_cons,List.map_map,Function.comp_def]
  congr 1
  · exact s.buds_layer_one.symm
  · apply List.map_congr_left
    intro i _
    exact (trim_layer s (i+1) (by omega)).symm

theorem canonical (s : Skeleton) : Layers s s.profile := by
  by_cases e : s = .empty
  · subst s; exact .empty
  · rw [profile_cons s e]
    exact .cons e (canonical s.trim)
termination_by s.mass
decreasing_by have := s.accounting_trim; have := s.buds_pos e; omega

theorem layers_unique {s : Skeleton} {ks : List Nat} (h : Layers s ks) : s.profile = ks := by
  induction h with
  | empty => rfl
  | cons ne _ ih => rw [profile_cons _ ne,ih]

/-- Label every external slot, starting at offset a. -/
def label : Skeleton → Nat → BranchTree Nat
  | .empty, a => .leaf a
  | .node l r, a => .fork (l.label a) (r.label (a+l.mass+1))

theorem labels_range (s : Skeleton) (a : Nat) :
    (s.label a).labels = List.range' a (s.mass+1) := by
  induction s generalizing a with
  | empty => rfl
  | node l r hl hr =>
    simp only [label,BranchTree.labels,mass,hl,hr]
    have e : l.mass+r.mass+1+1=(l.mass+1)+(r.mass+1) := by omega
    rw [e]
    simp [Nat.add_assoc]
end Skeleton

namespace BranchTree
def skeleton : BranchTree α → Skeleton
  | .leaf _ => .empty
  | .fork l r => .node l.skeleton r.skeleton

theorem skeleton_height (g : BranchTree α) : g.skeleton.height=g.height := by
  induction g <;> simp_all [skeleton,Skeleton.height,height]

theorem skeleton_layer (g : BranchTree α) (h : Nat) : g.skeleton.layer h=g.width h := by
  induction g with
  | leaf => rfl
  | fork l r hl hr =>
    have e := skeleton_height (fork l r)
    change (Skeleton.node l.skeleton r.skeleton).height = _ at e
    simp only [skeleton,Skeleton.layer,width,hl,hr,e]

theorem skeleton_profile (g : BranchTree α) : g.skeleton.profile=g.widths := by
  simp [Skeleton.profile,widths,skeleton_height,skeleton_layer]

theorem skeleton_label (s : Skeleton) (a : Nat) : (s.label a).skeleton=s := by
  induction s generalizing a <;> simp_all [Skeleton.label,skeleton]

theorem profile_realized (ks : List Nat) :
    (∃ g : BranchTree Nat, g.labels.Nodup ∧ g.widths = ks) ↔ Admissible ks := by
  rw [← profile_iff]
  constructor
  · rintro ⟨g,_,rfl⟩
    exact ⟨g.skeleton, g.skeleton_profile ▸ g.skeleton.canonical⟩
  · rintro ⟨s,hs⟩
    refine ⟨s.label 0, ?_, ?_⟩
    · rw [s.labels_range]; exact List.nodup_range' 1
    · rw [← skeleton_profile,skeleton_label]; exact s.layers_unique hs

/-- Exact spectrum, expressed as the attained maximum over species trees,
for a fixed number of taxa and cherries. -/
theorem spectrum (n c d : Nat) :
    (∃ g : BranchTree Nat, g.labels.Nodup ∧ g.size=n ∧ g.width 1=c ∧
      (∀ s, g.labels.Perm s.labels → dc g s ≤ d) ∧
      ∃ s, g.labels.Perm s.labels ∧ dc g s=d) ↔
    (∃ ks : List Nat, Admissible ks ∧ ks.sum+1=n ∧ ks.headD 0=c ∧
      d+penalty ks=triangle (n-1)) := by
  have first (g : BranchTree Nat) : g.widths.headD 0=g.width 1 := by
    cases e : g.height with
    | zero =>
      have := g.width_above 1 (by omega)
      simp [widths,e,this]
    | succ h => simp [widths,e,List.range_succ_eq_map]
  constructor
  · rintro ⟨g,hv,rfl,rfl,hu,s,hs,hd⟩
    obtain ⟨m,hm,hmax⟩ := diameter_attained g hv
    have h1 := hu m hm
    have h2 := dc_add_penalty_le g s hv hs
    exact ⟨g.widths,(profile_realized _).mp ⟨g,hv,rfl⟩,g.widths_mass,first g,by omega⟩
  · rintro ⟨ks,had,hs,hc,hd⟩
    obtain ⟨g,hv,rfl⟩ := (profile_realized _).mpr had
    have sizeeq := g.widths_mass
    have seq : g.size=n := by omega
    refine ⟨g,hv,seq,(first g).symm.trans hc,?_,?_⟩
    · intro s h
      have := dc_add_penalty_le g s hv h
      rw [seq] at this
      omega
    · obtain ⟨s,h,eq⟩ := diameter_attained g hv
      rw [seq] at eq
      exact ⟨s,h,by omega⟩

end BranchTree
end HeightProfile
