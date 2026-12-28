module

public import BinetCounts.Profiles

@[expose] public section
namespace BinetCounts

open Finset

variable (E : Edges) [DecidableRel E] (X : Taxa)

theorem root_choices (n : Net) :
    networkAt E X n ↔
    (leafAt E X n ∨ Join (cuts E X .fork) (networkAt E) (networkAt E) Net.fork n) ∨
    Join (cuts E X .gall) (sideAt E) (networkAt E) Side.attach n := by
  constructor
  · intro h
    cases n with
    | leaf a => exact .inl (.inl ⟨a,(fit_leaf a).mp h,rfl⟩)
    | fork l r =>
      obtain ⟨hc,h₁,h₂⟩ := (fit_fork l r).mp h
      exact .inl (.inr ⟨_,hc,l,r,h₁,h₂,rfl⟩)
    | gall a l r b =>
      obtain ⟨hc,h₁,h₂⟩ := (fit_gall ⟨a,l,r⟩ b).mp h
      exact .inr ⟨_,hc,_,_,h₁,h₂,rfl⟩
  · rintro ((⟨a,ha,rfl⟩ | ⟨⟨A,B⟩,hc,l,r,h₁,h₂,rfl⟩) |
        ⟨⟨A,B⟩,hc,s,b,h₁,h₂,rfl⟩)
    · exact (fit_leaf a).mpr ha
    · have ha : l.taxa = A := network_taxa h₁
      have hb : r.taxa = B := network_taxa h₂
      subst A B
      exact (fit_fork l r).mpr ⟨hc,h₁,h₂⟩
    · have ha : s.taxa = A := side_taxa h₁
      have hb : b.taxa = B := network_taxa h₂
      subst A B
      exact (fit_gall s b).mpr ⟨hc,h₁,h₂⟩

theorem forest_choices (l : List Net) :
    forestAt E X l ↔ emptyAt X l ∨
      Join (cuts E X .cons) (networkAt E) (forestAt E) List.cons l := by
  constructor
  · intro h
    cases l with
    | nil =>
      have hx := forest_taxa h
      exact .inl ⟨by simpa only [labelsList, List.toFinset_nil] using hx.symm,rfl⟩
    | cons a l =>
      obtain ⟨hc,h₁,h₂⟩ := (fit_cons a l).mp h
      exact .inr ⟨_,hc,a,l,h₁,h₂,rfl⟩
  · rintro (⟨rfl,rfl⟩ | ⟨⟨A,B⟩,hc,a,t,h₁,h₂,rfl⟩)
    · simp [forestAt, Fits, labelsList, relList, canonicalList]
    · have ha : a.taxa = A := network_taxa h₁
      have hb : (labelsList t).toFinset = B := forest_taxa h₂
      subst A B
      exact (fit_cons a t).mpr ⟨hc,h₁,h₂⟩

theorem left_nonempty {A B : Taxa} (h : (A,B) ∈ cuts E X .sides)
    {l : List Net} (hl : forestAt E A l) : l ≠ [] := by
  rintro rfl
  obtain ⟨x,hx,_⟩ := (mem_cuts.mp h).2
  rw [← forest_taxa hl] at hx
  simp [labelsList] at hx

theorem side_choices (s : Side) :
    sideAt E X s ↔ Join (cuts E X .sides) (forestAt E) (forestAt E) grouped s := by
  constructor
  · intro h
    obtain ⟨a,l,r⟩ := s
    obtain ⟨hc,h₁,h₂⟩ := (fit_side a l r).mp h
    exact ⟨_,hc,_,_,h₁,h₂,rfl⟩
  · rintro ⟨⟨A,B⟩,hc,l,r,h₁,h₂,rfl⟩
    have ha : (labelsList l).toFinset = A := forest_taxa h₁
    have hb : (labelsList r).toFinset = B := forest_taxa h₂
    subst A B
    cases l with
    | nil => exact False.elim (left_nonempty E X hc h₁ rfl)
    | cons a l => exact (fit_side a l r).mpr ⟨hc,h₁,h₂⟩

end BinetCounts
