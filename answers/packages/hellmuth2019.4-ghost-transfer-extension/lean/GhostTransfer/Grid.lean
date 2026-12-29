module

public import GhostTransfer.Optimal
public import GhostTransfer.GridData

set_option autoImplicit false

@[expose] public section

namespace GhostTransfer
noncomputable section
open scoped Classical
open Finset
namespace Grid

variable {K : Type} [Fintype K] [DecidableEq K] (z : K)
open Gene

theorem copy_support {b c : Bool} {i j : K} {s : Species K}
    (h : Support (family z) (.copy b c i j) s) : s = (b,c,i) := by
  obtain ⟨v,_,p,rfl⟩ := h
  rcases Relation.ReflTransGen.cases_head p with e|⟨w,hw,_⟩
  · subst v
    rfl
  · exact (edge_parent (family z) hw rfl).elim

theorem pair_support {b : Bool} {i j : K} {s : Species K}
    (h : Support (family z) (.pair b i j) s) :
    s = (b,false,i) ∨ s = (b,true,j) := by
  obtain ⟨v,hv,hp,hs⟩ := h
  rcases Relation.ReflTransGen.cases_head hp with he|⟨w,hw,wp⟩
  · subst v
    contradiction
  · have e : parent w = .pair b i j := hw.2.1
    have sw : Support (family z) w s := ⟨v,hv,wp,hs⟩
    cases w with
    | origin | pair => contradiction
    | copy d c k l =>
      cases c
      · simp only [parent,Gene.pair.injEq] at e
        obtain ⟨rfl,rfl,rfl⟩ := e
        exact Or.inl (copy_support z sw)
      · simp only [parent,Gene.pair.injEq] at e
        obtain ⟨rfl,rfl,rfl⟩ := e
        exact Or.inr (copy_support z sw)

theorem origin_side {s : Species K} (h : Support (family z) .origin s) : s.1 = false := by
  obtain ⟨v,hv,p,hs⟩ := h
  rcases Relation.ReflTransGen.cases_head p with e|⟨w,hw,wp⟩
  · subst v
    contradiction
  · have sw : Support (family z) w s := ⟨v,hv,wp,hs⟩
    have he : parent w = .origin := hw.2.1
    have hc : crossed w = false := hw.2.2
    cases w with
    | origin => exact (hw.1 rfl).elim
    | pair b i j =>
      rcases pair_support z sw with rfl|rfl <;> exact hc
    | copy _ c _ _ => cases c <;> contradiction

theorem grid_observed : Observed (family z) where
  nonzero := ⟨.pair true z z,rfl⟩
  speciation := by
    intro u h
    change kind u = .speciation at h
    cases u with
    | origin | copy => contradiction
    | pair b i j =>
      refine ⟨.copy b false i j,.copy b true j i,by simp [family],rfl,by simp [family],rfl,?_⟩
      rintro s ⟨x,y⟩
      have eq := (copy_support z x).symm.trans (copy_support z y)
      simp at eq
  transfer := by
    intro v h s p
    change crossed v = true at h
    cases v with
    | origin | copy => contradiction
    | pair b i j =>
      have zero := origin_side z p.1
      rcases pair_support z p.2 with rfl|rfl
      all_goals
        change b = false at zero
        change b = true at h
        exact Bool.false_ne_true (zero.symm.trans h)

def row (s : Species K) (j : K) : Leaf (family z) :=
  ⟨.copy s.1 s.2.1 s.2.2 j,rfl⟩

theorem grid_frequency (s : Species K) : frequency (family z) s = Fintype.card K := by
  have inj : Function.Injective (row z s) := by
    intro i j h
    exact (Gene.copy.inj (congrArg Subtype.val h)).2.2.2
  have eq : (univ.filter (fun l : Leaf (family z) => (family z).species l.val = s)) =
      univ.image (row z s) := by
    ext l
    constructor
    · intro h
      have he := (mem_filter.mp h).2
      obtain ⟨u,hu⟩ := l
      change kind u = .leaf at hu
      cases u with
      | origin | pair => contradiction
      | copy b c i j =>
        change (b,c,i) = s at he
        subst s
        exact mem_image.mpr ⟨j,mem_univ _,rfl⟩
    · intro h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨mem_univ _,rfl⟩
  rw [frequency,eq,card_image_of_injective _ inj,card_univ]

theorem contains_pair (s : Species K) (j : K) : Support (family z) (atPair s j) s := by
  rcases s with ⟨b,c,i⟩
  refine ⟨.copy b c i j,rfl,.single ?_,rfl⟩
  cases c <;> exact ⟨by simp [family],rfl,rfl⟩

theorem other {s t : Species K} {j : K} (h : Support (family z) (atPair s j) t)
    (ne : t ≠ s) : t.2.2 = j := by
  rcases s with ⟨b,c,i⟩
  cases c
  · rcases pair_support z (b := b) (i := i) (j := j) h with he|rfl
    · contradiction
    · rfl
  · rcases pair_support z (b := b) (i := j) (j := i) h with rfl|he
    · rfl
    · contradiction

theorem grid_saturated : Saturated (family z) := by
  intro s _
  refine ⟨univ.image (atPair s),⟨?_,?_⟩,?_⟩
  · intro u h
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    exact ⟨by unfold atPair; split <;> rfl,contains_pair z s j⟩
  · intro u hu v hv ne t su sv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    by_contra hn
    exact ne (congrArg (atPair s) ((other z su hn).symm.trans (other z sv hn)))
  · have inj : Function.Injective (atPair s) := by
      intro i j h
      unfold atPair at h
      split at h <;> simp_all
    rw [grid_frequency z s,card_image_of_injective _ inj,card_univ]

end Grid

/-- `thm:grid` Disjoint grids of cherries require a hybrid per species and attain the copy surplus. -/
theorem grid_sharp {K : Type} [Fintype K] [DecidableEq K] (z : K) (h : 2 ≤ Fintype.card K) :
    let I := Grid.family z
    Observed I ∧ Saturated I ∧
    ∃ A : Sketch I, A.host.Regular ∧ Dated I A.host A.image (geneTime I) A.incoming ∧
      ExactSupport I A.host A.image ∧ A.host.hybrids.card = 4 * Fintype.card K ∧
      A.host.excess = 4 * Fintype.card K * (Fintype.card K - 1) ∧
      ∀ (W : Type) [Fintype W] (N : Host W (Grid.Species K)) (μ : Grid.Gene K → Locus W),
        N.Endpoints → ExactSupport I N μ →
        A.host.hybrids.card ≤ N.hybrids.card ∧ A.host.excess ≤ N.excess := by
  let I := Grid.family z
  have sat := Grid.grid_saturated z
  have obs := Grid.grid_observed z
  have every : shared I = univ := by
    ext s
    rw [shared, mem_filter, Grid.grid_frequency]
    exact ⟨And.left,fun m => ⟨m,h⟩⟩
  have total : Fintype.card (Grid.Species K) = 4 * Fintype.card K := by
    simp [Grid.Species,Fintype.card_prod]
    omega
  obtain ⟨A,ok,r,f,b,e,g⟩ :=
    optimal I (observed_species_count I obs) (observed_safe I obs) (observed_diverse I obs) sat
  refine ⟨obs,sat,A,ok,r,f,?_,?_,g⟩
  · rw [b,every,card_univ,total]
  · rw [e,← frequency_total I,every]
    simp [I,Grid.grid_frequency,total]

end
end GhostTransfer
