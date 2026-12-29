module

public import CoopVerify.SearchDefs
public import CoopVerify.Core
public import CoopVerify.Profile

set_option autoImplicit false

@[expose] public section

namespace CoopVerify

open Finset
open scoped NNReal BigOperators

noncomputable section

open scoped Classical

variable {M V E I : Type} {H : Supply V E} {Q : Layout V M}
    {w v : M → List Bits} {code : I → M → Reading}

lemma Sample.start {join : (M → Reading) → Prop} (h : Sample w join code) (i : I) (j : M) :
    (code i j).start ∈ (code i j).states := by
  obtain ⟨_,s,y,_,_,t⟩ := (h _).mp ⟨i,rfl⟩
  rw [← t]
  exact at_start _ _

lemma Sample.all {join : (M → Reading) → Prop} (h : Sample w join code)
    (test : (M → Reading) → Prop) :
    Panel w join test ↔ ∀ i, test (code i) := by
  constructor
  · intro p i
    obtain ⟨j,s,y,a,b,t⟩ := (h _).mp ⟨i,rfl⟩
    rw [←t] at j ⊢
    exact p s y a b j
  intro p s y a b
  dsimp only
  intro j
  obtain ⟨i,r⟩ := (h _).mpr ⟨j,s,y,a,b,rfl⟩
  exact r ▸ p i

def readingChoice (t : Reading) (s : Bits) := if s ∈ t.states then s else t.start

def Layout.query (Q : Layout V M) (code : I → M → Reading) : CoreQuery V (M × Bits) I :=
  { first := fun d => Q.first d.1
    last := fun d => Q.last d.1
    left := fun i d => (readingChoice (code i d.1) d.2).1
    right := fun i d => (readingChoice (code i d.1) d.2).2
    pins := fun i => Q.pins (code i) }

lemma equivalent (eq : ∀ j, profile (w j) = profile (v j)) (h : Sample v Q.join code)
    (r : M → List E) :
    Q.fits w H r ↔ (Q.query code).ok H (fun d => r d.1) := by
  unfold Layout.fits CoreQuery.ok
  rw [show ∀ test, Panel w Q.join test ↔ Panel v Q.join test from fun test =>
    ⟨transfer eq _ test,transfer (fun j => (eq j).symm) _ test⟩, h.all]
  constructor
  · rintro ⟨a,b⟩
    refine ⟨fun d => a d.1,fun i => ?_⟩
    obtain ⟨c,p,u⟩ := b i
    refine ⟨c,p,fun d => u d.1 (readingChoice (code i d.1) d.2) ?_⟩
    unfold readingChoice
    split
    · assumption
    exact h.start i _
  rintro ⟨a,b⟩
  refine ⟨fun j => a (j,idle),fun i => ?_⟩
  obtain ⟨c,p,u⟩ := b i
  refine ⟨c,p,fun j s m => ?_⟩
  simpa [Layout.query,readingChoice,m] using u (j,s)

lemma solve [Fintype I] (eq : ∀ j, profile (w j) = profile (v j))
    (h : Sample v Q.join code) :
    (∃ r, Q.fits w H r) ↔
      (∀ j, ∃ p, Journey H (Q.first j) p (Q.last j)) ∧
      ∃ weight : E → ℕ, (∀ e, weight e ≤ Fintype.card I) ∧
        ∀ pick : V → V → List E,
          (∀ x y, (∃ p, Journey H x p y) → Best H weight x y (pick x y)) →
          Q.fits v H (fun j => pick (Q.first j) (Q.last j)) := by
  constructor
  · rintro ⟨r,t⟩
    have fit := (equivalent eq h r).mp t
    obtain ⟨_,p,l,z⟩ := price_test.mp ⟨_,fit⟩
    exact ⟨fun j => ⟨_,t.1 j⟩,p,l,fun g b =>
      (equivalent (fun _ => rfl) h _).mpr (z g b)⟩
  rintro ⟨_,p,_,z⟩
  obtain ⟨f,g⟩ := minimize H p
  exact ⟨_, (equivalent eq h _).mpr ((equivalent (fun _ => rfl) h _).mp (z f g))⟩

end
end CoopVerify
