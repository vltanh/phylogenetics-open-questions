module

public import OrderedDisplays.TriangleModel
public import OrderedDisplays.Registry
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace OrderedDisplays

namespace Network



namespace Triangle

lemma unequal : top ≠ low := by
  intro h
  have e := congrArg height h
  norm_num [height,top,low] at e

lemma occurrence (m s : Bool) (x : Taxon) :
    Path (graph m s) (some (.inl x)) (route m s x) := by
  have ht : Path (graph m s) (some top) [(top,none,1)] := .go (.inl ⟨rfl,rfl⟩) .root
  have hl : Path (graph m s) (some low) [(low,some top,1),(top,none,1)] :=
    .go (.inr (.inl ⟨rfl,rfl⟩)) ht
  cases x with
  | none => exact .go (.inr (.inr (.inl ⟨rfl,rfl⟩))) .root
  | some x =>
    rw [route]
    split
    · rename_i h
      exact .go (.inr (.inr (.inr ⟨x,rfl,by simp [arc,h]⟩))) ht
    · rename_i h
      exact .go (.inr (.inr (.inr ⟨x,rfl,by simp only [arc,h,ite_false]⟩))) hl

lemma functional (m s : Bool) (v : Node Taxon) (a b : Arc Taxon)
    (ha : graph m s v a) (hb : graph m s v b) : a = b := by
  rcases ha with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨x,rfl,rfl⟩
  · symm; simpa [graph,top,low] using hb
  · symm; simpa [graph,top,low] using hb
  · symm; simpa [graph,top,low] using hb
  · symm; simpa [graph,top,low] using hb

lemma actual (m s : Bool) (i : Key Taxon) (p : Route Taxon)
    (h : Realizes (graph m s) i p) : p = route m s i.1 := by
  by_contra hn
  exact h.1.conflict (occurrence _ _ _) hn
    (fun _ _ _ ha hb => functional m s _ _ _ (h.1.mem ha) ((occurrence m s i.1).mem hb))

lemma observer (m s : Bool) (i j : Key Taxon) (d : ℝ) :
    display (graph m s) i j d ↔
      length (route m s i.1) = i.2 ∧ length (route m s j.1) = j.2 ∧
      Common (route m s i.1) (route m s j.1) d := by
  constructor
  · rintro ⟨p,q,hi,hj,hc⟩
    have he := actual _ _ _ _ hi
    have hf := actual _ _ _ _ hj
    subst p q
    exact ⟨hi.2,hj.2,hc⟩
  · rintro ⟨hi,hj,hc⟩
    exact ⟨_,_,⟨occurrence _ _ _,hi⟩,⟨occurrence _ _ _,hj⟩,hc⟩

lemma common_cons {X : Type} {p q : Route X} {a : Step X} {d : ℝ} :
    Common (a::p) q d ↔ ((a::p) <:+ q ∧ d ≤ length (a::p)) ∨ Common p q d := by
  constructor
  · rintro ⟨u,hp,hq,hd⟩
    rcases List.suffix_cons_iff.mp hp with e|e
    · subst u; exact .inl ⟨hq,hd⟩
    · exact .inr ⟨u,e,hq,hd⟩
  · rintro (⟨hq,hd⟩|⟨u,hp,hq,hd⟩)
    · exact ⟨_,self_suffix _,hq,hd⟩
    · exact ⟨_,hp.trans (List.suffix_cons _ _),hq,hd⟩

lemma common_nil {X : Type} {q : Route X} {d : ℝ} : Common [] q d ↔ d ≤ 0 := by
  constructor
  · rintro ⟨_,hp,_,hd⟩
    rw [List.suffix_nil.mp hp] at hd
    exact hd
  · exact fun hd => ⟨[],self_suffix _,bottom_suffix _,hd⟩

lemma root_lengths (m s x : Bool) : length (route m s (some x)) = 4 := by
  rw [route]
  split <;> norm_num [length]

lemma overlaps (s : Bool) (x y : Taxon) (d : ℝ) :
    Common (route false s x) (route false s y) d ↔
    Common (route true s x) (route true s y) d := by
  rcases x with _|(_|_) <;> rcases y with _|(_|_) <;> cases s <;>
    norm_num [route,common_cons,common_nil,List.suffix_cons_iff,length,top,low]
  all_goals
    constructor <;> intro h <;> left
    all_goals first | rcases h with h|h|h|h <;> linarith | rcases h with h|h|h <;> linarith

theorem same_view (s : Bool) : display (graph false s) = display (graph true s) := by
  funext i j d
  have e (x : Taxon) : length (route false s x) = length (route true s x) := by
    cases x
    · rfl
    · rw [root_lengths,root_lengths]
  rw [observer,observer,e,e,overlaps]

theorem different_child (m x : Bool) : reticulate m x ↔ x = m := by
  simp only [reticulate,graph,show ∀ m, (Sum.inl (some m) : Node Taxon) ≠ top from
    fun _ => by simp [top],show ∀ m, (Sum.inl (some m) : Node Taxon) ≠ low from
    fun _ => by simp [low],false_and,false_or,Sum.inl.injEq,Option.some.injEq]
  cases m <;> cases x <;> simp [arc,unequal]

theorem tied_paths (m : Bool) :
    route m false (some m) ≠ route m true (some m) ∧
    Realizes (fun u a => ∃ s, graph m s u a) (some m,4) (route m false (some m)) ∧
    Realizes (fun u a => ∃ s, graph m s u a) (some m,4) (route m true (some m)) := by
  refine ⟨by simp [route],⟨(occurrence m false _).mono (fun _ _ ha => ⟨false,ha⟩),
    root_lengths _ _ _⟩,⟨(occurrence m true _).mono (fun _ _ ha => ⟨true,ha⟩),root_lengths _ _ _⟩⟩

theorem same_ordered_law {A : Type} (p r : ℝ) (e : Display Taxon → A → ℝ) (w : List A) :
    (binary p r).law (fun s => e (display (graph false s))) w =
      (binary p r).law (fun s => e (display (graph true s))) w := by
  simp only [same_view]

end Triangle

end Network

end OrderedDisplays
