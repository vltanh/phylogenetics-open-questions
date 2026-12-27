module

public import FixedTreeParsimony.CutDefs
public import FixedTreeParsimony.Restriction
public import Mathlib.Algebra.BigOperators.Fin

set_option autoImplicit false

@[expose] public section

namespace FixedTreeParsimony

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

variable {g : Augmentation} {B k : ℕ} {T : Tree} {a : Finset Arc}
    {data : Alignment} {R : Fin data.length → Fin data.length → Prop}

theorem best (hg : g.relaxed T B) (c : Site) :
    ∃ v, Feasible g c v ∧ ∀ j, Feasible g c j → v ≤ j := by
  have h : ∃ v, Feasible g c v := by
    let σ := fun u => c ((g.labels u).getD 0)
    exact ⟨_,_,Augmentation.noTransfers hg,σ,by intro v _ x h; simp [σ,h],rfl⟩
  exact ⟨_,Nat.find_spec h,fun _ => Nat.find_min' h⟩

theorem min_positive {c : Site} (hg : g.relaxed T B)
    {x y} (hx : x ∈ leafLabels T) (hy : y ∈ leafLabels T)
    (hd : c x ≠ c y) (h : Feasible g c k) : 1 ≤ k := by
  obtain ⟨a,ha,σ,hσ,rfl⟩ := h
  obtain ⟨s⟩ := hg.1.wiring
  obtain ⟨u,hu,hx⟩ := label_exists hx
  obtain ⟨v,hv,hy⟩ := label_exists hy
  obtain ⟨h1,hl⟩ := s.node _ hu
  obtain ⟨h2,hm⟩ := s.node _ hv
  by_contra! hk
  have hh : Resolve.Stable a (fun z => σ z = c x) := by
    intro e he
    have ho : σ e.1 = σ e.2 := by
      by_contra hn
      have hc : 0 < changes a σ := card_pos.mpr ⟨_,mem_filter.mpr ⟨he,hn⟩⟩
      omega
    dsimp only
    rw [ho]
  have hc := (reaches hg ha hh h2).mp
    ((reaches hg ha hh h1).mpr (hσ _ h1 x (hl.trans hx)))
  exact hd (hc.symm.trans (hσ _ h2 y (hm.trans hy)))

theorem sum_index {α : Type} (f : α → ℕ) (l : List α) :
    (l.map f).sum = ∑ i, f (l.get i) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    exact (Fin.sum_univ_succ (fun i : Fin (l.length + 1) => f ((x::l).get i))).symm

theorem partition_min {allow : Augmentation → Prop}
    (wide : ∀ g, allow g → g.relaxed T B) (h : ChoiceDecision allow data k R) :
    ∃ g : Augmentation, g.relaxed T B ∧ ∃ fee : Site → ℕ,
      (∀ c, Feasible g c (fee c)) ∧ (data.map fee).sum ≤ k := by
  obtain ⟨g,hg,a,σ,ha,_,hs,hk⟩ := h
  replace hg := wide g hg
  choose fee hf using best hg
  refine ⟨g,hg,fee,fun c => (hf c).1,?_⟩
  rw [sum_index]
  exact le_trans (sum_le_sum fun i _ =>
    (hf _).2 _ ⟨_,ha i,σ i,hs i,rfl⟩) hk

theorem uniform (hg : g.valid T B) (ha : g.isSwitching a)
    (fee : Site → ℕ) (hk : (data.map fee).sum ≤ k)
    (h : ∀ c ∈ data, ∃ σ, AtTips g c σ ∧ changes a σ ≤ fee c) :
    AugmentationDecision T B data k := by
  have hx (i : Fin data.length) := h _ (List.get_mem data i)
  choose σ hσ using hx
  rw [sum_index] at hk
  exact ⟨g,hg,a,ha,σ,fun i => (hσ i).1,(sum_le_sum fun i _ => (hσ i).2).trans hk⟩

theorem AugmentationDecision.project (h : AugmentationDecision T B data k) :
    PartitionDecision T B data k R := by
  obtain ⟨g,hg,a,ha,σ,hσ,h⟩ := h
  exact ⟨g,hg,fun _ => a,σ,fun _ => ha,fun _ _ _ => rfl,hσ,h⟩

theorem all_block :
    PartitionDecision T B data k (fun _ _ => True) ↔ AugmentationDecision T B data k := by
  refine ⟨?_,fun h => h.project⟩
  rintro ⟨g,hg,a,σ,ha,he,hσ,hk⟩
  by_cases h : 0 < data.length
  · let z : Fin data.length := ⟨0,h⟩
    exact ⟨g,hg,a z,ha z,σ,hσ, (sum_congr rfl (fun i _ =>
      congrArg (fun b => changes b (σ i)) (he z i trivial))).le.trans hk⟩
  · have hl : data.length = 0 := by omega
    exact ⟨g,hg,_,Augmentation.take hg,σ,hσ,by simp [hl]⟩

namespace Wiring

variable (s : Wiring T g.vertices g.vertical g.root g.labels)

def blocked (e : Edge) := decide (∃ d ∈ s.run e, ∃ f ∈ g.transfers, d.2 = f.2)

theorem bills : count T (mass s.blocked) ≤ g.transfers.card := by
  let A := (treeArcs T).filter (fun e => s.blocked e)
  have he : count T (mass s.blocked) = A.card := by
    unfold count mass
    have hh (x : Bool) : x.toNat = if x then 1 else 0 := by cases x <;> rfl
    simp only [hh,sum_boole,Nat.cast_id,A]
  rw [he]
  have hx (e : Edge) : ∃ f, e ∈ A → f ∈ g.transfers ∧ ∃ d ∈ s.run e, d.2 = f.2 := by
    by_cases h : e ∈ A
    · obtain ⟨d,hd,f,hf,he⟩ := of_decide_eq_true (mem_filter.mp h).2
      exact ⟨f,fun _ => ⟨hf,_,hd,he⟩⟩
    · exact ⟨(.inr 0,.inr 0),fun he => (h he).elim⟩
  choose f hf using hx
  apply card_le_card_of_injOn f (fun _ h => (hf _ h).1)
  intro e he d hd eq
  obtain ⟨a,ha,ha'⟩ := (hf _ he).2
  obtain ⟨b,hb,hb'⟩ := (hf _ hd).2
  exact s.owners (mem_filter.mp he).1 (mem_filter.mp hd).1 ha hb
    (ha'.trans (by rw [eq,hb']))

theorem toll (hg : g.relaxed T B) (ha : g.isSwitching a) (σ : Vertex → Bool) :
    count T (debit s.blocked (σ ∘ s.atV)) ≤ changes a σ := by
  let P := fun e : Edge => s.blocked e = false ∧ σ (s.atV e.1) ≠ σ (s.atV e.2)
  let A := (treeArcs T).filter P
  let X := a.filter (fun e => σ e.1 ≠ σ e.2)
  have he : count T (debit s.blocked (σ ∘ s.atV)) = A.card := by
    have hh (e : Edge) : debit s.blocked (σ ∘ s.atV) e = if P e then 1 else 0 := by
      unfold debit P diff
      simp only [Function.comp_apply]
      split <;> split <;> grind
    simp only [count,hh,sum_boole,Nat.cast_id,A]
  rw [he]
  have hx (e : Edge) : ∃ d, e ∈ A → d ∈ X ∧ d ∈ s.run e := by
    by_cases h : e ∈ A
    · obtain ⟨he,hn,hd⟩ := mem_filter.mp h
      have h' : ∃ d ∈ s.run e, σ d.1 ≠ σ d.2 := by
        by_contra! hh
        apply hd
        exact line_pass (P := fun z => σ (s.atV e.1) = σ z)
          (w := s.w e) (x := s.atV e.1) rfl (fun d hd h => h.trans (hh _ hd))
      obtain ⟨d,hd,hc⟩ := h'
      have h1 := (s.arcs d).mpr ⟨_,he,hd⟩
      have h2 : d ∈ a := Augmentation.keep hg ha h1 (by
        intro f hf h
        have h3 : s.blocked e = true := decide_eq_true ⟨_,hd,_,hf,h.symm⟩
        exact Bool.false_ne_true (hn.symm.trans h3))
      exact ⟨d,fun _ => ⟨mem_filter.mpr ⟨h2,hc⟩,hd⟩⟩
    · exact ⟨(.inr 0,.inr 0),fun he => (h he).elim⟩
  choose f hf using hx
  apply card_le_card_of_injOn f (fun _ h => (hf _ h).1)
  intro e he d hd eq
  exact s.owners (mem_filter.mp he).1 (mem_filter.mp hd).1 (hf _ he).2 (hf _ hd).2
    (congrArg Prod.snd eq)

end Wiring

/-- One mask works for all switchings and all columns of the same network. -/
theorem screening (hg : g.relaxed T B) :
    ∃ D : Mask, count T (mass D) ≤ B ∧ ∀ c m, Feasible g c m →
      ∃ σ, Match T c σ ∧ count T (debit D σ) ≤ m := by
  obtain ⟨s⟩ := hg.1.wiring
  refine ⟨s.blocked,s.bills.trans hg.2.1,?_⟩
  rintro c m ⟨a,ha,σ,hσ,rfl⟩
  refine ⟨σ ∘ s.atV,?_,s.toll hg ha σ⟩
  intro u hu x h
  obtain ⟨hv,hl⟩ := s.node _ hu
  exact hσ _ hv _ (hl.trans h)

end
end FixedTreeParsimony
