module

public import FoldingGap.RepeatGene

@[expose] public section

noncomputable section
namespace FoldingGap
open Finset
open scoped Classical BigOperators

variable {V W U S I : Type} {N : Graph V S} {M : Graph W S} {F : Graph U S}

theorem Matches.compose (a : Matches N M) (b : Matches M F) : Matches N F := by
  obtain ⟨p,r,l,e⟩ := a
  obtain ⟨q,s,k,g⟩ := b
  exact ⟨p.trans q, (congrArg q r).trans s,
    fun i => (congrArg q (l i)).trans (k i),fun x y => (e x y).trans (g _ _)⟩

theorem Matches.symm (a : Matches N M) : Matches M N := by
  obtain ⟨p,r,l,e⟩ := a
  exact ⟨p.symm,by rw [← r,p.symm_apply_apply],
    fun i => by rw [← l,p.symm_apply_apply],
    fun x y => by rw [e,p.apply_symm_apply,p.apply_symm_apply]⟩

variable [Fintype S] [Fintype I] [Fintype V]

namespace Gene

theorem outgoing (T : Gene I S) (i : T.Core) (v : T.Code) :
    Arc T.network (.node i) v ↔
    (∃ j : T.Core, j.val ∈ T.branch i ∧ .node j = v) ∨ ∃ a, T.port i a ∧ T.gate a = v := by
  rw [T.arc,next]
  simp [inside,ports]

theorem Good.stretching {T : Gene I S} (ok : T.Good)
    {p : I} {a : S} (h : a ∈ T.buds p) (n : ℕ) :
    Matches T.network (T.repeatAt p a n).network := by
  let E := Equiv.ofBijective (stretch h n) (stretch_bijective h n)
  refine ⟨E,rfl,fun _ => rfl,?_⟩
  intro u v
  change _ ↔ Arc _ (stretch h n u) (stretch h n v)
  have inject := (stretch_bijective h n).1
  cases u with
  | plant =>
    rw [arc,stretch,arc,next,next,mem_singleton,mem_singleton,entry_eq ok,
      entry_eq (ok.repeat h n)]
    exact (inject.eq_iff (a := v) (b := .node ⟨T.root,ok.root⟩)).symm
  | tip b => simp [arc,next,stretch]
  | joint s =>
    rw [arc,stretch,arc,next,next,mem_singleton,mem_singleton]
    exact (inject.eq_iff (a := v) (b := .tip s.val)).symm
  | node i =>
    rw [outgoing,stretch]
    erw [(T.repeatAt p a n).outgoing]
    constructor
    · rintro (⟨j,e,rfl⟩|⟨b,q,rfl⟩)
      · exact .inl ⟨j,e,rfl⟩
      · exact .inr ⟨b,(same_port h).mpr q,(stretch_gate h n b).symm⟩
    · rintro (⟨j,e,f⟩|⟨b,q,f⟩)
      · exact .inl ⟨j,e,inject f⟩
      · exact .inr ⟨b,(same_port h).mp q,inject ((stretch_gate h n b).trans f)⟩

end Gene

theorem preimage_spectrum (ok : Valid N) (g : ℕ) :
    (∃ (J : Type) (_ : Fintype J) (T : Gene J S), T.Good ∧ T.well ∧
      Matches T.network N ∧ T.genes = g) ↔ Terminal N ∧ Fintype.card S + excess N ≤ g := by
  constructor
  · rintro ⟨J,inst,T,f,_,m,rfl⟩
    exact ⟨m.terminal f.valid ok f.terminal,preimage_lower ok f m⟩
  · rintro ⟨term,low⟩
    have f := ok.open_good term
    obtain ⟨a,ha⟩ := f.nonempty ok.openTree.root
    obtain ⟨p,_,h⟩ := f.occurs ha
    let n := g - (Fintype.card S + excess N)
    refine ⟨_,inferInstance,ok.openTree.repeatAt p a n,f.repeat h n,
      fun _ x => x.elim,(f.stretching h n).symm.compose (ok.open_matches term),?_⟩
    rw [Gene.repeat_genes,ok.exact_open term]
    exact Nat.add_sub_of_le low

end FoldingGap
