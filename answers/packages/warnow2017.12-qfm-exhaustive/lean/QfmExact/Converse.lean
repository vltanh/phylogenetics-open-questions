module

public import QfmExact.Records

@[expose] public section

namespace QfmExact

open Finset

variable {t : Tree} {L R p : Rooted} {A B C D X : Side} {d : ℕ}

variable {i j : Input} {m : ℕ → ℕ} {W : Side}


private theorem singleton {out : Splits} (r : Runs i out) (x : ℕ) (hx : x ∈ i.taxa) :
    ({x} : Side) ∈ out := by
  induction r with
  | base => exact mem_union_left _ (mem_image_of_mem (fun t => ({t} : Side)) hx)
  | @divide i S A d q u v sz init f hd hq _ _ l r =>
    have h (B C : Side) (b : ℕ) (w : Splits) (hb : b ∉ B)
        (p : x ∈ B) (s : ({x} : Side) ∈ w) : ({x} : Side) ∈ lift B C b w := by
      have n : b ≠ x := fun e => hb (e.symm ▸ p)
      exact mem_image.mpr ⟨_,s,by simp [n,inter_eq_left.mpr (singleton_subset_iff.mpr p)]⟩
    by_cases p : x ∈ A
    · exact mem_union_left _ (h _ _ _ _ (mem_sdiff.mp hd).2 p (l (mem_insert_of_mem p)))
    have xp := mem_sdiff.mpr (And.intro hx p)
    exact mem_union_right _ (h _ _ _ _ (fun e => (mem_sdiff.mp e).2 hq) xp
      (r (mem_insert_of_mem xp)))

private theorem complete_division (reg : Regular i) (prod : ProductSupports i m)
    (pos : PositiveMass i.taxa m)
    (ih : ∀ j : Input, ∀ w : ℕ → ℕ, j.taxa.card < i.taxa.card → Regular j →
      ProductSupports j w → PositiveMass j.taxa w → ∃ out, Runs j out)
    (sz : 4 ≤ i.taxa.card) (start : AdmissibleStart i A) (f : Refines i A B) :
    ∃ out, Runs i out ∧ B ∈ out := by
  obtain ⟨_,p,_⟩ := f.stopPass
  obtain ⟨sub,l,r⟩ := p.1
  have child (C : Side) (d : ℕ) (sc : C ⊆ i.taxa) (fresh : d ∈ i.taxa \ C)
      (big : 2 ≤ (i.taxa \ C).card) : ∃ out, Runs (i.restrict C d) out := by
    have nd := (mem_sdiff.mp fresh).2
    apply ih _ _ _ (reg.restrict nd) (arbitrary_supports _ _ C d sc nd prod)
      (mass_contract _ _ m d sc fresh pos).1
    change (insert d C).card < _
    rw [card_insert_of_notMem nd]
    have h := card_sdiff_add_card_eq_card sc
    omega
  obtain ⟨d,hd⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) r)
  obtain ⟨q,hq⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) l)
  obtain ⟨u,hu⟩ := child B d sub hd r
  have e := Finset.sdiff_sdiff_eq_self sub
  obtain ⟨v,hv⟩ := child _ q (sdiff_subset (s := i.taxa) (t := B)) (by rwa [e]) (by rwa [e])
  refine ⟨_,Runs.divide sz start f hd hq hu hv,mem_union_right _ ?_⟩
  have hh := singleton hv q (mem_insert_self _ _)
  have h : q ∉ i.taxa \ B := fun t => (mem_sdiff.mp t).2 hq
  exact mem_image.mpr ⟨_,hh,by simp [h]⟩

private theorem complete_run (reg : Regular i) (prod : ProductSupports i m)
    (pos : PositiveMass i.taxa m) : ∃ out, Runs i out := by
  induction h : i.taxa.card using Nat.strong_induction_on generalizing i m with
  | ind n ih =>
    by_cases e : i.taxa.card ≤ 3
    · exact ⟨_,Runs.base e⟩
    have sz : 4 ≤ i.taxa.card := by omega
    obtain ⟨A,a⟩ := regular_start reg prod pos sz
    obtain ⟨B,b⟩ := refinement_exists _ _ a.1
    obtain ⟨out,r,_⟩ := complete_division reg prod pos
      (fun _ _ lt r p s => ih _ (lt.trans_eq h) r p s rfl) sz a b
    exact ⟨_,r⟩

theorem necessary_screen (tree : Tree) (mass : ℕ → ℕ) (size : 5 ≤ tree.taxa.card)
    (positive : PositiveMass tree.taxa mass)
    (correct : ∀ out, Runs (Input.ofTree tree mass) out → out = tree.splits) :
    Checked tree mass := by
  intro A start ne
  apply (pass_screen_iff _ A start).mpr
  intro moves p
  by_contra! nogain
  have sz : 5 ≤ (Input.ofTree tree mass).taxa.card := size
  obtain ⟨out,r,k⟩ := complete_division (tree_regular tree mass) (tree_supports tree mass)
    positive (fun _ _ _ h p s => complete_run h p s) (by omega)
    ⟨start,fun e => by omega⟩ (.stop p nogain)
  exact ne (correct out r ▸ k)

theorem screen_characterizes_recovery (bound : ℕ) :
    ScreenBound bound ↔ ∀ tree : Tree, ∀ mass : ℕ → ℕ,
      3 ≤ tree.taxa.card → PositiveMass tree.taxa mass → TotalMass tree.taxa mass ≤ bound →
      Runs (Input.ofTree tree mass) tree.splits ∧
        ∀ out, Runs (Input.ofTree tree mass) out → out = tree.splits := by
  refine ⟨screened_recovery bound,fun h t m p b sz => ?_⟩
  exact necessary_screen t m sz p (h t m (by omega) p b).2

end QfmExact
