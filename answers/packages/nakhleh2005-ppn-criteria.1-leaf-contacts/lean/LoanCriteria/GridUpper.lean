module

public import LoanCriteria.GridLower

@[expose] public section

namespace LoanCriteria

open scoped Classical

private lemma reaches_date {V S : Type*} (G : Genetic V) (h : ℕ)
    (c : V → S) (hc : Continues G h c) (x : V) (t : ℕ) (hlt : G.date x < t)
    (hle : t ≤ h) :
    ∃ y, G.date y = t ∧ c y = c x ∧ y ≠ G.root ∧ c (G.parent y) = c y := by
  induction t with
  | zero => omega
  | succ t ih =>
    obtain ⟨u,hu,cu⟩ : ∃ u, G.date u = t ∧ c u = c x := by
      by_cases he : G.date x = t
      · exact ⟨x,he,rfl⟩
      obtain ⟨u,hu,cu,_⟩ := ih (by omega) (by omega)
      exact ⟨u,hu,cu⟩
    obtain ⟨y,py,dy,cy⟩ := hc u (by omega)
    refine ⟨y, by omega, cy.trans cu, ?_, by rw [py,cy]⟩
    intro hr
    rw [hr,G.fixed] at py
    rw [hr,← py] at dy
    omega

private lemma earliest {V S : Type*} [Fintype V] (G : Genetic V) (c : V → S)
    (onto : Function.Surjective c) :
    ∃ f : S → V, (∀ s, c (f s) = s) ∧ (∀ x, G.date (f (c x)) ≤ G.date x) ∧
      (∀ s, f s ∈ starts G G.parent c) ∧ f (c G.root) = G.root := by
  have aux (s : S) : ∃ v, c v = s ∧ ∀ u, c u = s → G.date v ≤ G.date u := by
    let m := Finset.univ.filter fun v => c v = s
    obtain ⟨x,hx⟩ := onto s
    obtain ⟨v,hv,av⟩ := m.exists_min_image G.date ⟨x, by simp [m,hx]⟩
    exact ⟨v,(Finset.mem_filter.mp hv).2,fun u hu => av u (by simp [m,hu])⟩
  choose f cf mf using aux
  refine ⟨f,cf,fun x => mf (c x) x rfl,?_,?_⟩
  · intro s
    rw [mem_starts]
    by_cases h : f s = G.root
    · exact .inl h
    exact .inr fun e => (G.earlier (f s) h).not_ge (mf s _ (e.trans (cf s)))
  · have root_min (x) : x ≠ G.root → G.date G.root < G.date x := by
      induction x using (measure G.date).wf.induction with
      | h x ih =>
        intro nx
        have lt := G.earlier x nx
        by_cases px : G.parent x = G.root
        · rwa [px] at lt
        exact (ih _ lt px).trans lt
    exact by_contra fun he => (root_min _ he).not_ge (mf _ _ rfl)

theorem join_origins {V S : Type*} [Fintype V] [Fintype S] (G : Genetic V) (h : ℕ)
    (grid : Grid G h) (c : V → S) (onto : Function.Surjective c) (hc : Continues G h c) :
    ∃ q, ConvexHistory G q c ∧ (∀ x, q x ≠ G.parent x → c (q x) = c x) ∧
      (transmissions G q c).card + Fintype.card S = (starts G G.parent c).card := by
  obtain ⟨f,cf,mf,sf,rf⟩ := earliest G c onto
  let leaders := Finset.univ.image f
  let D := starts G G.parent c \ leaders
  have notlead (x) (hx : x ∈ D) : f (c x) ≠ x :=
    fun e => (Finset.mem_sdiff.mp hx).2 (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,e⟩)
  have nr : G.root ∉ D := fun h => notlead G.root h rf
  have donors (x) : ∃ y, x ∈ D → G.date y = G.date x ∧ c y = c x ∧ y ∉ D := by
    by_cases ex : G.date (f (c x)) = G.date x
    · exact ⟨f (c x), fun _ => ⟨ex,cf _,fun e => (Finset.mem_sdiff.mp e).2
        (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩)⟩⟩
    obtain ⟨y,dy,cy,ny,py⟩ :=
      reaches_date G h c hc (f (c x)) (G.date x) (lt_of_le_of_ne (mf x) ex) (grid.last x)
    refine ⟨y, fun _ => ⟨dy,cy.trans (cf _),?_⟩⟩
    intro e
    exact (mem_starts.mp (Finset.mem_sdiff.mp e).1).elim ny (fun he => he py)
  choose donor hd using donors
  let q (x) := if x ∈ D then donor x else G.parent x
  have eq (x) (hx : x ∈ D) : q x = donor x := by simp [q,hx]
  have use (x) : q x ≠ G.parent x ↔ x ∈ D := by
    refine ⟨fun ne => by by_contra he; exact ne (by simp [q,he]),?_⟩
    intro hx ep
    have ht := (hd x hx).1
    rw [← eq x hx, ep] at ht
    exact (G.earlier x (by intro e; exact nr (e ▸ hx))).ne ht
  have same (x) (ne : q x ≠ G.parent x) : c (q x) = c x := by
    have hx := (use x).mp ne
    rw [eq x hx]
    exact (hd x hx).2.1
  have lead (x) (hx : x ∈ starts G q c) : f (c x) = x := by
    rcases mem_starts.mp hx with rfl | nx
    · exact rf
    have e : q x = G.parent x := by_contra fun h => nx (same x h)
    have orig : x ∈ starts G G.parent c := mem_starts.mpr (.inr (by rwa [← e]))
    have mem : x ∈ leaders := by_contra fun H =>
      (use x).mpr (Finset.mem_sdiff.mpr ⟨orig,H⟩) e
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp mem
    rw [cf]
  refine ⟨q,⟨⟨by simp [q,nr,G.fixed],fun x => if x ∈ D then 1 else 0,?_⟩,?_⟩,same,?_⟩
  · intro x ne
    have hx := (use x).mp ne
    rw [eq x hx]
    exact ⟨(hd x hx).1,by simp [hx,(hd x hx).2.2]⟩
  · intro x hx y hy e
    exact (lead x hx).symm.trans ((congrArg f e).trans (lead y hy))
  · have ht : transmissions G q c = D := by
      ext x
      exact mem_transmissions.trans ⟨fun e => (use x).mp e.1,
        fun hx => ⟨(use x).mpr hx,same x ((use x).mpr hx)⟩⟩
    have sub : leaders ⊆ starts G G.parent c := by
      intro x hx
      obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hx
      exact sf s
    have size : leaders.card = Fintype.card S := by
      rw [show leaders = Finset.univ.image f from rfl,
        Finset.card_image_of_injective _ (Function.LeftInverse.injective cf),Finset.card_univ]
    rw [ht,← size]
    exact Finset.card_sdiff_add_card_eq_card sub

theorem exact_loan_optimum {V S : Type*} [Fintype V] [Fintype S] (G : Genetic V) (h : ℕ)
    (grid : Grid G h) (tip : V → S) (seen : ∀ s, ∃ x, G.date x = h ∧ tip x = s)
    (c : V → S) (best : OptimalColor G h tip c) :
    (∃ q, ConvexHistory G q c ∧ (transmissions G q c).card + Fintype.card S =
      (starts G G.parent c).card) ∧
    ∀ d q, Extension G h tip d → ConvexHistory G q d →
      (starts G G.parent c).card ≤ (transmissions G q d).card + Fintype.card S := by
  have onto : Function.Surjective c := by
    intro s
    obtain ⟨x,hx,ex⟩ := seen s
    exact ⟨x, (best.1 x hx).trans ex⟩
  obtain ⟨q,hq,_,eq⟩ := join_origins G h grid c onto (optimal_continues G h grid tip c best)
  refine ⟨⟨q,hq,eq⟩,?_⟩
  intro d r ext hr
  have cmp := Prod.Lex.le_iff.mp (best.2 d ext)
  have le : (starts G G.parent c).card ≤ (starts G G.parent d).card :=
    cmp.elim (fun lt => le_of_lt lt) (fun e => le_of_eq e.1)
  rw [Nat.add_comm]
  exact le.trans (genetic_lower_bound G r d hr)

end LoanCriteria
