module

public import QfmExact.Refinement

@[expose] public section

namespace QfmExact

open Finset

variable {t : Tree} {L R p : Rooted} {A B C D X : Side} {d : ℕ}

variable {i j : Input} {m : ℕ → ℕ} {W : Side}

theorem three_star (size : t.taxa.card = 3) : star t.taxa = t.splits := by
  ext C
  unfold star
  rw [mem_union,mem_image,mem_image]
  constructor
  · rintro (⟨x,hx,rfl⟩|⟨x,hx,rfl⟩)
    · exact Tree.single hx
    · rw [← sdiff_singleton_eq_erase]; exact Tree.reverse (Tree.single hx)
  intro h
  obtain ⟨hc,ss⟩ := Tree.bounds h
  have lt := card_lt_card ss
  have pos := card_pos.mpr hc
  by_cases k : C.card = 1
  · obtain ⟨x,rfl⟩ := card_eq_one.mp k
    exact .inl ⟨x,ss.1 (mem_singleton_self _),rfl⟩
  have e : (t.taxa \ C).card = 1 := by rw [card_sdiff_of_subset ss.1]; omega
  obtain ⟨x,hx⟩ := card_eq_one.mp e
  have u : x ∈ t.taxa := (mem_sdiff.mp (hx.symm ▸ mem_singleton_self _ : x ∈ t.taxa \ C)).1
  exact .inr ⟨x,u,by rw [← sdiff_singleton_eq_erase,← hx,Finset.sdiff_sdiff_eq_self ss.1]⟩

theorem four_sat (sz : t.taxa.card = 4) (pos : PositiveMass t.taxa m)
    (fs : Feasible (Input.ofTree t m) A) :
    0 < (Input.ofTree t m).satisfied A ↔ A ∈ t.splits := by
  have sub : A ⊆ t.taxa := fs.1
  have asz : A.card = 2 := by
    have h1 := fs.2.1
    have h2 : 2 ≤ (t.taxa \ A).card := fs.2.2
    rw [card_sdiff_of_subset sub] at h2
    omega
  have h0 : t.taxa.powersetCard 4 = {t.taxa} := by rw [← sz,powersetCard_self]
  have p : 0 < t.taxa.prod m := Finset.prod_pos pos
  have eq : t.splits.image (fun B => B ∩ t.taxa) = t.splits :=
    (image_congr (g := id) fun _ hb => inter_eq_left.mpr (side_sub hb)).trans image_id
  by_cases h : A ∈ t.splits <;>
    simp [Input.satisfied,Input.ofTree,h0,eq,inter_eq_left.mpr sub,asz,h,p]

theorem admissible_exists (t : Tree) (m : ℕ → ℕ) (pos : PositiveMass t.taxa m)
    (sz : 4 ≤ t.taxa.card) : ∃ A, AdmissibleStart (Input.ofTree t m) A := by
  obtain ⟨A,ha,w,h⟩ := t.edgeExists sz
  have f : Feasible (Input.ofTree t m) A := ⟨side_sub ha,w,h⟩
  exact ⟨A,f,fun e => (four_sat e pos f).mpr ha⟩

theorem no_flip_four (f : Feasible i A) (sz : i.taxa.card = 4) (x : ℕ) :
    ¬ Eligible i A ∅ x := by
  rintro ⟨hx,hflip⟩
  have two (V : Side) (fv : Feasible i V) : V.card = 2 := by
    have h := card_sdiff_add_card_eq_card fv.1
    have a := fv.2.1
    have b := fv.2.2
    omega
  have k := two A f
  have e := two _ hflip
  unfold flip at e
  split at e
  next m => rw [card_erase_of_mem m] at e; omega
  next m => rw [card_insert_of_notMem m] at e; omega

theorem no_change_four (sz : i.taxa.card = 4) (r : Refines i A B) : B = A := by
  cases r with
  | stop => rfl
  | @improve _ best _ moves p seen gain _ _ =>
    cases moves with
    | nil =>
      obtain ⟨j,hj,e⟩ := seen
      simp [after] at e
      simp [e] at gain
    | cons x ms =>
      have b := (trail_cons.mp (pass_iff.mp p).2).1
      exact False.elim (no_flip_four p.1 sz x b.1)

theorem terminal_edge (pos : PositiveMass t.taxa m) (sz : 4 ≤ t.taxa.card)
    (checked : 5 ≤ t.taxa.card → Checked t m)
    (adm : AdmissibleStart (Input.ofTree t m) A) (r : Refines (Input.ofTree t m) A B) :
    B ∈ t.splits ∧ Feasible (Input.ofTree t m) B := by
  obtain ⟨ms,p,low⟩ := r.stopPass
  refine ⟨?_,p.1⟩
  by_cases h : t.taxa.card = 4
  · rw [no_change_four h r]
    exact (four_sat h pos adm.1).mp (adm.2 h)
  by_contra ne
  obtain ⟨C,k,c⟩ := checked_improvement t m (checked (by omega)) B ms ne p
  exact c.not_ge (low C k)

theorem mass_bound (p : PositiveMass X m) : X.card ≤ TotalMass X m := by
  unfold TotalMass
  simpa using sum_le_sum (s := X) (f := fun _ => 1) (g := m) (fun i hi => p i hi)

theorem mass_contract (X A : Side) (m : ℕ → ℕ) (d : ℕ) (sub : A ⊆ X) (hd : d ∈ X \ A)
    (pos : PositiveMass X m) :
    PositiveMass (insert d A) (childMass X A m d) ∧
    TotalMass (insert d A) (childMass X A m d) = TotalMass X m := by
  have k := (mem_sdiff.mp hd).2
  have same (i : ℕ) (hi : i ∈ A) : childMass X A m d i = m i := by
    simp [childMass,show i ≠ d from fun e => k (e ▸ hi)]
  constructor
  · intro i hi
    rcases mem_insert.mp hi with rfl|h
    · simp only [childMass,ite_true]
      exact Finset.sum_pos (fun _ h => pos _ (mem_sdiff.mp h).1) ⟨_,hd⟩
    rw [same i h]
    exact pos _ (sub h)
  unfold TotalMass
  rw [sum_insert k,sum_congr (s₁ := A) rfl same]
  simp only [childMass,ite_true]
  exact sum_sdiff (f := m) sub

end QfmExact
