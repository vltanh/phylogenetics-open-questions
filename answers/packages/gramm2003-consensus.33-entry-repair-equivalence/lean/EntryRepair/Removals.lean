module

public import EntryRepair.Graph
public import EntryRepair.Protected

@[expose] public section

namespace EntryRepair

variable {R C : Type}

theorem row_coloring (M : Matrix R C Bool) (d : R → Bool) :
    Colored (RowAdj M) d ↔
      ∃ s : R → Bool, ∃ h : Bool → C → Bool, Fits (erase M (fun r _ => d r)) s h := by
  constructor
  · rintro ⟨f, proper⟩
    let side (r : R) := f (.inr r)
    refine ⟨side, (consistent_iff_fits _ _).mp ?_⟩
    intro r s c a b hr hs he
    cases er : d r <;> cases es : d s <;> simp [erase, er, es] at hr hs
    exact Classical.byContradiction fun ne =>
      proper (.inr r) (.inr s) ⟨c,a,b,hr,hs,ne⟩ er es he
  · rintro ⟨side,h,fit⟩
    refine ⟨Sum.elim Empty.elim side, ?_⟩
    rintro (_ | r) (_ | s) e hr hs <;> try contradiction
    obtain ⟨c,a,b,ha,hb,ne⟩ := e
    intro eq
    exact ne (fits_consistent _ _ h fit r s c a b
      (by simpa [erase, show d r = false from hr] using ha)
      (by simpa [erase, show d s = false from hs] using hb) eq)

private theorem mixed_of_diff (M : Matrix R C Bool) {r s : R} {c : C} {a b : Bool}
    (ha : M r c = some a) (hb : M s c = some b) (ne : a ≠ b) : Mixed M c := by
  cases a <;> cases b <;> first | contradiction | exact ⟨r,s,ha,hb⟩ | exact ⟨s,r,hb,ha⟩

private theorem common_opposite {x y z : Bool} (h : x ≠ z) (g : y ≠ z) : x = y :=
  (Bool.eq_not_of_ne h).trans (Bool.eq_not_of_ne g).symm

private theorem column_sign (M : Matrix R C Bool) (d : C → Bool)
    (side : R → Bool) (ok : ConsistentPartition (erase M (fun _ c => d c)) side)
    (c : C) : ∃ bit : Bool, d c = false → Mixed M c →
      ∀ r a, M r c = some a → (side r ^^ a) = bit := by
  by_cases hm : Mixed M c
  · obtain ⟨u,v,hu,hv⟩ := hm
    refine ⟨side u, ?_⟩
    intro hd _ r a ha
    have diff {x y : R} (hx : M x c = some false) (hy : M y c = some true) :
        side x ≠ side y := by
      intro eq
      have no := ok x y c false true (by simpa [erase, hd] using hx)
        (by simpa [erase, hd] using hy) eq
      contradiction
    cases a
    · simpa using common_opposite (diff ha hv) (diff hu hv)
    · simpa using (Bool.eq_not_of_ne (diff hu ha)).symm
  · exact ⟨false, fun _ h => False.elim (hm h)⟩

theorem column_coloring (M : Matrix R C Bool) (d : C → Bool) :
    Colored (ColumnAdj M) d ↔
      ∃ s : R → Bool, ∃ h : Bool → C → Bool, Fits (erase M (fun _ c => d c)) s h := by
  classical
  constructor
  · rintro ⟨f, proper⟩
    let side (r : R) := f (.inl (r,false))
    have pair (r : R) (b : Bool) : f (.inl (r,b)) = (side r ^^ b) := by
      cases b
      · simp [side]
      · have h := proper (.inl (r,true)) (.inl (r,false)) ⟨rfl,by decide⟩ trivial trivial
        simpa [side] using Bool.eq_not_of_ne h
    refine ⟨side, (consistent_iff_fits _ _).mp ?_⟩
    intro r s c a b hr hs same
    cases hd : d c <;> simp [erase, hd] at hr hs
    apply Classical.byContradiction
    intro ne
    have hm := mixed_of_diff M hr hs ne
    have ha := proper (.inl (r,a)) (.inr c) ⟨hm,hr⟩ trivial hd
    have hb := proper (.inl (s,b)) (.inr c) ⟨hm,hs⟩ trivial hd
    have eq := common_opposite ha hb
    rw [pair, pair, same] at eq
    exact ne (Bool.xor_right_inj.mp eq)
  · rintro ⟨side,h,fit⟩
    have signs := column_sign M d side (fits_consistent _ _ _ fit)
    let f : Sum (R × Bool) C → Bool := fun v => match v with
      | .inl (r,a) => side r ^^ a
      | .inr c => !(Classical.choose (signs c))
    have edge (r : R) (a : Bool) (c : C) (e : Mixed M c ∧ M r c = some a)
        (hd : d c = false) : f (.inl (r,a)) ≠ f (.inr c) := by
      change (side r ^^ a) ≠ !(Classical.choose (signs c))
      rw [Classical.choose_spec (signs c) hd e.1 r a e.2]
      simp
    refine ⟨f, ?_⟩
    rintro (⟨r,a⟩ | c) (⟨s,b⟩ | t) e hx hy
    · rcases e with ⟨rfl,ne⟩
      exact fun eq => ne (Bool.xor_right_inj.mp eq)
    · exact edge r a t e hy
    · exact Ne.symm (edge s b c e hx)
    · exact False.elim e

theorem row_budget_oct (M : Matrix R C Bool) (rows : List R)
    (distinct : rows.Nodup) (cover : ∀ r, r ∈ rows) (k : Nat) :
    RowBudget M rows k ↔ OCT (copies (RowAdj M) k) k := by
  rw [← protected_iff_oct _ rows distinct cover]
  simp only [Protected, RowBudget, row_coloring]

theorem column_budget_oct (M : Matrix R C Bool) (cols : List C)
    (distinct : cols.Nodup) (cover : ∀ c, c ∈ cols) (k : Nat) :
    ColumnBudget M cols k ↔ OCT (copies (ColumnAdj M) k) k := by
  rw [← protected_iff_oct _ cols distinct cover]
  simp only [Protected, ColumnBudget, column_coloring]

theorem actual_cost (M : Matrix R C Bool) (mask : R → C → Bool)
    (cells : List (R × C)) :
    cost cells (fun _ _ => 1) M (erase M mask) = (cells.filter (actual M mask)).length := by
  induction cells with
  | nil => rfl
  | cons p t ih =>
    rcases p with ⟨r,c⟩
    cases hm : M r c <;> cases hd : mask r c <;>
      simp [cost, ih, actual, hm, erase, hd, Nat.add_comm]

theorem entry_coloring (M : Matrix R C Bool) (mask : R → C → Bool) :
    Colored (GraphAdj M) (Function.uncurry mask) ↔ TwoColorable (erase M mask) := by
  have hkeep (x : Vertex R C) :
      keep (Function.uncurry mask) x ↔ Survives mask x := by
    cases x with
    | inl => rfl
    | inr p => cases p; rfl
  constructor
  · rintro ⟨f,h⟩
    refine ⟨f, ?_⟩
    intro x y he
    obtain ⟨e,hx,hy⟩ := (erase_graph_induced M mask x y).mp he
    exact h x y e ((hkeep x).mpr hx) ((hkeep y).mpr hy)
  · rintro ⟨f,h⟩
    exact ⟨f, fun x y e hx hy => h x y ((erase_graph_induced M mask x y).mpr
      ⟨e, (hkeep x).mp hx, (hkeep y).mp hy⟩)⟩

theorem entry_budget_oct (M : Matrix R C Bool) (cells : List (R × C))
    (distinct : cells.Nodup) (cover : ∀ p, p ∈ cells) (k : Nat) :
    RemovalBudget cells (fun _ _ => 1) M Bool k ↔ OCT (copies (GraphAdj M) k) k := by
  rw [← protected_iff_oct _ cells distinct cover, removal_budget_iff_graph]
  constructor
  · rintro ⟨mask, h, bound⟩
    rw [actual_cost] at bound
    have he : erase M (Function.curry (actual M mask)) = erase M mask := by
      funext r c
      cases hm : M r c <;> cases hd : mask r c <;>
        simp [erase, Function.curry, actual, hm, hd]
    refine ⟨actual M mask, bound, ?_⟩
    exact (entry_coloring M (Function.curry (actual M mask))).mpr (he.symm ▸ h)
  · rintro ⟨d, bound, h⟩
    refine ⟨Function.curry d, (entry_coloring M _).mp h, ?_⟩
    rw [actual_cost]
    have sub : cells.filter (actual M (Function.curry d)) ⊆ cells.filter d := by
      rintro ⟨r,c⟩ hm
      simp [actual, Function.curry] at hm
      exact List.mem_filter.mpr ⟨hm.1,hm.2.2⟩
    exact Nat.le_trans
      ((List.Nodup.sublist List.filter_sublist distinct).length_le_of_subset sub) bound

end EntryRepair
