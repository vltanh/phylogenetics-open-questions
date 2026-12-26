module
public import CherryDeficit.Mass
@[expose] public noncomputable section
namespace CherryDeficit
open List CherryDeficit.Tree

variable {D : Diagram} {X : Finset ℕ} {x y : ℕ} {t : Tree} {e : Edge} {F : Finset Edge}

theorem forced_edge (a : labels t ⊆ D.order) (b : Matches D t)
    (c : e ∈ cherries t) : e ∈ diagramEdges D := by
  induction t with
  | leaf => simp [cherries] at c
  | fork l r ih ij =>
    have al : labels l ⊆ D.order := fun _ m => a (by simp [labels,m])
    have ar : labels r ⊆ D.order := fun _ m => a (by simp [labels,m])
    have u : e ∈ cherries l ∪ cherries r ∨ ∃ x y, l = leaf x ∧ r = leaf y ∧ e = edge x y := by
      cases l <;> cases r <;> simp_all only [cherries,Finset.mem_singleton] <;> aesop
    rcases u with g | ⟨x,y,rfl,rfl,rfl⟩
    · exact (Finset.mem_union.mp g).elim (ih al b.parts.1) (ij ar b.parts.2)
    let p := arc D.order (leaf x) (leaf y)
    have m : p.1 ∈ D.order := a (arc_mem D.order (leaf x) (leaf y)).1
    have w : p.2 ∈ row D.order (fork (leaf x) (leaf y)) p.1 := by
      rw [row_fork];simp [p]
    refine mem_flatMap.mpr ⟨p.1,m,mem_map.mpr ⟨p.2,(b _ m).subset w,?_⟩⟩
    unfold p arc
    simp only [anchor]
    by_cases z : D.order.idxOf x < D.order.idxOf y
    · simp [z]
    simp only [z,ite_false]
    exact edge_swap _ _

theorem deficit_iff {X : Finset ℕ} {P : List Tree}
    (hn : 2 ≤ X.card) (ht : ∀ t ∈ P, On X t) :
    CoDisplay X P ↔ ∃ (extra : List Edge) (D : Diagram),
      extra.length = 2*(X.card-1) - (needs P).card ∧ Candidate X P D extra := by
  rw [co_rows hn ht]
  constructor
  · rintro ⟨D,h,all⟩
    have u : ∀ Q : List Tree, Q ⊆ P → ∀ e ∈ needs Q, e ∈ diagramEdges D := by
      intro Q
      induction Q with
      | nil => simp [needs]
      | cons t Q ih =>
        intro sub e m
        change e ∈ cherries t ∪ needs Q at m
        rcases Finset.mem_union.mp m with p|p
        · have j := sub (mem_cons_self ..)
          exact forced_edge (order_labels h (ht _ j)) (all t j) p
        exact ih (fun _ g => sub (mem_cons_of_mem _ g)) _ p
    obtain ⟨z,eq⟩ := subperm_completion ((Finset.nodup_toList (needs P)).subperm
      (fun _ m => u P (fun _ e => e) _ (Finset.mem_toList.mp m)))
    refine ⟨z,D,?_,h,eq,all⟩
    have g := eq.length_eq
    rw [edge_length hn h,length_append,Finset.length_toList] at g
    omega
  rintro ⟨z,D,_,h,_,all⟩
  exact ⟨D,h,all⟩

theorem forced_set (hn : 2 ≤ X.card) (h : Covered X F) :
    ∃ D, Valid X D ∧ F.toList <+~ diagramEdges D := by
  obtain ⟨N,n,b⟩ := h
  obtain ⟨D,d,k⟩ := normalize hn n
  refine ⟨D,d,F.nodup_toList.subperm ?_⟩
  intro e m
  obtain ⟨t,g,c⟩ := b e (Finset.mem_toList.mp m)
  have u := display_on n g
  exact forced_edge (order_labels d u) ((lineage_iff hn d u).mp (k t g)) c

theorem sparse (hn : 2 ≤ X.card) (h : Covered X F) : Degenerate X F := by
  obtain ⟨D,d,s⟩ := forced_set hn h
  refine ⟨D.order,d.1,d.2.1,?_⟩
  intro x mx
  let A := X.filter fun y => edge x y ∈ F ∧ D.order.idxOf y < D.order.idxOf x
  have le (y) (m : y ∈ A) : 1 ≤ (D.slots y).count x := by
    obtain ⟨my,p,q⟩ := Finset.mem_filter.mp m
    have a := subperm_iff_count.mp s (edge x y)
    have z := count_pos_iff.mpr (Finset.mem_toList.mpr p)
    have n : x ≠ y := by rintro rfl;omega
    have k : y ∉ D.slots x := fun w => (not_lt.mpr q.le) (d.2.2.1 _ mx _ w).2
    rw [multiplicity d mx my n,count_eq_zero.mpr k] at a
    omega
  calc
    A.card = ∑ _ ∈ A, 1 := by simp
    _ ≤ ∑ y ∈ A, (D.slots y).count x := Finset.sum_le_sum le
    _ ≤ ∑ y ∈ X, (D.slots y).count x :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ ≤ 2 := budget d mx

theorem cherry_count {X : Finset ℕ} {F : Finset Edge}
    (hn : 2 ≤ X.card) (_hF : SimpleOn X F) (h : Covered X F) :
    F.card ≤ 2*X.card-3 := by
  obtain ⟨D,d,s⟩ := forced_set hn h
  have len : D.order.length = X.card := by rw [←d.2.1,toFinset_card_of_nodup d.1]
  let r := D.order[0]'(by omega)
  let v := D.order[1]'(by omega)
  have mr : r ∈ D.order := getElem_mem ..
  have mv : v ∈ X := (valid_mem d).mp (getElem_mem ..)
  have i : D.order.idxOf r = 0 := d.1.idxOf_getElem _ _
  have j : D.order.idxOf v = 1 := d.1.idxOf_getElem _ _
  have ne : r ≠ v := by intro g;rw [g] at i;omega
  have nr : D.order.head? ≠ some v := by intro a;have := head_rank a;omega
  have b := d.2.2.2 _ mv
  rw [ite_eq_right nr,Finset.sum_eq_single_of_mem r ((valid_mem d).mp mr)] at b
  · have lt : (diagramEdges D).length > F.toList.length := by
      by_contra! g
      have p := (s.perm_of_length_le g).nodup_iff.mp F.nodup_toList
      have z := nodup_iff_count_le_one.mp p (edge r v)
      rw [multiplicity d ((valid_mem d).mp mr) mv ne] at z
      omega
    rw [edge_length hn d,Finset.length_toList] at lt
    omega
  intro u mu a
  apply count_eq_zero.mpr
  intro p
  have := (d.2.2.1 u mu _ p).2
  exact a ((idxOf_inj mr).mp (by omega)).symm

end CherryDeficit
