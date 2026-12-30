module
public import UniversalFive.Upper
@[expose] public noncomputable section
namespace UniversalFive
open scoped Classical
open Finset

variable {n : ℕ} {T S : Profile n} {X Y Z : Finset (Fin n)} {a b c d x : Fin n}

def Cherry (T : Profile n) (X : Finset (Fin n)) (a b : Fin n) : Prop :=
  ∀ ⦃i j⦄, i ∈ X → j ∈ X → distinct a b i j → T a b i j

theorem Cherry.flip (h : Cherry T X a b) (t : binary T) : Cherry T X b a := by
  intro i j hi hj v
  exact t.left (h hi hj (by unfold distinct at *; tauto))

theorem Cherry.sub (h : Cherry T X a b) (s : Y ⊆ X) : Cherry T Y a b :=
  fun _ _ i j => h (s i) (s j)

theorem find_cherry (h : binary T) (sz : 1 < X.card) :
    ∃ a ∈ X, ∃ b ∈ X, a ≠ b ∧ Cherry T X a b := by
  by_cases small : X.card = 2
  · obtain ⟨a,i,b,j,ne⟩ := one_lt_card.mp sz
    refine ⟨a,i,b,j,ne,?_⟩
    have z : ({a,b} : Finset (Fin n)) = X := eq_of_subset_of_card_le
      (insert_subset i (singleton_subset_iff.mpr j)) (by rw [small,card_pair ne])
    intro x y ix iy d
    rw [← z] at ix
    simp only [mem_insert,mem_singleton] at ix
    unfold distinct at d
    grind
  obtain ⟨r,hr⟩ := card_pos.mp (by omega : 0 < X.card)
  let F := X.powerset.filter fun B => 1 < B.card ∧
    ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ X, c ∉ B → a ≠ b → c ≠ r → T a b c r
  have mem : X.erase r ∈ F := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (erase_subset _ _),?_,?_⟩
    · rw [card_erase_of_mem hr]; omega
    intro a i b j c k out ne cr
    exact (out (mem_erase.mpr ⟨cr,k⟩)).elim
  let F' := F.filter (r ∉ ·)
  obtain ⟨B,bf,least⟩ := exists_min_image F' card
    ⟨X.erase r,mem_filter.mpr ⟨mem,notMem_erase _ _⟩⟩
  obtain ⟨bf,br⟩ := mem_filter.mp bf
  obtain ⟨bx,u,cross⟩ := mem_filter.mp bf
  have sub := mem_powerset.mp bx
  obtain ⟨a,ia,b,ib,ab⟩ := one_lt_card.mp u
  have root : Clade T r (univ.erase r) := by
    refine ⟨by simp,?_⟩
    intro _ _ c _ _ hc _ ne
    exact (hc (mem_erase.mpr ⟨ne,mem_univ c⟩)).elim
  have subs : B ⊆ univ.erase r :=
    fun i hi => mem_erase.mpr ⟨by rintro rfl; contradiction,mem_univ _⟩
  obtain ⟨U,V,e,d,au,⟨v,hv⟩,uv,vu⟩ := split_at h root subs u ia
  have minimal {U V} (e : B = U ∪ V) (d : Disjoint U V)
      (w : Across T r U V) (v : Fin n) (hv : v ∈ V) : U.card ≤ 1 := by
    have su : U ⊆ B := e ▸ subset_union_left
    by_contra! bad
    have f : U ∈ F' := by
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr (su.trans sub),bad,?_⟩,mt (@su r) br⟩
      intro a ha b hb c hc cu ab cr
      by_cases i : c ∈ B
      · rw [e] at i
        exact w ha hb ((mem_union.mp i).resolve_left cu) ab
      exact cross _ (su ha) _ (su hb) _ hc i ab cr
    have lt := card_lt_card ((ssubset_iff_of_subset su).mpr
      ⟨v,by rw [e]; exact mem_union_right _ hv,disjoint_right.mp d hv⟩)
    exact (not_lt_of_ge (least U f)) lt
  have s := minimal e d uv v hv
  have t := minimal (e.trans (union_comm _ _)) d.symm vu a au
  have pair : B = {a,b} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset ia (singleton_subset_iff.mpr ib))
    rw [card_pair ab,e,card_union_of_disjoint d]
    omega
  refine ⟨a,sub ia,b,sub ib,ab,?_⟩
  intro i j hi hj q
  unfold distinct at q
  have out (x) (ax : a ≠ x) (bx : b ≠ x) : x ∉ B := by
    rw [pair]; simp [Ne.symm ax,Ne.symm bx]
  by_cases i' : i = r
  · subst i
    exact h.right (cross a ia b ib j hj (out j (by tauto) (by tauto)) ab (by tauto))
  have f := cross a ia b ib i hi (out i (by tauto) (by tauto)) ab i'
  by_cases j' : j = r
  · rwa [j']
  exact oriented h f (cross a ia b ib j hj (out j (by tauto) (by tauto)) ab j') (by tauto)

end UniversalFive
