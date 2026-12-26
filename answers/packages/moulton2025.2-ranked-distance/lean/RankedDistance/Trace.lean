module
public import RankedDistance.Tiles
@[expose] public noncomputable section
namespace RankedDistance
open scoped Classical
open Finset
variable {n : ℕ} {X Y : Chain n} {C D P Q : Cover n} {A B H : Cluster n} {a b c : Fin n}

variable {p q k : ℕ} {d : Tally n}

theorem tileWalk.route (w : tileWalk (tileOf X p q) (tileOf Y p q) k) (h : q < n) :
    ∃ d, Route (window n p q) X d Y ∧ regular p q d ∧
      (∑ i ∈ window n p q, d i) = k := by
  obtain ⟨W,a,b,c,f⟩ := w
  choose U eq using fun i => realize_tile (W i) h
  have v (i) := (tile_valid (U i) p h).mp ((eq i).symm ▸ c i)
  have t (l : ℕ) (lt : l ≤ k) :
      ∃ d, Route (window n p q) X d (U ⟨l,by omega⟩) ∧ regular p q d ∧
        (∑ i ∈ window n p q, d i) = l := by
    induction l with
    | zero =>
      have e := (eq ⟨0,by omega⟩).trans (a _ rfl)
      exact ⟨0,.nil ((tile_valid X p h).mp (e ▸ (tile_valid _ p h).mpr (v _)))
        ((match_tile _ _ p h).mp e.symm),fun _ _ => Nat.zero_le _,by simp⟩
    | succ l ih =>
      obtain ⟨d,r,t,g⟩ := ih (by omega)
      let i : Fin (k+1) := ⟨l,by omega⟩
      let j : Fin (k+1) := ⟨l+1,by omega⟩
      have s := f i j rfl
      rw [← eq i,← eq j] at s
      obtain ⟨z,m⟩ := (tile_one _ _ p h).mp s.1
      refine ⟨_,r.snoc m (v j),?_,(tally_succ d m.1).trans (congrArg Nat.succ g)⟩
      intro x e
      have u := t _ e
      by_cases yz : x = z
      · subst z
        obtain ⟨l',rfl⟩ := slot_surj h m.1
        have l0 := (slot_end h l').mp e
        have y := (s.2 l' l0 (by rw [tile_slot _ h,tile_slot _ h];exact m.2.1)).1
        rw [tile_slot _ h,tile_slot _ h] at y
        have g0 : d (slot p h l') = 0 := by
          by_contra t0
          exact r.once m.1 (by omega) y.symm
        simp [unitAt,g0]
      simpa [unitAt,yz] using u
  obtain ⟨d,r,u,z⟩ := t k le_rfl
  exact ⟨d,r.changeEnd ((match_tile _ _ p h).mp ((eq _).trans (b _ rfl))),u,z⟩

end RankedDistance
