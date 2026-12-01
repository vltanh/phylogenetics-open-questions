module
public import BackboneSearch.Regions

/-! Inductively proved bookkeeping for original-edge regions. -/
@[expose] public section
namespace BackboneSearch

def RegionInv (B T : BTree) (origin : List Bool → List Bool) (seen : List Bool → Nat) : Prop :=
  anchorSet B ⊆ anchorSet T ∧
  (∀ p ∈ sites T, origin p ∈ sites B) ∧
  (∀ e ∈ sites B, ((sites T).map origin).count e = 2*seen e+1) ∧
  (∀ Q : Finset Nat, Q ⊆ anchorSet B → SameOn Q T B) ∧
  (∀ x : Nat, x ∉ anchorSet T → ∀ p ∈ sites T,
    ∀ Q : Finset Nat, Q ⊆ insert x (anchorSet B) →
      SameOn Q (insertAt T p x) (insertAt B (origin p) x))

theorem regionInv_initial (B : BTree) : RegionInv B B id (fun _ => 0) := by
  refine ⟨Finset.Subset.refl _, fun _ h => h, ?_, ?_, ?_⟩
  · intro e he
    simpa using List.count_eq_one_of_mem (sites_nodup B) he
  · exact fun Q _ => SameOn.refl Q B
  · exact fun x _ p _ Q _ => SameOn.refl Q (insertAt B p x)

theorem regionInv_step (B T : BTree) (origin : List Bool → List Bool)
    (seen : List Bool → Nat) (inv : RegionInv B T origin seen)
    (y : Nat) (hy : y ∉ anchorSet T) (p : List Bool) (hp : p ∈ sites T) :
    RegionInv B (insertAt T p y) (fun q => origin (originSite T p q))
      (Function.update seen (origin p) (seen (origin p)+1)) := by
  rcases inv with ⟨sub, edge, count, core, future⟩
  have hnew := anchorSet_insert T p y hp
  have hybase : y ∉ anchorSet B := fun h => hy (sub h)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [hnew]
    exact Finset.mem_insert_of_mem (sub hx)
  · intro q hq
    exact edge _ (originSite_mem T p q y hp hq)
  · intro e he
    have h := ((sites_origin_perm T p y hp).map origin).count_eq e
    simp only [List.map_map, Function.comp_def, List.map_append, List.map_cons,
      List.map_nil, List.count_append, List.count_cons, List.count_nil] at h
    have hc := count e he
    by_cases heq : e = origin p
    · subst e
      simp at h
      simp only [Function.update_self]
      omega
    · simp [Ne.symm heq] at h
      simp [Function.update_of_ne heq]
      omega
  · intro Q hQ
    have hyQ : y ∉ Q := fun h => hybase (hQ h)
    exact (sameOn_insert_away Q T p y hyQ hp).trans (core Q hQ)
  · intro x hx q hq Q hQ
    have hxf : x ≠ y ∧ x ∉ anchorSet T := by simpa [hnew] using hx
    have hyQ : y ∉ Q := by
      intro h
      rcases Finset.mem_insert.mp (hQ h) with heq | hbase
      · exact hxf.1 heq.symm
      · exact hybase hbase
    exact (sameOn_origin Q T p q x y hyQ hp hq).trans
      (future x hxf.2 _ (originSite_mem T p q y hp hq) Q hQ)

end BackboneSearch
