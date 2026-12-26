module
public import RankedDistance.Charge
@[expose] public noncomputable section
namespace RankedDistance
open scoped Classical
open Finset
variable {n : ℕ} {X Y : Chain n} {C D P Q : Cover n} {A B H : Cluster n} {a b c : Fin n}

variable {p q m s : ℕ} {d : Tally n}

theorem gap_bound {a : Fin (m+1) → Fin n} (t : StrictMono a)
    (l : ∀ x, d x ≤ 1 → ∃ j, a j = x)
    (cost : (∑ i, surplus X Y d i) ≤ s) (i : Fin m) :
    (a i.succ).val - (a i.castSucc).val - 1 ≤ s := by
  let p := (a i.castSucc).val
  let q := (a i.succ).val
  let u (k : Fin (q-p-1)) : Fin n := ⟨p+1+k.val,by have : q < n := (a i.succ).isLt;omega⟩
  have g (k) : 1 ≤ surplus X Y d (u k) := by
    have bad : ¬ d (u k) ≤ 1 := by
      intro h
      obtain ⟨j,e⟩ := l _ h
      have x : a i.castSucc < a j := by
        rw [e,Fin.lt_def]
        change p < p+1+k.val
        omega
      have y : a j < a i.succ := by
        rw [e,Fin.lt_def]
        change p+1+k.val < q
        omega
      have v := Fin.lt_def.mp (t.lt_iff_lt.mp x)
      have w := Fin.lt_def.mp (t.lt_iff_lt.mp y)
      simp only [Fin.val_castSucc,Fin.val_succ] at v w
      omega
    unfold surplus mismatch
    split <;> omega
  have inj : Function.Injective u :=
    fun i j e => Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))
  apply le_trans _ cost
  have b := sum_le_sum_of_injOn (s := univ) (t := univ) (f := fun _ => 1)
    (g := surplus X Y d) u inj.injOn (subset_univ _) (fun k _ => g k)
    (fun _ _ _ => Nat.zero_le _)
  simpa [p,q] using b

theorem regular_anchors (hn : 2 ≤ n) (t : endsFixed d) :
    ∃ m, 0 < m ∧ ∃ a : Fin (m+1) → Fin n, StrictMono a ∧
    (∀ j, j.val = 0 → (a j).val = 0) ∧ (∀ j, j.val = m → (a j).val+1 = n) ∧
    (∀ j, d (a j) ≤ 1) ∧ (∀ i, d i ≤ 1 → ∃ j, a j = i) := by
  let S := univ.filter (fun i => d i ≤ 1)
  let b : Fin n := ⟨0,by omega⟩
  let c : Fin n := ⟨n-1,by omega⟩
  have v : b.val = 0 := rfl
  have w : c.val+1 = n := by simp only [c];omega
  have u : b ∈ S := mem_filter.mpr ⟨mem_univ _,by rw [t b (.inl v)];decide⟩
  have y : c ∈ S := mem_filter.mpr ⟨mem_univ _,by rw [t c (.inr w)];decide⟩
  have card : 1 < S.card := one_lt_card.mpr ⟨b,u,c,y,by omega⟩
  let m := S.card-1
  have r : S.card = m+1 := by omega
  let a := S.orderEmbOfFin r
  have sur (i) (h : i ∈ S) : ∃ j, a j = i := by
    change i ∈ Set.range (S.orderEmbOfFin r)
    rwa [range_orderEmbOfFin]
  obtain ⟨k,l⟩ := sur _ u
  obtain ⟨o,p⟩ := sur _ y
  refine ⟨m,by omega,a,a.strictMono,?_,?_,
    fun j => (mem_filter.mp (S.orderEmbOfFin_mem r j)).2,
    fun i h => sur i (mem_filter.mpr ⟨mem_univ _,h⟩)⟩
  · intro j e
    have := Fin.le_def.mp (a.monotone (show j ≤ k from Fin.le_def.mpr (by omega)))
    rw [l] at this
    omega
  intro j e
  have := Fin.le_def.mp (a.monotone (show o ≤ j from Fin.le_def.mpr (by omega)))
  rw [p] at this
  omega

end RankedDistance
