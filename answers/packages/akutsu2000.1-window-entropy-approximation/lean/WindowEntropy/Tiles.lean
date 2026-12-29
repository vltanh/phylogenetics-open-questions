module
public import WindowEntropy.Game

/-! A window meets the data region of at most one left label. -/
@[expose] public noncomputable section
namespace WindowEntropy
open Finset

variable {n m k r d T : ℕ}

theorem signal_start (a : Fin k) (v : Fin m) :
    beginAt T ((a,0),v) = startAt m T a + v.val*T := by
  change (v.val+m*(0+2*a.val))*T = _
  simp only [startAt]
  ring

theorem cover_index {x : Tile k m} {z : ℕ} (p : 0<T) :
    Covers T x z ↔ z/T = (index x).val := by
  rw [Covers,beginAt,←Nat.succ_mul]
  exact ⟨fun h => le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul p).mpr h.2))
    ((Nat.le_div_iff_mul_le p).mpr h.1),
    fun h => ⟨(Nat.le_div_iff_mul_le p).mp h.ge,
      (Nat.div_lt_iff_lt_mul p).mp (by omega)⟩⟩

theorem tile_unique {x y : Tile k m} {z : ℕ} (p : 0<T)
    (h : Covers T x z) (g : Covers T y z) : x=y :=
  index.injective (Fin.ext (((cover_index p).mp h).symm.trans ((cover_index p).mp g)))

theorem tile_exists {z : ℕ} (p : 0<T) (hz : z < k*2*m*T) :
    ∃ x : Tile k m, Covers T x z := by
  let u : Fin (k*2*m) := ⟨z/T,(Nat.div_lt_iff_lt_mul p).mpr hz⟩
  refine ⟨index.symm u, (cover_index p).mpr ?_⟩
  rw [Equiv.apply_symm_apply]

theorem single_option {a b : Fin k} {s : ℕ}
    (h : touches T s a m) (g : touches T s b m) : a=b := by
  obtain ⟨i,hi,h1,h2⟩ := h
  obtain ⟨j,hj,g1,g2⟩ := g
  unfold startAt at *
  apply Fin.ext
  rcases lt_trichotomy a.val b.val with e|e|e
  · have r := Nat.mul_le_mul_right (2*(m*T)) (Nat.succ_le_of_lt e)
    rw [Nat.succ_mul] at r
    omega
  · exact e
  have r := Nat.mul_le_mul_right (2*(m*T)) (Nat.succ_le_of_lt e)
  rw [Nat.succ_mul] at r
  omega

theorem decode_rows (G : Game n m k d) (s : Row n r → ℕ) (T : ℕ) :
    ∃ f : Row n r → Fin k, ∀ i (v : Fin m) (a : Fin k), (∃ t < m*T, Covers T ((a,0),v) (s i+t)) → f i = a := by
  classical
  have aux : ∀ i, ∃ b : Fin k, ∀ a, touches T (s i) a m → b=a := by
    intro i
    by_cases h : ∃ a : Fin k, touches T (s i) a m
    · obtain ⟨a,ha⟩ := h
      exact ⟨a,fun _ g => single_option ha g⟩
    exact ⟨⟨0,G.positive.2.2.1⟩,fun a g => (h ⟨a,g⟩).elim⟩
  choose f hf using aux
  refine ⟨f,?_⟩
  rintro i v a ⟨t,ht,h⟩
  rw [Covers,signal_start] at h
  apply hf
  have r := Nat.mul_le_mul_right T v.isLt
  rw [Nat.succ_mul] at r
  exact ⟨t,ht,by omega,by omega⟩

theorem aligned_ok (f : Row n r → Fin k) (m T : ℕ) :
    Admissible m k T (fun i => startAt m T (f i)) := by
  intro i
  have h := Nat.mul_le_mul_right (2*(m*T)) (f i).isLt
  rw [Nat.succ_mul,show k*(2*(m*T))=k*2*m*T by ring] at h
  simp only [startAt]
  omega
end WindowEntropy
