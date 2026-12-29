module

public import TripletStar.Packing

public section
namespace TripletStar

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem common_comm (x y : Nat) : commonDigits x y = commonDigits y x := by
  unfold commonDigits
  rw [Nat.and_comm]

private theorem enters (x d : Nat) (h : x ∈ cover 31) (e : x % 32768 = d) :
    x >>> 15 ∈ choices 31 d := by
  exact List.mem_map_of_mem (List.mem_filter.mpr ⟨h, beq_iff_eq.mpr e⟩)

private theorem sorted_bound (a b c w : Tree)
    (ha : signatureOf a ∈ cover 31) (hb : signatureOf b ∈ cover 31)
    (hc : signatureOf c ∈ cover 31) (hw : signatureOf w ∈ cover 31)
    (hx : signatureOf a % 32768 = 1) (hy : signatureOf b % 32768 = 1)
    (hz : signatureOf c % 32768 = 1 ∨ signatureOf c % 32768 = 32)
    (ht : signatureOf w % 32768 = 1024)
    (hle : signatureOf a >>> 15 ≤ signatureOf b >>> 15) :
    localFit a b c w ≤ max (localFit a b c a) (max (localFit a b c b) (localFit a b c c)) := by
  obtain ⟨ha', _, _, ra⟩ := cover_read _ ha
  obtain ⟨hb', _, _, rb⟩ := cover_read _ hb
  obtain ⟨hc', _, _, rc⟩ := cover_read _ hc
  have hn := (cover_read _ hw).2.1
  let x := signatureOf a >>> 15
  let y := signatureOf b >>> 15
  let z := signatureOf c >>> 15
  let t := signatureOf w >>> 15
  let e := if signatureOf c % 32768 = 1 then 1 else 0
  have test : barrier x y z e := by
    have cases5 := five_check _ (enters _ _ ha hx) _ (enters _ _ hb hy) hle
    unfold e
    split
    next h => exact cases5.1 _ (enters _ _ hc h)
    next h => exact cases5.2 _ (enters _ _ hc (hz.resolve_left h))
  have h : commonDigits x t + commonDigits y t + commonDigits z t ≤ bestInput x y z e := by
    rcases test with small | all
    · have bnd := tail_bound a b c w
      unfold x y z t at *
      omega
    · exact all _ (enters _ _ hw ht)
  unfold x y z t e bestInput at h
  unfold localFit
  simp only [agreement_eq, ha', hb', hc', ra _ hb, ra _ hc, ra _ hw, rb _ ha, rb _ hc, rb _ hw,
    rc _ ha, rc _ hb, rc _ hw, hx, hy, ht]
  rcases hz with hz | hz <;> simp [hz, common_comm] at h ⊢ <;> omega

theorem five_bound (a b c w : Tree)
    (ha : signatureOf a ∈ cover 31) (hb : signatureOf b ∈ cover 31)
    (hc : signatureOf c ∈ cover 31) (hw : signatureOf w ∈ cover 31)
    (hx : signatureOf a % 32768 = 1) (hy : signatureOf b % 32768 = 1)
    (hz : signatureOf c % 32768 = 1 ∨ signatureOf c % 32768 = 32)
    (ht : signatureOf w % 32768 = 1024) :
    localFit a b c w ≤ max (localFit a b c a) (max (localFit a b c b) (localFit a b c c)) := by
  rcases Nat.le_total (signatureOf a >>> 15) (signatureOf b >>> 15) with h | h
  · exact sorted_bound a b c w ha hb hc hw hx hy hz ht h
  · have res := sorted_bound b a c w hb ha hc hw hy hx hz ht h
    unfold localFit at *
    omega

/-- Relabel the unsupported choice as 01|2 and the majority alternative as 12|0. -/
theorem small_profile (A : Mask) (hA : A ∈ ([7, 15, 31] : List Mask)) (a b c w : Tree)
    (ha : Valid a ∧ leaves a = A) (hb : Valid b ∧ leaves b = A)
    (hc : Valid c ∧ leaves c = A) (hw : Valid w ∧ leaves w = A)
    (hx : Displays a (1, 2, 0)) (hy : Displays b (1, 2, 0))
    (hz : Displays c (1, 2, 0) ∨ Displays c (0, 2, 1)) (ht : Displays w (0, 1, 2)) :
    localFit a b c w ≤ max (localFit a b c a) (max (localFit a b c b) (localFit a b c c)) := by
  have signatures : ∀ u, (Valid u ∧ leaves u = A) → signatureOf u ∈ cover A := by
    intro u hu
    rw [← hu.2]
    apply covered u hu.1
    rw [hu.2]
    exact (show ∀ S ∈ ([7,15,31] : List Mask), S.val < 32 by decide +kernel) A hA
  have ex := (read_resolution a ha.1 (ha.2.symm ▸ hA)).1.mp hx
  have ey := (read_resolution b hb.1 (hb.2.symm ▸ hA)).1.mp hy
  have rz := read_resolution c hc.1 (hc.2.symm ▸ hA)
  have ez := hz.imp rz.1.mp rz.2.1.mp
  have et := (read_resolution w hw.1 (hw.2.symm ▸ hA)).2.2.mp ht
  by_cases hs : A = 31
  · subst A
    exact five_bound _ _ _ _ (signatures _ ha) (signatures _ hb) (signatures _ hc)
      (signatures _ hw) ex ey ez et
  · have h' : A ∈ ([7,15] : List Mask) := by simp [hs] at hA; simpa using hA
    simp only [localFit, agreement_eq]
    exact small_check A h' _ (signatures _ ha) ex _ (signatures _ hb) ey
      _ (signatures _ hc) ez _ (signatures _ hw) et

theorem small_optimal_input (A : Mask) (hA : A ∈ ([7, 15, 31] : List Mask)) (a b c w : Tree)
    (ha : Valid a ∧ leaves a = A) (hb : Valid b ∧ leaves b = A)
    (hc : Valid c ∧ leaves c = A) (hw : Valid w ∧ leaves w = A)
    (hx : Displays a (1, 2, 0)) (hy : Displays b (1, 2, 0))
    (hz : Displays c (1, 2, 0) ∨ Displays c (0, 2, 1)) (ht : Displays w (0, 1, 2))
    (ho : ∀ t, Valid t → leaves t = A → localFit a b c t ≤ localFit a b c w) :
    ∃ t ∈ ([a,b,c] : List Tree), ¬ Displays t (0, 1, 2) ∧
      ∀ u, Valid u → leaves u = A → localFit a b c u ≤ localFit a b c t := by
  have bound := small_profile A hA a b c w ha hb hc hw hx hy hz ht
  have either : localFit a b c w ≤ localFit a b c a ∨ localFit a b c w ≤ localFit a b c b ∨
      localFit a b c w ≤ localFit a b c c := by omega
  rcases either with he | he | he
  · refine ⟨a, by simp, ?_, fun u hu hf => Nat.le_trans (ho u hu hf) he⟩
    have hr := read_resolution a ha.1 (ha.2.symm ▸ hA)
    have h := hr.1.mp hx
    rw [hr.2.2]
    omega
  · refine ⟨b, by simp, ?_, fun u hu hf => Nat.le_trans (ho u hu hf) he⟩
    have hr := read_resolution b hb.1 (hb.2.symm ▸ hA)
    have h := hr.1.mp hy
    rw [hr.2.2]
    omega
  · refine ⟨c, by simp, ?_, fun u hu hf => Nat.le_trans (ho u hu hf) he⟩
    have hr := read_resolution c hc.1 (hc.2.symm ▸ hA)
    have h := hz.imp hr.1.mp hr.2.1.mp
    rw [hr.2.2]
    omega

theorem pair_bound (p : List Ballot) :
    pairFit p ≤ pairFit (chooseFirst p) ∧
    (pairFit p = pairFit (chooseFirst p) ↔ ∀ q ∈ p, q.1 = q.2.2 ∨ q.2.1 = q.2.2) := by
  induction p with
  | nil => simp [pairFit, chooseFirst]
  | cons q p ih =>
    obtain ⟨h, e⟩ := ih
    simp only [List.forall_mem_cons, ← e]
    unfold pairFit chooseFirst at *
    simp only [List.map_cons, List.sum_cons]
    grind

end TripletStar
