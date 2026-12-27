import ReticulateDP.Elimination

namespace ReticulateDP
noncomputable section
attribute [local instance] Classical.propDecidable

structure Host (n m : ℕ) where
  source : Fin m → Fin n
  target : Fin m → Fin n
  time : Fin n → ℕ

inductive Walk {n m : ℕ} (H : Host n m) : Fin n → Fin n → Type where
  | nil (v : Fin n) : Walk H v v
  | cons (e : Fin m) {v : Fin n} : Walk H (H.target e) v → Walk H (H.source e) v

def Walk.length {n m : ℕ} {H : Host n m} {u v : Fin n} : Walk H u v → ℕ
  | .nil _ => 0
  | .cons _ w => w.length + 1

def Reach {n m : ℕ} (H : Host n m) (u v : Fin n) : Prop := Nonempty (Walk H u v)

def HasLength {n m : ℕ} (H : Host n m) (u v : Fin n) (k : ℕ) : Prop :=
  ∃ w : Walk H u v, w.length = k

theorem reach_iff_length {n m : ℕ} (H : Host n m) (u v : Fin n) :
    Reach H u v ↔ ∃ k, HasLength H u v k := by
  constructor
  · rintro ⟨w⟩; exact ⟨w.length, w, rfl⟩
  · rintro ⟨k, w, _⟩; exact ⟨w⟩

def distance {n m : ℕ} (H : Host n m) (u v : Fin n) : ℕ :=
  if h : ∃ k, HasLength H u v k then Nat.find h else 0

theorem distance_spec {n m : ℕ} (H : Host n m) (u v : Fin n) (h : Reach H u v) :
    (∃ w : Walk H u v, w.length = distance H u v) ∧
    ∀ w : Walk H u v, distance H u v ≤ w.length := by
  have hex := (reach_iff_length H u v).1 h
  simp only [distance, dif_pos hex]
  exact ⟨Nat.find_spec hex, fun w => Nat.find_min' hex ⟨w, rfl⟩⟩

def outEdges {n m : ℕ} (H : Host n m) (v : Fin n) : Finset (Fin m) :=
  Finset.univ.filter (fun e => H.source e = v)

def live {n m : ℕ} (H : Host n m) (e : Fin m) (t : ℕ) : Prop :=
  H.time (H.source e) < t ∧ t ≤ H.time (H.target e)

def stays {n m : ℕ} (H : Host n m) (e f : Fin m) : Prop :=
  e = f ∨ Reach H (H.target e) (H.source f)

def canFollow {n m : ℕ} (H : Host n m) (e : Fin m) (t : ℕ) (f : Fin m) : Prop :=
  if t = H.time (H.target e) then Reach H (H.target e) (H.source f) else stays H e f

def losses {n m : ℕ} (H : Host n m) (e : Fin m) (t : ℕ) (f : Fin m) : ℕ :=
  if t = H.time (H.target e) then distance H (H.target e) (H.source f)
  else if e = f then 0 else distance H (H.target e) (H.source f) + 1

def landings {n m : ℕ} (H : Host n m) (t : ℕ) (f : Fin m) : Finset (Fin m) :=
  Finset.univ.filter (fun e => live H e t ∧ canFollow H e t f)

def landingLosses {n m : ℕ} (H : Host n m) (t : ℕ) (f : Fin m) : Finset ℕ :=
  (landings H t f).image (fun e => losses H e t f)

def switchLoss {n m : ℕ} (H : Host n m) (t : ℕ) (f : Fin m) : ℕ :=
  if h : (landingLosses H t f).Nonempty then (landingLosses H t f).min' h else 0

theorem switch_loss_spec {n m : ℕ} (H : Host n m) (t : ℕ) (f : Fin m)
    (h : (landings H t f).Nonempty) :
    (∃ e ∈ landings H t f, losses H e t f = switchLoss H t f) ∧
    ∀ e ∈ landings H t f, switchLoss H t f ≤ losses H e t f := by
  have hi : (landingLosses H t f).Nonempty := h.image _
  simp only [switchLoss, dif_pos hi]
  constructor
  · exact Finset.mem_image.1 (Finset.min'_mem _ hi)
  · intro e he
    apply Finset.min'_le
    exact Finset.mem_image.2 ⟨e, he, rfl⟩

theorem endpoint_losses {n m : ℕ} (H : Host n m) (e f : Fin m) :
    losses H e (H.time (H.target e)) f = distance H (H.target e) (H.source f) := by
  simp [losses]

theorem interior_same_losses {n m : ℕ} (H : Host n m) (e : Fin m) (t : ℕ)
    (h : t ≠ H.time (H.target e)) : losses H e t e = 0 := by
  simp [losses, h]

end
end ReticulateDP
