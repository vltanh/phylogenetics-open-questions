import BagMerge

/-! Enumeration of boundary table keys for the path-partition algorithm. -/
namespace StateCount

/-- At an ordered bag position, record the color and the incoming and outgoing bits. -/
abbrev Symbol (q : Nat) := Fin q × Bool × Bool

def symbols (q : Nat) : List (Symbol q) :=
  (List.finRange q).flatMap fun c =>
    [(c, false, false), (c, false, true), (c, true, false), (c, true, true)]

private theorem flatMap_length_const {xs : List α} {f : α → List β} (k : Nat)
    (hlen : ∀ x ∈ xs, (f x).length = k) : (xs.flatMap f).length = xs.length * k := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    simp [hlen a (by simp), ih (fun x hx => hlen x (by simp [hx])), Nat.succ_mul, Nat.add_comm]

theorem symbols_length (q : Nat) : (symbols q).length = 4*q := by
  unfold symbols
  rw [flatMap_length_const 4 (fun _ _ => rfl), List.length_finRange, Nat.mul_comm]

theorem symbols_complete {q : Nat} (s : Symbol q) : s ∈ symbols q := by
  obtain ⟨c,i,o⟩ := s
  apply List.mem_flatMap.mpr
  have hi : c.val < (List.finRange q).length := by simp
  have hm := List.getElem_mem (l := List.finRange q) hi
  refine ⟨c, by simpa using hm, ?_⟩
  cases i <;> cases o <;> simp

/-- Enumerate all table keys on b ordered vertices using a palette of size q. -/
def keys (q : Nat) : Nat → List (List (Symbol q))
  | 0 => [[]]
  | b+1 => (symbols q).flatMap fun s => (keys q b).map (s :: ·)

theorem keys_length (q b : Nat) : (keys q b).length = (4*q)^b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    unfold keys
    rw [flatMap_length_const ((4*q)^b) (fun _ _ => by simp [ih]), symbols_length,
      Nat.pow_succ, Nat.mul_comm]

theorem mem_keys {q : Nat} (xs : List (Symbol q)) (b : Nat) :
    xs ∈ keys q b ↔ xs.length = b := by
  induction b generalizing xs with
  | zero => simp [keys]
  | succ b ih =>
    cases xs with
    | nil => simp [keys]
    | cons s xs =>
      simp [keys, symbols_complete, ih]

variable {V : Type} {q : Nat}

def boundaryKey (vertices : List V) (color : V → Fin q) (d : V → Nat × Nat) :
    List (Symbol q) :=
  vertices.map fun v => (color v, decide ((d v).1 = 1), decide ((d v).2 = 1))

theorem boundaryKey_mem (vertices : List V) (color : V → Fin q) (d : V → Nat × Nat) :
    boundaryKey vertices color d ∈ keys q vertices.length :=
  (mem_keys _ _).mpr (List.length_map ..)

/-- Two admissible boundary assignments have identical stored data exactly when
their keys agree, even if the ambient assignments differ outside the bag. -/
theorem boundaryKey_eq_iff (vertices : List V) (c c' : V → Fin q) (d d' : V → Nat × Nat)
    (hd : ∀ v ∈ vertices, BagMerge.Partial (d v))
    (hd' : ∀ v ∈ vertices, BagMerge.Partial (d' v)) :
    boundaryKey vertices c d = boundaryKey vertices c' d' ↔
      ∀ v ∈ vertices, c v = c' v ∧ d v = d' v := by
  unfold boundaryKey
  rw [List.map_inj_left]
  constructor
  · intro h v hv
    have ⟨hc, hi, ho⟩ := Prod.mk.inj (h v hv) |>.imp_right Prod.mk.inj
    have ⟨hi_bound, ho_bound⟩ := hd v hv
    have ⟨hi'_bound, ho'_bound⟩ := hd' v hv
    have hin := decide_eq_decide.mp hi
    have hout := decide_eq_decide.mp ho
    exact ⟨hc, Prod.ext (by omega) (by omega)⟩
  · intro h v hv
    obtain ⟨hc, he⟩ := h v hv
    simp [hc, he]

end StateCount
