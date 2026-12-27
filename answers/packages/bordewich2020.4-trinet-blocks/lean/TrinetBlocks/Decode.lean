module
public import TrinetBlocks.Trace

public noncomputable section
namespace TrinetBlocks

theorem leaves_catSide (f : Forest) : leaves (catSide f) = forestLeaves f := by
  cases f with
  | nil => rfl
  | cons a f => rw [catSide, leaves_smartFork, leaves_catSide, forestLeaves]

theorem leaves_ordinaryGall (b : Tree) (l r : Forest) :
    leaves (ordinaryGall b l r) = leaves b ++ forestLeaves l ++ forestLeaves r := by
  unfold ordinaryGall
  split_ifs with h
  · subst b; simp [leaves_smartFork, leaves_catSide, leaves]
  · exact leaves_smartGall b l r

mutual

theorem leaves_decode (t : Tree) : leaves (decode t) = leaves t := by
  cases t with
  | empty => rfl
  | tip _ => rfl
  | fork a b => rw [decode, leaves_smartFork, leaves_decode, leaves_decode, leaves]
  | gall b l r =>
    rw [decode, leaves_ordinaryGall, leaves_decode, leaves_decodeF, leaves_decodeF, leaves]

theorem leaves_decodeF (f : Forest) : forestLeaves (decodeF f) = forestLeaves f := by
  cases f with
  | nil => rfl
  | cons a f =>
    rw [decodeF, forestLeaves_prepend, leaves_decode, leaves_decodeF, forestLeaves]

end

theorem legal_catSide {f : Forest} (h : forestLegal true f) : legal true (catSide f) := by
  cases f with
  | nil => trivial
  | cons a f =>
    obtain ⟨_, ha, hf⟩ := h
    rw [catSide]
    exact legal_smartFork _ ha (legal_catSide hf)

theorem legal_ordinaryGall {b : Tree} {l r : Forest} (hb : legal true b)
    (hl : forestLegal true l) (hr : forestLegal true r) :
    legal true (ordinaryGall b l r) := by
  unfold ordinaryGall
  split_ifs with h
  · exact legal_smartFork _ (legal_catSide hl) (legal_catSide hr)
  · exact legal_smartGall _ hb hl hr (fun _ => h)

mutual

theorem legal_decode (t : Tree) : legal true (decode t) := by
  cases t with
  | empty => trivial
  | tip _ => trivial
  | fork a b => exact legal_smartFork _ (legal_decode a) (legal_decode b)
  | gall b l r => exact legal_ordinaryGall (legal_decode b) (legal_decodeF l) (legal_decodeF r)

theorem legal_decodeF (f : Forest) : forestLegal true (decodeF f) := by
  cases f with
  | nil => trivial
  | cons a f => exact forestLegal_prepend _ (legal_decode a) (legal_decodeF f)

end

theorem decode_ordinary {X : Finset Nat} {d : Tree} (hd : State X d) : Ordinary X (decode d) := by
  obtain ⟨_, hn, htaxa⟩ := hd
  exact ⟨legal_decode d, by rw [leaves_decode]; exact hn, by simpa [taxa, leaves_decode] using htaxa⟩

theorem smartGall_keep (b : Tree) (l r : Forest) (h : 2 ≤ (present b ++ l.items ++ r.items).length) :
    smartGall b l r = .gall b l r := by
  unfold smartGall
  split
  · rename_i he
    rw [he] at h
    simp at h
  · rename_i a he
    rw [he] at h
    simp at h
  · rfl

mutual

private theorem legal_ordinary_code (t : Tree) (h : legal true t) :
    legal false t ∧ decode t = t := by
  cases t with
  | empty => exact ⟨trivial,rfl⟩
  | tip _ => exact ⟨trivial,rfl⟩
  | fork a b =>
    obtain ⟨hneA,hneB,ha,hb⟩ := h
    obtain ⟨hla,hea⟩ := legal_ordinary_code a ha
    obtain ⟨hlb,heb⟩ := legal_ordinary_code b hb
    exact ⟨⟨hneA,hneB,hla,hlb⟩, by simp [decode, hea, heb, smartFork, hneA, hneB]⟩
  | gall b l r =>
    obtain ⟨hne,hsize,hb,hl,hr⟩ := h
    obtain ⟨hlb,heb⟩ := legal_ordinary_code b hb
    obtain ⟨hll,hel⟩ := forest_ordinary_code l hl
    obtain ⟨hlr,her⟩ := forest_ordinary_code r hr
    exact ⟨⟨by simp,hsize,hlb,hll,hlr⟩, by
      rw [decode, heb, hel, her]
      simp only [ordinaryGall, hne rfl, ite_false]
      exact smartGall_keep b l r hsize⟩

private theorem forest_ordinary_code (f : Forest) (h : forestLegal true f) :
    forestLegal false f ∧ decodeF f = f := by
  cases f with
  | nil => exact ⟨trivial,rfl⟩
  | cons a f =>
    obtain ⟨hne,ha,hf⟩ := h
    obtain ⟨hla,hea⟩ := legal_ordinary_code a ha
    obtain ⟨hlf,hef⟩ := forest_ordinary_code f hf
    exact ⟨⟨hne,hla,hlf⟩, by simp [decodeF, hea, hef, prepend, hne]⟩

end

theorem ordinary_code {X : Finset Nat} {t : Tree} (h : Ordinary X t) : State X t ∧ decode t = t := by
  obtain ⟨hl, hn, htaxa⟩ := h
  obtain ⟨hl', he⟩ := legal_ordinary_code t hl
  exact ⟨⟨hl', hn, htaxa⟩, he⟩


theorem decode_smartFork (a b : Tree) :
    decode (smartFork a b) = smartFork (decode a) (decode b) := by
  by_cases ha : a = .empty
  · subst a; simp [smartFork, decode]
  by_cases hb : b = .empty
  · subst b
    by_cases h : decode a = .empty <;> simp [smartFork, decode, ha, h]
  simp [smartFork, ha, hb, decode]

theorem decode_prepend (a : Tree) (f : Forest) :
    decodeF (prepend a f) = prepend (decode a) (decodeF f) := by
  by_cases h : a = .empty
  · subst a; simp [prepend, decode]
  · simp [prepend, decodeF, h]

private theorem items_decodeF (f : Forest) :
    (decodeF f).items = mapChildren decode f.items := by
  cases f with
  | nil => rfl
  | cons a f =>
    rw [decodeF, items_prepend, present_mapChildren decode rfl, Forest.items, items_decodeF f]
    by_cases ha : a = .empty
    · subst a; simp [present, mapChildren, decode]
    · by_cases hd : decode a = .empty <;> simp [mapChildren, present, ha, hd]

private theorem ordinaryGall_small (b : Tree) (l r : Forest)
    (hs : (present b ++ l.items ++ r.items).length ≤ 1) :
    ordinaryGall b l r = smartGall b l r := by
  unfold ordinaryGall
  split_ifs with h
  · subst b
    cases l with
    | nil =>
      cases r with
      | nil => rfl
      | cons a r =>
        cases r with
        | nil =>
          by_cases ha : a = .empty <;> simp [smartFork, catSide, present, Forest.items, smartGall, ha]
        | cons a' rest => simp [present, Forest.items] at hs
    | cons a l =>
      cases l with
      | nil =>
        cases r with
        | nil =>
          by_cases ha : a = .empty <;> simp [smartFork, catSide, present, Forest.items, smartGall, ha]
        | cons a' rest => simp [present, Forest.items] at hs
      | cons a' rest => simp [present, Forest.items] at hs
  · rfl

theorem decode_smartGall (b : Tree) (l r : Forest) :
    decode (smartGall b l r) = ordinaryGall (decode b) (decodeF l) (decodeF r) := by
  have hslots : present (decode b) ++ (decodeF l).items ++ (decodeF r).items =
      mapChildren decode (present b ++ l.items ++ r.items) := by
    rw [present_mapChildren decode rfl, items_decodeF, items_decodeF]
    simp [mapChildren, List.filter_append]
  conv_lhs => rw [smartGall]
  cases hs : present b ++ l.items ++ r.items with
  | nil =>
    rw [hs] at hslots
    rw [ordinaryGall_small, smartGall, hslots]
    · rfl
    · simp [hslots, mapChildren]
  | cons a tail =>
    cases tail with
    | nil =>
      rw [hs] at hslots
      rw [ordinaryGall_small, smartGall, hslots]
      · by_cases h : decode a = .empty <;> simp [mapChildren, h]
      · rw [hslots]
        by_cases h : decode a = .empty <;> simp [mapChildren, h]
    | cons _ _ => rfl

theorem restrict_smartFork (S : Finset Nat) (a b : Tree) :
    restrictOrd S (smartFork a b) = smartFork (restrictOrd S a) (restrictOrd S b) := by
  by_cases ha : a = .empty
  · subst a; simp [smartFork, restrictOrd]
  by_cases hb : b = .empty
  · subst b
    by_cases h : restrictOrd S a = .empty <;> simp [smartFork, restrictOrd, ha, h]
  simp [smartFork, ha, hb, restrictOrd]

theorem restrict_prepend (S : Finset Nat) (a : Tree) (f : Forest) :
    restrictOrdF S (prepend a f) = prepend (restrictOrd S a) (restrictOrdF S f) := by
  by_cases h : a = .empty
  · subst a; simp [prepend, restrictOrd]
  · simp [prepend, restrictOrdF, h]

private theorem restrict_catSide (S : Finset Nat) (f : Forest) :
    restrictOrd S (catSide f) = catSide (restrictOrdF S f) := by
  cases f with
  | nil => rfl
  | cons a f =>
    rw [catSide, restrict_smartFork, restrict_catSide S f, restrictOrdF]
    by_cases h : restrictOrd S a = .empty
    · simp [prepend, h, smartFork]
    · simp [prepend, h, catSide]

private theorem restrict_ordinaryGall (S : Finset Nat) (b : Tree) (l r : Forest) :
    restrictOrd S (ordinaryGall b l r) =
      ordinaryGall (restrictOrd S b) (restrictOrdF S l) (restrictOrdF S r) := by
  by_cases h : b = .empty
  · subst b
    simp only [ordinaryGall, ite_true, restrictOrd]
    rw [restrict_smartFork, restrict_catSide, restrict_catSide]
  · rw [ordinaryGall, if_neg h, smartGall]
    cases hl : l.items with
    | nil =>
      cases l with
      | nil =>
        cases r with
        | nil =>
          simp only [present, h, ite_false, Forest.items, List.append_nil]
          by_cases hb : restrictOrd S b = .empty <;>
            simp [ordinaryGall, present, smartGall, restrictOrdF, Forest.items, catSide, smartFork, hb]
        | cons a rest => simp [present, h, Forest.items, restrictOrd]
      | cons a rest => simp [Forest.items] at hl
    | cons a tail => simp [present, h, hl, restrictOrd]

mutual

theorem decode_trace_tree (d : Tree) (Y : Finset Nat) :
    decode (trace Y d) = restrictOrd Y (decode d) := by
  cases d with
  | empty => rfl
  | tip x => by_cases h : x ∈ Y <;> simp [trace, restrictOrd, decode, h]
  | fork a b =>
    rw [trace, decode_smartFork, decode_trace_tree a, decode_trace_tree b, decode, restrict_smartFork]
  | gall b l r =>
    rw [trace, decode_smartGall, decode_trace_tree b, decode_trace_forest l,
      decode_trace_forest r, decode, restrict_ordinaryGall]

theorem decode_trace_forest (d : Forest) (Y : Finset Nat) :
    decodeF (traceF Y d) = restrictOrdF Y (decodeF d) := by
  cases d with
  | nil => rfl
  | cons a f =>
    rw [traceF, decode_prepend, decode_trace_tree a, decode_trace_forest f, decodeF, restrict_prepend]

end

theorem decode_trace {X : Finset Nat} {d : Tree} (_hd : State X d) (Y : Finset Nat) :
    decode (trace Y d) = restrictOrd Y (decode d) := decode_trace_tree d Y

end TrinetBlocks
