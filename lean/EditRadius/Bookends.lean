module

public import EditRadius.Span
public import EditRadius.Echo

@[expose] public noncomputable section

namespace EditRadius

open Finset

def spot (W : Word) (i : ℕ) (s : List Event) (h : ℕ) := (part W 0 i s).length+(h-i)

theorem spot_band {W : Word} {i h : ℕ} {s : List Event} {A : Finset ℕ}
    (hi : i ≤ h) (hw : h ≤ W.length) (hs : legal i A 0 s) :
    h ≤ spot W i s h + s.length ∧ spot W i s h ≤ h + s.length := by
  have p := (part_path (Nat.zero_le _) (hi.trans hw) hs).band
  rw [sl_length (hi.trans hw), Nat.sub_zero] at p
  unfold spot
  omega

theorem part_more {W : Word} {i j k : ℕ} {s : List Event} {A : Finset ℕ}
    (hi : i ≤ j) (hj : j ≤ k) (hw : k ≤ W.length) (hs : legal j A i s) :
    part W i k s = part W i j s ++ sl W j k := by
  simpa [part,write] using part_join hi hj hw hs (s:=s) (t:=[]) (by trivial)

theorem part_earlier {W : Word} {i j k : ℕ} {s : List Event} {A : Finset ℕ}
    (hi : i ≤ j) (hj : j ≤ k) (hw : k ≤ W.length) (hs : legal k A j s) :
    part W i k s = sl W i j ++ part W j k s := by
  simpa [part,write] using part_join hi hj hw (s:=[]) (by trivial) hs

theorem spot_len {W : Word} {i h : ℕ} {s : List Event} {A : Finset ℕ}
    (hi : i ≤ h) (hw : h ≤ W.length) (hs : legal i A 0 s) :
    spot W i s h = (part W 0 h s).length := by
  rw [part_more (Nat.zero_le _) hi hw hs,List.length_append,sl_length hw,spot]

theorem output_three {W : Word} {i j : ℕ} {l m u : List Event} {A : Finset ℕ}
    (h : i ≤ j) (hw : j ≤ W.length)
    (hl : legal i A 0 l) (hm : legal j A i m) (hu : legal W.length A j u) :
    write 0 W (l++m++u) = part W 0 i l ++ part W i j m ++ part W j W.length u := by
  have lm := legal_join (Nat.zero_le _) h hl hm
  have out := part_join (Nat.zero_le _) hw le_rfl lm hu (W:=W)
  rw [part_join (Nat.zero_le _) h hw hl hm] at out
  simpa only [part,sl,List.take_length,List.drop_zero] using out

theorem gap_copy {W : Word} {i j : ℕ} {l u : List Event} {A : Finset ℕ}
    (h : i ≤ j) (hw : j ≤ W.length) (hl : legal i A 0 l) (hu : legal W.length A j u) :
    Stretch W (write 0 W (l++u)) i j ((part W 0 i l).length) := by
  apply stretch_of_eq hw (v:=part W j W.length u)
  simpa [part,write] using output_three h hw hl (m:=[]) (by trivial) hu

structure Fences (W : Word) (A : Finset ℕ) (l m u : List Event) (i a b j : ℕ) : Prop where
  ia : i ≤ a
  ab : a ≤ b
  bj : b ≤ j
  jw : j ≤ W.length
  hl : legal i A 0 l
  hm : legal b A a m
  hu : legal W.length A j u

theorem Fences.widen {W : Word} {A : Finset ℕ} {l m u : List Event} {i a b j h k : ℕ}
    (f : Fences W A l m u i a b j) (h1 : i ≤ h) (h2 : h ≤ a) (k1 : b ≤ k) (k2 : k ≤ j) :
    legal h A 0 l ∧ legal k A h m ∧ legal W.length A k u := by
  refine ⟨legal_restrict f.hl ?_,legal_restrict f.hm ?_,legal_restrict f.hu ?_⟩
  · intro e he
    exact ⟨Nat.zero_le _,((legal_iff.mp f.hl).1 e he).2.1.trans h1⟩
  · intro e he
    have h := (legal_iff.mp f.hm).1 e he
    exact ⟨h2.trans h.1,h.2.1.trans k1⟩
  · intro e he
    have h := (legal_iff.mp f.hu).1 e he
    exact ⟨k2.trans h.1,h.2.1⟩

theorem Fences.copies {W : Word} {A : Finset ℕ} {l m u : List Event} {i a b j : ℕ}
    (f : Fences W A l m u i a b j) :
    Stretch W (write 0 W (l++m++u)) i a (spot W i l i) ∧
    Stretch W (write 0 W (l++m++u)) b j (spot W b (l++m) b) := by
  have bw := f.bj.trans f.jw
  obtain ⟨hl,hm,hu⟩ := f.widen f.ia le_rfl le_rfl f.bj
  simp only [spot,Nat.sub_self,Nat.add_zero]
  constructor
  · rw [List.append_assoc]
    exact gap_copy f.ia (f.ab.trans bw) f.hl (legal_join f.ab bw hm hu)
  · exact gap_copy f.bj f.jw (legal_join (Nat.zero_le _) f.ab hl hm) f.hu

end EditRadius
