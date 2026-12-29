module

public import AllLevelsAPX.Main

@[expose] public section

noncomputable section
namespace AllLevelsAPX
open Finset
open scoped Classical BigOperators

@[simp] theorem touches_query (a b c t : ℕ) :
    touches (query a b c) t ↔ t = a ∨ t = b ∨ t = c := by
  simp only [touches, query]
  omega

@[simp] theorem rename_query (f : ℕ → ℕ) (a b c : ℕ) :
    rename (query a b c) f = query (f a) (f b) (f c) := by
  simp only [rename, query]
  rcases le_total a b with h | h
  · simp [min_eq_left h, max_eq_right h]
  · simp [min_eq_right h, max_eq_left h, min_comm, max_comm]

theorem guard_image (k g x z : ℕ) :
    guards k g x z = (pattern k).image (fun t => rename t (stamp k g x z)) := rfl

theorem regular_loc (g i u v : ℕ) (h : u ≠ v) :
    regular g (masterX i) (masterZ i) (vertex u) (vertex v) := by
  unfold regular masterX masterZ vertex privateTaxon
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun s => ⟨?_, ?_, ?_, ?_⟩⟩ <;> omega

theorem regular_link (g i j : ℕ) (h : i ≠ j) :
    regular g (masterX i) (masterZ i) (masterZ j) (masterX j) := by
  unfold regular masterX masterZ privateTaxon
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun s => ⟨?_, ?_, ?_, ?_⟩⟩ <;> omega

theorem guard_rename {g a b : ℕ} (k h : ℕ) (f : ℕ → ℕ)
    (hp : ∀ i, f (privateTaxon g i) = privateTaxon h i) :
    (guards k g a b).image (fun t => rename t f) = guards k h (f a) (f b) := by
  rw [guard_image, guard_image, image_image]
  have tag (i : ℕ) : f (stamp k g a b i) = stamp k h (f a) (f b) i := by
    simp only [stamp]
    split_ifs <;> simp [hp]
  apply image_congr
  intro t _
  change rename (query _ _ _) _ = _
  rw [rename_query, tag, tag, tag]
  rfl

theorem packet_card_le {g a b c d : ℕ} (k : ℕ) (type : Packet)
    (ok : regular g a b c d) (h w x y z : ℕ) :
    (packet k h w x y z type).card ≤ (packet k g a b c d type).card := by
  let f := fun n => if n = a then w else if n = b then x else if n = c then y else
    if n = d then z else privateTaxon h (Nat.unpair (n / 3)).2
  obtain ⟨ab, ac, ad, bc, bd, cd, p⟩ := ok
  have hp (i : ℕ) : f (privateTaxon g i) = privateTaxon h i := by
    obtain ⟨ha, hb, hc, hd⟩ := p i
    have hdv : privateTaxon g i / 3 = Nat.pair g i := by unfold privateTaxon; omega
    simp [f, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hd, hdv]
  have map : (packet k g a b c d type).image (fun t => rename t f) =
      packet k h w x y z type := by
    cases type <;> simp only [packet, image_union, guard_rename k h f hp] <;>
      simp [f, Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd]
  rw [← map]
  exact card_image_le

theorem quad_card {u v : ℕ} (k g i : ℕ) (extra : Bool) (uv : u ≠ v) :
    (quad extra k g (masterX i) (masterZ i) (vertex u) (vertex v)).card = packetSize k extra :=
  le_antisymm (packet_card_le k _ (regular_loc 0 0 0 1 (by decide)) _ _ _ _ _)
    (packet_card_le k _ (regular_loc g i u v uv) _ _ _ _ _)

theorem link_card {i j : ℕ} (k g : ℕ) (ij : i ≠ j) :
    (linkGroup k g i j).card = linkSize k :=
  le_antisymm (packet_card_le k .link (regular_link 0 0 1 (by decide)) _ _ _ _ _)
    (packet_card_le k .link (regular_link g i j ij) _ _ _ _ _)

theorem guard_touch {t : Triple} {k g a b x : ℕ} (h : t ∈ guards k g a b) (ht : touches t x) :
    x = a ∨ x = b ∨ ∃ i, x = privateTaxon g i := by
  rw [guard_image] at h
  obtain ⟨s, _, rfl⟩ := mem_image.mp h
  have claim (i : ℕ) : stamp k g a b i = a ∨ stamp k g a b i = b ∨
      ∃ j, stamp k g a b i = privateTaxon g j := by
    simp only [stamp]
    split_ifs <;> simp
  simp only [rename, touches_query] at ht
  rcases ht with rfl | rfl | rfl <;> exact claim _

theorem guard_uses_private {t : Triple} {k g a b : ℕ} (h : t ∈ guards k g a b) :
    ∃ i, touches t (privateTaxon g i) := by
  rw [guard_image] at h
  obtain ⟨s, hs, rfl⟩ := mem_image.mp h
  obtain ⟨lt, ne, nf⟩ := (mem_filter.mp (mem_filter.mp hs).1).2
  have get : ∃ j, touches s j ∧ j ≠ slotX k ∧ j ≠ slotZ k := by
    by_cases ha : s.1 ≠ slotX k ∧ s.1 ≠ slotZ k
    · exact ⟨_, Or.inl rfl, ha⟩
    by_cases hb : s.2.1 ≠ slotX k ∧ s.2.1 ≠ slotZ k
    · exact ⟨_, Or.inr (Or.inl rfl), hb⟩
    exact ⟨_, Or.inr (Or.inr rfl), by omega⟩
  obtain ⟨j, hj, hx, hz⟩ := get
  have stampj : privateTaxon g j = stamp k g a b j := by simp [stamp, hx, hz]
  refine ⟨j, ?_⟩
  rw [stampj]
  simp only [rename, touches_query]
  rcases hj with rfl | rfl | rfl <;> simp

theorem packet_private {t : Triple} {k g a b c d : ℕ} {p : Packet}
    (h : t ∈ packet k g a b c d p) : ∃ i, touches t (privateTaxon g i) := by
  cases p <;> simp only [packet, mem_union] at h
  · rcases h with h|h <;> exact guard_uses_private h
  all_goals rcases h with (h|h)|h <;> exact guard_uses_private h

theorem packet_touch {t : Triple} {k g a b c d x : ℕ} {p : Packet}
    (h : t ∈ packet k g a b c d p) (ht : touches t x) :
    x = a ∨ x = b ∨ x = c ∨ x = d ∨ ∃ i, x = privateTaxon g i := by
  cases p <;> simp only [packet, mem_union] at h
  · rcases h with h | h <;> have := guard_touch h ht <;> tauto
  all_goals rcases h with (h|h) | h <;> have := guard_touch h ht <;> tauto

theorem packet_id {t : Triple} {k g a b c d i j : ℕ} {p : Packet}
    (h : t ∈ packet k g a b c d p) (ht : touches t (privateTaxon i j))
    (pub : a ≠ privateTaxon i j ∧ b ≠ privateTaxon i j ∧
      c ≠ privateTaxon i j ∧ d ≠ privateTaxon i j) : i = g := by
  obtain ha | hb | hc | hd | ⟨m, hm⟩ := packet_touch h ht
  · exact False.elim (pub.1 ha.symm)
  · exact False.elim (pub.2.1 hb.symm)
  · exact False.elim (pub.2.2.1 hc.symm)
  · exact False.elim (pub.2.2.2 hd.symm)
  · exact (private_label_injective hm).1

end AllLevelsAPX
