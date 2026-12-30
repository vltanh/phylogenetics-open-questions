module

public import LocusQuartets.RootBirthLaw

@[expose] public noncomputable section

namespace LocusQuartets.Root

namespace Birth

open Kingman

/-- Exchange the two affected marks. Their pairing stays fixed while
the rival pairings are interchanged. -/
def exchange (p : Pattern) : Pattern := ⟨p.y,p.x,p.z,p.w,p.hidden⟩

def rival : Split → Split
  | .xy => .xy
  | .xz => .xw
  | .xw => .xz

private theorem exchange_colors (p : Pattern) (a : ℕ) :
    colors (exchange p) a = colors p a := by
  simp only [colors,exchange]
  omega

private theorem exchange_choices (p : Pattern) (a : ℕ) :
    choices (exchange p) a = choices p a := by
  simp only [choices,exchange]
  ac_rfl

private theorem exchange_spec (p : Pattern) (a b : ℕ) :
    spec (exchange p) a b = spec p a b := by
  simp only [spec,exchange_colors]
  rfl

private theorem exchange_pairing (p : Pattern) (a : ℕ) (h : colors p a = 2) :
    pairing (exchange p) a = rival (pairing p a) := by
  by_cases hx : a &&& p.x = 0 <;> by_cases hy : a &&& p.y = 0 <;>
    by_cases hz : a &&& p.z = 0 <;> by_cases hw : a &&& p.w = 0 <;>
    simp [exchange, colors, pairing, present, hx, hy, hz, hw, rival] at h ⊢

private theorem exchange_match (a b : Split) :
    (rival a == rival b) = (a == b) := by
  cases a <;> cases b <;> rfl

private theorem exchange_accepts (p : Pattern) (s : Split) (a b e : ℕ) :
    accepts (exchange p) (rival s) a b e = accepts p s a b e := by
  have no {k : ℕ} (hk : k ≠ 2) : (k == 2) = false :=
    Bool.eq_false_iff.mpr fun h' => hk (beq_iff_eq.mp h')
  simp only [accepts,exchange_colors]
  by_cases ha : colors p a = 2
  · rw [exchange_pairing p a ha,exchange_match]
    by_cases hb : colors p b = 2
    · rw [exchange_pairing p b hb,exchange_match]
    · simp [no hb]
  · by_cases hb : colors p b = 2
    · rw [exchange_pairing p b hb,exchange_match]
      simp [no ha]
    · simp [no ha,no hb]

theorem exchange_score (p : Pattern) (agg : Bool) (s : Split) (t : Tree) (e w : ℕ) :
    score (exchange p) agg (rival s) t e w = score p agg s t e w := by
  induction t generalizing e w with
  | leaf => rfl
  | join l r hl hr =>
    simp only [score,exchange_spec,exchange_accepts,exchange_colors,exchange_choices,hl,hr]

theorem transports {S : ℕ} (hx : 0 ∈ lineages S) (hy : 1 ∈ lineages S) :
    Transports (Equiv.swap 0 1) (birth S) (exchange (birth S)) := by
  let σ := Equiv.swap (0 : ℕ) 1
  have he : permute σ S = S := fixed (iff_of_true hx hy)
  have h4 : σ 4 = 4 := by simp [σ, Equiv.swap_apply_def]
  have hD : permute σ 16 = 16 := by
    rw [show (16:ℕ) = 2^4 by decide,permute_bit,h4]
  have hc (i : ℕ) : permute σ (carriers S i) = carriers S (σ i) := by
    have hb : S.testBit (σ i) = S.testBit i := by
      apply Bool.eq_iff_iff.mpr
      have h := mem_permute σ i S
      rwa [he,mem_lineages,mem_lineages] at h
    rw [carriers,carriers,permute_or,permute_bit,hb]
    split
    · rw [hD]
    · rw [permute_zero]
  have h₀ := hc 0
  have h₁ := hc 1
  have h₂ := hc 2
  have h₃ := hc 3
  simp only [σ,Equiv.swap_apply_left,Equiv.swap_apply_right,
    show Equiv.swap (0:ℕ) 1 2 = 2 by decide,show Equiv.swap (0:ℕ) 1 3 = 3 by decide]
    at h₀ h₁ h₂ h₃
  refine ⟨h₀,h₁,h₂,h₃,?_⟩
  intro a b
  change conflict S (permute σ a) (permute σ b) = conflict S a b
  have ha : (permute σ a).testBit 4 = a.testBit 4 := by
    apply Bool.eq_iff_iff.mpr
    have h := mem_permute σ 4 a
    rwa [h4,mem_lineages,mem_lineages] at h
  have hb : permute σ b &&& S = 0 ↔ b &&& S = 0 := by
    simpa only [permute_and,he,permute_zero] using
      (permute_injective σ).eq_iff (a := b &&& S) (b := 0)
  apply Bool.eq_iff_iff.mpr
  simp only [conflict,ha,Bool.and_eq_true,bne_iff_ne,Ne,hb]

end Birth

/-- The law of every pairwise contrast is invariant under exchange of the
rivals xz and xw, since both x and y lie below the birth. -/
theorem birth_exchange {m S : ℕ} (hm : lineages 31 ⊆ lineages m)
    (hx : 0 ∈ lineages S) (hy : 1 ∈ lineages S) (agg : Bool) (a b : Split) (f : ℝ → ℝ) :
    rootTest (birth S) m agg (Birth.rival a) (Birth.rival b) f =
      rootTest (birth S) m agg a b f := by
  obtain ⟨h₀,h₁,_⟩ := Birth.slots hm
  rw [Kingman.rootTest_relabel (Birth.transports hx hy) m (Birth.positive hm),
    Birth.fixed (iff_of_true h₀ h₁)]
  simp only [rootTest,Birth.exchange_score]

theorem birth_rivals_zero {m S : ℕ} (hm : lineages 31 ⊆ lineages m)
    (hx : 0 ∈ lineages S) (hy : 1 ∈ lineages S) (agg : Bool) :
    rootTest (birth S) m agg .xz .xw id = 0 := by
  have he := birth_exchange hm hx hy agg .xz .xw id
  simp only [Birth.rival,rootTest_id] at he ⊢
  linarith

end LocusQuartets.Root
