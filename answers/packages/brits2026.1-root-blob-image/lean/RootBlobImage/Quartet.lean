module

public import RootBlobImage.Lift

@[expose] public section
namespace RootBlobImage

theorem eval_blend (w : ℝ) (a b : Channel) (s : State) :
    eval (blend w a b) s = w * eval a s + (1-w) * eval b s := by
  cases s <;> dsimp [eval,blend]
  ring

theorem quartet_blend (a b c d e f : Channel) (w : ℝ) (i j k l : State) :
    quartet a b c d (blend w e f) i j k l =
      w * quartet a b c d e i j k l + (1-w) * quartet a b c d f i j k l := by
  unfold quartet
  rw [eval_blend]
  split_ifs <;> ring

theorem network_reduction (a b c d : Channel) (n : Blob) (i j k l : State) :
    network a b c d n i j k l = quartet a b c d (effective n) i j k l := by
  simp only [network,effective,quartet_blend]

/- The numerator and denominator of the character-wise internal-edge ratio. -/
theorem scalar_ratio (a b c d e : ℝ) :
    (a*c*e)*(b*d*e) = (a*b)*(c*d)*e^2 := by ring

theorem scalar_internal_unique {a b c d e A B C D E : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (he : 0 < e) (hE : 0 < E)
    (h12 : a*b = A*B) (h34 : c*d = C*D)
    (h13 : a*c*e = A*C*E) (h24 : b*d*e = B*D*E) : e = E := by
  have hratio : (a*b)*(c*d)*e^2 = (a*b)*(c*d)*E^2 := by
    calc
      (a*b)*(c*d)*e^2 = (a*c*e)*(b*d*e) := (scalar_ratio a b c d e).symm
      _ = (A*C*E)*(B*D*E) := by rw [h13,h24]
      _ = (A*B)*(C*D)*E^2 := scalar_ratio A B C D E
      _ = (a*b)*(c*d)*E^2 := by rw [← h12,← h34]
  have hden : 0 < (a*b)*(c*d) := mul_pos (mul_pos ha hb) (mul_pos hc hd)
  have hsq : e^2 = E^2 := mul_left_cancel₀ (ne_of_gt hden) hratio
  have hprod : (e-E)*(e+E) = 0 := by nlinarith
  rcases mul_eq_zero.mp hprod with h | h
  · linarith
  · linarith

theorem internal_unique
    {a b c d e A B C D E : Channel}
    (ha : Admissible a) (hb : Admissible b) (hc : Admissible c) (hd : Admissible d)
    (he : Admissible e) (hE : Admissible E)
    (h : ∀ i j k l, quartet a b c d e i j k l = quartet A B C D E i j k l) : e = E := by
  apply Channel.ext
  · apply scalar_internal_unique ha.x_pos hb.x_pos hc.x_pos hd.x_pos he.x_pos hE.x_pos
    · simpa [quartet,xor,eval] using h .C .C .A .A
    · simpa [quartet,xor,eval] using h .A .A .C .C
    · simpa [quartet,xor,eval] using h .C .A .C .A
    · simpa [quartet,xor,eval] using h .A .C .A .C
  · apply scalar_internal_unique ha.y_pos hb.y_pos hc.y_pos hd.y_pos he.y_pos hE.y_pos
    · simpa [quartet,xor,eval] using h .G .G .A .A
    · simpa [quartet,xor,eval] using h .A .A .G .G
    · simpa [quartet,xor,eval] using h .G .A .G .A
    · simpa [quartet,xor,eval] using h .A .G .A .G
  · apply scalar_internal_unique ha.z_pos hb.z_pos hc.z_pos hd.z_pos he.z_pos hE.z_pos
    · simpa [quartet,xor,eval] using h .T .T .A .A
    · simpa [quartet,xor,eval] using h .A .A .T .T
    · simpa [quartet,xor,eval] using h .T .A .T .A
    · simpa [quartet,xor,eval] using h .A .T .A .T

/- The observed-image classification allows every pendant channel in the
competing network to change. There is therefore no fixed-pendant loophole. -/
theorem quartet_image_iff (f : Family)
    {a b c d e : Channel}
    (ha : Admissible a) (hb : Admissible b) (hc : Admissible c) (hd : Admissible d)
    (he : Admissible e) (hf : InFamily f e) :
    (∃ A B C D : Channel, ∃ n : Blob, Valid n ∧ HasFamily f n ∧
      (∀ i j k l, quartet a b c d e i j k l = network A B C D n i j k l)) ↔
      Strict e := by
  constructor
  · rintro ⟨A,B,C,D,n,hn,_,h⟩
    have hs := effective_strict hn
    have heq : e = effective n := internal_unique ha hb hc hd he hs.adm (by
      intro i j k l
      rw [← network_reduction]
      exact h i j k l)
    rw [heq]
    exact hs
  · intro h
    refine ⟨a,b,c,d,lift e,lift_valid h,lift_has_family hf,?_⟩
    intro i j k l
    rw [network_reduction,lift_effective h]

theorem boundary_admissible : Admissible boundary := by
  constructor <;> norm_num [boundary,p1,p2,p3]

theorem boundary_k2p : InFamily .K2P boundary := by
  norm_num [InFamily,boundary]

theorem boundary_zero : p2 boundary = 0 := by norm_num [boundary,p2]

theorem boundary_not_strict : ¬ Strict boundary := by
  intro h
  have hp := h.p2_pos
  rw [boundary_zero] at hp
  exact (lt_irrefl 0) hp

theorem boundary_not_product :
    ¬ ∃ a b : Channel, Admissible a ∧ Admissible b ∧ mul a b = boundary := by
  rintro ⟨a,b,ha,hb,he⟩
  have hs := mul_strict ha hb
  rw [he] at hs
  exact boundary_not_strict hs

theorem boundary_not_network
    {a b c d : Channel}
    (ha : Admissible a) (hb : Admissible b) (hc : Admissible c) (hd : Admissible d) :
    ¬ ∃ A B C D : Channel, ∃ n : Blob, Valid n ∧
      (∀ i j k l, quartet a b c d boundary i j k l = network A B C D n i j k l) := by
  rintro ⟨A,B,C,D,n,hn,h⟩
  have hs := effective_strict hn
  have heq : boundary = effective n :=
    internal_unique ha hb hc hd boundary_admissible hs.adm (by
      intro i j k l
      rw [← network_reduction]
      exact h i j k l)
  rw [← heq] at hs
  exact boundary_not_strict hs

theorem explicit_boundary_not_network :
    ¬ ∃ A B C D : Channel, ∃ n : Blob, Valid n ∧
      (∀ i j k l,
        quartet (jc (1/2)) (jc (1/2)) (jc (1/2)) (jc (1/2)) boundary i j k l =
          network A B C D n i j k l) := by
  have hj := (jc_strict (by norm_num : (0:ℝ) < 1/2) (by norm_num : (1/2:ℝ) < 1)).adm
  exact boundary_not_network hj hj hj hj

theorem jc_all_realized {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ b : Blob, Valid b ∧ HasFamily .JC b ∧ effective b = jc t := by
  exact (effective_image_iff .JC (jc_in_family .JC t)).2 (jc_strict ht0 ht1)

end RootBlobImage
