module
public import WeightedFit.Geometry
@[expose] public section
namespace WeightedFit

/-- Full recovery statement from two raw normalized quartet observations. -/
theorem internal_attachment_recover
    (a b t a' b' t' K₁ K₂ : ℝ)
    (ha : 0<a) (hb : 0<b) (ht : 0<t)
    (ha' : 0<a') (hb' : 0<b') (ht' : 0<t')
    (hK₁ : 0<K₁) (hK₂ : 0<K₂)
    (hsum : a+b=a'+b')
    (h₁ : localQuartetWeight a (K₁+t+b)=localQuartetWeight a' (K₁+t'+b'))
    (h₂ : localQuartetWeight b (K₂+t+a)=localQuartetWeight b' (K₂+t'+a')) :
    a=a' ∧ b=b' ∧ t=t' := by
  let w₁ := localQuartetWeight a (K₁+t+b)
  let w₂ := localQuartetWeight b (K₂+t+a)
  have hw₁ : 0<w₁ ∧ w₁<1 := localWeight_between ha (by positivity)
  have hw₂ : 0<w₂ ∧ w₂<1 := localWeight_between hb (by positivity)
  have he₁ : (2-2*w₁)*a-w₁*(K₁+t+b)=0 :=
    weight_equation (by positivity) rfl
  have he₁' : (2-2*w₁)*a'-w₁*(K₁+t'+b')=0 :=
    weight_equation (by positivity) h₁.symm
  have he₂ : (2-2*w₂)*b-w₂*(K₂+t+a)=0 :=
    weight_equation (by positivity) rfl
  have he₂' : (2-2*w₂)*b'-w₂*(K₂+t'+a')=0 :=
    weight_equation (by positivity) h₂.symm
  obtain ⟨hd₁,hd₂⟩ := internal_attachment_difference
    a b t a' b' t' K₁ K₂ w₁ w₂ hsum he₁ he₁' he₂ he₂'
  obtain ⟨hda,hdb,hdt⟩ := internal_attachment_unique
    (a'-a) (b'-b) (t'-t) w₁ w₂ hw₁.1 hw₂.1 hw₁.2 hw₂.2
    (by linarith [hsum]) hd₁ hd₂
  constructor
  · linarith
  constructor <;> linarith

/-- Full pendant-edge recovery from a replacement path sum and one raw quartet weight. -/
theorem pendant_attachment_recover
    (a b t a' b' t' K : ℝ)
    (hden : K+a+t+2*b≠0) (hden' : K+a'+t'+2*b'≠0)
    (hsum : a+b=a'+b') (htip : b+t=b'+t')
    (hw : localQuartetWeight b (K+a+t)=localQuartetWeight b' (K+a'+t')) :
    a=a' ∧ b=b' ∧ t=t' := by
  let w := localQuartetWeight b (K+a+t)
  have he : (2-2*w)*b-w*(K+a+t)=0 := weight_equation hden rfl
  have he' : (2-2*w)*b'-w*(K+a'+t')=0 := weight_equation hden' hw.symm
  have hd := pendant_attachment_difference a b t a' b' t' K w hsum he he'
  obtain ⟨hdb,hdt⟩ := pendant_attachment_unique (b'-b) (t'-t) w
    (by linarith [htip]) hd
  constructor
  · linarith
  constructor <;> linarith

end WeightedFit
