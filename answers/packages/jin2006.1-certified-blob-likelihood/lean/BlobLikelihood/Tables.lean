module
public import BlobLikelihood.TableDefs
public import BlobLikelihood.Greedy

@[expose] public noncomputable section
namespace BlobLikelihood

theorem prefix_iff (f g : Message) :
    PrefixLe f g ↔ ∀ c : Message, Decreasing c → contextScore c f ≤ contextScore c g := by
  constructor
  · rintro ⟨a,b,d,e⟩ c ⟨h3,h2,h1,h0⟩
    norm_num [contextScore, Fin.sum_univ_succ]
    have u := mul_le_mul_of_nonneg_left a (sub_nonneg.mpr h0)
    have v := mul_le_mul_of_nonneg_left b (sub_nonneg.mpr h1)
    have w := mul_le_mul_of_nonneg_left d (sub_nonneg.mpr h2)
    have z := mul_le_mul_of_nonneg_left e h3
    linarith only [u,v,w,z]
  · intro h
    have a := h ![1,0,0,0] (by norm_num [Decreasing])
    have b := h ![1,1,0,0] (by norm_num [Decreasing])
    have d := h ![1,1,1,0] (by norm_num [Decreasing])
    have e := h ![1,1,1,1] (by norm_num [Decreasing])
    norm_num [contextScore, Fin.sum_univ_succ] at a b d e
    exact ⟨a,b,by linarith,by linarith⟩

theorem combine_representatives (op : Message → Message → Message)
    (hop : PreservesOrder op) (S T : Finset Message) (u v : Message)
    (hu : Represents S u) (hv : Represents T v) :
    Represents (joinTable op S T) (op u v) := by
  obtain ⟨closed,left,right⟩ := hop
  refine ⟨Finset.mem_image.mpr ⟨(u,v), Finset.mem_product.mpr ⟨hu.1,hv.1⟩,rfl⟩, ?_⟩
  intro x hx
  obtain ⟨⟨f,g⟩,hfg,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hf,hg⟩ := Finset.mem_product.mp hfg
  obtain ⟨df,pf⟩ := hu.2 f hf
  obtain ⟨dg,pg⟩ := hv.2 g hg
  refine ⟨closed f g df dg,(prefix_iff (op f g) (op u v)).2 ?_⟩
  intro c hc
  obtain ⟨a,ha,ea⟩ := left c g hc dg
  obtain ⟨b,hb,eb⟩ := right c u hc (hu.2 u hu.1).1
  calc
    contextScore c (op f g) ≤ contextScore c (op u g) := by
      rw [ea,ea]
      exact (prefix_iff f u).1 pf a ha
    _ ≤ contextScore c (op u v) := by
      rw [eb,eb]
      exact (prefix_iff g v).1 pg b hb

lemma decreasing_product {f g : Message} (hf : Decreasing f) (hg : Decreasing g) :
    Decreasing (fun a => f a * g a) := by
  obtain ⟨a,b,c,d⟩ := hf
  obtain ⟨u,v,w,z⟩ := hg
  exact ⟨mul_nonneg a u, mul_le_mul b v u (a.trans b),
    mul_le_mul c w (u.trans v) ((a.trans b).trans c),
    mul_le_mul d z (by linarith) (by linarith)⟩

lemma decreasing_stem {f : Message} (hf : Decreasing f) : Decreasing (stem f) := by
  obtain ⟨a,b,c,d⟩ := hf
  simp only [Decreasing, stem_formula]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem jc_preserves_order : PreservesOrder jcJoin := by
  refine ⟨fun _ _ hf hg => decreasing_stem (decreasing_product hf hg), ?_, ?_⟩
  · intro c g hc hg
    exact ⟨_,decreasing_product (decreasing_stem hc) hg, fun f => left_score c f g⟩
  · intro c f hc hf
    exact ⟨_,decreasing_product (decreasing_stem hc) hf, fun g => right_score c f g⟩

theorem test_representative (S : Finset Message) (u : Message) (hu : u ∈ S)
    (h : ∀ f ∈ S, rankScore f ≤ rankScore u) :
    Represents S u ↔ ∃ v, Represents S v := by
  refine ⟨fun hr => ⟨u,hr⟩, ?_⟩
  rintro ⟨v,hv⟩
  have hh := h v hv.1
  unfold rankScore at hh
  obtain ⟨a,b,c,d⟩ := (hv.2 u hu).2
  have he : u = v := by
    funext i
    fin_cases i <;> norm_num <;> linarith
  exact he.symm ▸ hv

theorem representative_best (S : Finset Message) (u c : Message) (h : Represents S u)
    (hc : Decreasing c) :
    IsGreatest {z : ℝ | ∃ f ∈ S, contextScore c f = z} (contextScore c u) := by
  refine ⟨⟨u,h.1,rfl⟩,?_⟩
  rintro _ ⟨f,hf,rfl⟩
  exact (prefix_iff f u).1 (h.2 f hf).2 c hc

end BlobLikelihood
