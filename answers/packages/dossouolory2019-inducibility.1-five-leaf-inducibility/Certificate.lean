module
public import RealSpines
@[expose] public section
namespace FiveLeaf

/-- Integer masses from the root downwards. The final mass is the terminal block. -/
def certificate : Weighted :=
  .join (.tip 3032479)
    (.join (.tip 6064966)
    (.join (.tip 15878291)
    (.join (.tip 43275605)
    (.join (.tip 118217296)
    (.join (.tip 322975827)
    (.join (.tip 882401523)
    (.join (.tip 2410881241)
    (.join (.tip 6587521620)
    (.join (.tip 18004153379)
    (.join (.tip 49242991783)
    (.join (.tip 135076876291)
    (.tip 787285729699))))))))))))

noncomputable def certifiedValue : ℝ := 10813032457752971140573836271220086621304720510453660906803 / 43750000000000000000000000000000000000000000000000000000000

theorem certificate_score : efficiency certificate = certifiedValue := by
  norm_num [certificate,certifiedValue,efficiency,objective,weight,base]

theorem certified_lower : certifiedValue < inducibility := by
  rw [←certificate_score]
  apply strict_finite_spine
  · norm_num [certificate,positive]
  · unfold certificate
    repeat' apply RealSpine.left
    exact RealSpine.tip _

theorem decimal_lower : (24715502760578219:ℝ)/10^17 < inducibility := by
  apply lt_trans _ certified_lower
  norm_num [certifiedValue]

end FiveLeaf
