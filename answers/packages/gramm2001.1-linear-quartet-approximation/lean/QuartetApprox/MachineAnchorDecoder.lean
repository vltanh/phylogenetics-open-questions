module
public import QuartetApprox.MachineAnchorBody
@[expose] public section
namespace QuartetApprox.AnchorInputMachine

theorem strictQuad_nodup (x y z w : Nat) (h : StrictQuad x y z w) : [x,y,z,w].Nodup := by
  obtain ⟨hxy,hyz,hzw⟩ := h
  have hxy' : x≠y := by omega
  have hxz : x≠z := by omega
  have hxw : x≠w := by omega
  have hyz' : y≠z := by omega
  have hyw : y≠w := by omega
  have hzw' : z≠w := by omega
  simp [hxy',hxz,hxw,hyz',hyw,hzw']

/-- The finite tuple controller's emitted value is exactly the decoder in
the original mathematical anchor construction. -/
theorem selectedAcc_decode (a x y z w : Nat) (proper : [x,y,z,w].Nodup)
    (value : Fin 3) (acc : List Bool) :
    selectedAcc a x y z w value acc=
      if a∈[x,y,z,w] then (tagBits (decodeAnchor [x,y,z,w] a value)).reverse++acc else acc := by
  by_cases hx : a=x
  · subst a
    have hd : decodeAnchor [x,y,z,w] x value=anchorInverse 0 value := by
      simpa using decodeAnchor_named x y z w proper 0 value
    simp [selectedAcc,emitAcc,hd]
  · by_cases hy : a=y
    · subst a
      have hd : decodeAnchor [x,y,z,w] y value=anchorInverse 1 value := by
        simpa using decodeAnchor_named x y z w proper 1 value
      simp [selectedAcc,emitAcc,hx,hd]
    · by_cases hz : a=z
      · subst a
        have hd : decodeAnchor [x,y,z,w] z value=anchorInverse 2 value := by
          simpa using decodeAnchor_named x y z w proper 2 value
        simp [selectedAcc,emitAcc,hx,hy,hd]
      · by_cases hw : a=w
        · subst a
          have hd : decodeAnchor [x,y,z,w] w value=anchorInverse 3 value := by
            simpa using decodeAnchor_named x y z w proper 3 value
          simp [selectedAcc,emitAcc,hx,hy,hz,hd]
        · simp [selectedAcc,hx,hy,hz,hw]

end QuartetApprox.AnchorInputMachine
