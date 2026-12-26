module
public import HeterotachyAlignment.Defs

@[expose] public noncomputable section
namespace HeterotachyAlignment

def profileA (s : ℝ) : ℝ :=
  if s = 0 then 1 else s / (Real.exp s - 1)

def profileB (s : ℝ) : ℝ :=
  if s = 0 then 1 / 19 else s / (19 * (1 - Real.exp (-s)))

def profileH (s : ℝ) : ℝ := profileB s / (profileA s + profileB s)

def profileFav (h e : ℝ) (fav i : Fin 20) : ℝ :=
  h + ((if i = fav then 1 else 0) - h) * e

def profileRow (h e f : ℝ) (fav i j : Fin 20) : ℝ :=
  if j = fav then profileFav h e fav i else
    (1 - profileFav h e fav i) / 19 +
      ((if i = j then 1 else 0) - (1 - (if i = fav then 1 else 0)) / 19) * f

def profileTransition (s t : ℝ) (fav i j : Fin 20) : ℝ :=
  profileRow (profileH s) (Real.exp (-(profileA s + profileB s) * t))
    (Real.exp (-(1 + profileB s) * t)) fav i j

def profileGenerator (s : ℝ) (fav i j : Fin 20) : ℝ :=
  if i = fav then
    if j = fav then -profileA s else profileA s / 19
  else if j = fav then profileB s else if j = i then -(18 / 19 + profileB s) else 1 / 19

end HeterotachyAlignment
