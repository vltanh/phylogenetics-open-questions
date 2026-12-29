module
public import BellmanCheck
@[expose] public section
namespace FiveLeaf.Bellman
def chkF (d v z w h u a b : ℤ) : Bool :=
  let t := 6*d+2*w-z
  let p := (z-w)*(6*d+w)
  let q := z-6*d-2*w
  let k := d*d*d*d*d
  let tt := t*t
  let hv := v*z*h
  let hv2 := hv*h
  let c0 := (u-a)*k-v*z*p*tt
  let c1 := (a-b)*k-hv*(q*tt+4*p*t)
  let c2 := -hv2*(-tt+4*q*t+4*p)
  let c3 := -hv2*h*(-4*t+4*q)
  let c4 := 4*hv2*h*h
  decide (0≤c0) && decide (0≤4*c0+c1) && decide (0≤6*c0+3*c1+c2) &&
    decide (0≤4*c0+3*c1+2*c2+c3) && decide (0≤c0+c1+c2+c3+c4)


theorem chkF_sound {d v z w h u a b : ℤ} (c : chkF d v z w h u a b=true) : fine d v z w h u a b := by
  simp only [chkF,Bool.and_eq_true,decide_eq_true_eq] at c
  unfold fine
  obtain ⟨⟨⟨⟨p0,p1⟩,p2⟩,p3⟩,p4⟩ := c
  constructor
  · nlinarith only [p0]
  constructor
  · nlinarith only [p1]
  constructor
  · nlinarith only [p2]
  constructor
  · nlinarith only [p3]
  · nlinarith only [p4]

def middle (n i h : ℕ) := min ((i+h)/2) (n-1)

def pairCheck (q : Data) (n i h j k : ℕ) : Bool :=
  let m := middle n i h
  let p := q.get m
  let next := q.get (m+1)
  let den := next.pos-p.pos
  let rise := next.ordinate-p.ordinate
  let test := fun (r : Point) => chkF q.d (q.v*den) r.pos (q.get j).pos
    ((q.get k).pos-(q.get j).pos)
    (p.ordinate*den+(r.pos-p.pos)*rise) ((q.get j).ordinate*den) ((q.get k).ordinate*den)
  decide (k ≤ i) && test (q.get i) && test (q.get h)

/-- Certificate evaluator for a rectangle of starting nodes [i,h] and destination edges [j,k).
The auxiliary result is the unconsumed part of a compact binary subdivision tree. -/
def checkBox (q : Data) (n : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool × ℕ
  | 0,_,_,_,_,bits => (false,bits)
  | depth+1,i,h,j,k,bits =>
    if h≤j then (true,bits) else if !bits.testBit 0 then (pairCheck q n i h j k,bits>>>1)
    else if k-j≤h-i && i<h then
      let m := (i+h)/2
      let a := checkBox q n depth i m j k (bits>>>1)
      if a.1 then checkBox q n depth (m+1) h j k a.2 else (false,a.2)
    else
      let m := (j+k)/2
      let a := checkBox q n depth i h j m (bits>>>1)
      if a.1 then checkBox q n depth i h m k a.2 else (false,a.2)

end FiveLeaf.Bellman
