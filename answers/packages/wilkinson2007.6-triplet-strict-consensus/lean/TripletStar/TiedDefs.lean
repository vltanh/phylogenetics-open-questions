module

public import TripletStar.FiveDefs

@[expose] public section
namespace TripletStar

def tieA : Tree := .fork (.fork (.leaf 0) (.leaf 1)) (.fork (.leaf 2) (.fork (.leaf 3) (.leaf 4)))
def tieB : Tree := .fork (.fork (.fork (.fork (.leaf 0) (.leaf 1)) (.leaf 4)) (.leaf 2)) (.leaf 3)
def tieC : Tree := .fork (.fork (.fork (.leaf 0) (.leaf 3)) (.leaf 4)) (.fork (.leaf 1) (.leaf 2))
def tieW : Tree := .fork (.fork (.fork (.leaf 0) (.leaf 1)) (.fork (.leaf 3) (.leaf 4))) (.leaf 2)

end TripletStar
