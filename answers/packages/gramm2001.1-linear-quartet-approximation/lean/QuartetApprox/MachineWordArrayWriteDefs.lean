module
public import QuartetApprox.MachineWordArrayRead
@[expose] public section
namespace QuartetApprox

inductive WordArrayWriteState where
  | check
  | copyRead
  | copyBit
  | copyPrefix (b : Bool)
  | copyEmit (b : Bool)
  | copyDelimiter
  | skipRead
  | skipBit
  | replacementRead
  | replacementPrefix (b : Bool)
  | replacementEmit (b : Bool)
  | replacementDelimiter
  | copyRest
  | copyRestEmit (b : Bool)
  | reverse
  | reverseEmit (b : Bool)
  | halt
  deriving DecidableEq,Fintype

namespace WordArrayWrite
open WordProgram

/-- Replace an encoded array word using a unary index. Registers0,1,2,3
are array/index/new word/reversed output. Only actual bit pops/pushes are
used, and all three private registers are cleared on successful return. -/
def program : WordProgram 3 WordArrayWriteState where
  start := .check
  code q := match q with
    | .check => .pop 1 .skipRead .copyRead .copyRead
    | .copyRead => .pop 0 .halt .copyDelimiter .copyBit
    | .copyBit => .pop 0 .halt (.copyPrefix false) (.copyPrefix true)
    | .copyPrefix b => .push 3 true (.copyEmit b)
    | .copyEmit b => .push 3 b .copyRead
    | .copyDelimiter => .push 3 false .check
    | .skipRead => .pop 0 .halt .replacementRead .skipBit
    | .skipBit => .pop 0 .halt .skipRead .skipRead
    | .replacementRead => .pop 2 .replacementDelimiter (.replacementPrefix false) (.replacementPrefix true)
    | .replacementPrefix b => .push 3 true (.replacementEmit b)
    | .replacementEmit b => .push 3 b .replacementRead
    | .replacementDelimiter => .push 3 false .copyRest
    | .copyRest => .pop 0 .reverse (.copyRestEmit false) (.copyRestEmit true)
    | .copyRestEmit b => .push 3 b .copyRest
    | .reverse => .pop 3 .halt (.reverseEmit false) (.reverseEmit true)
    | .reverseEmit b => .push 0 b .reverse
    | .halt => .halt

end WordArrayWrite
end QuartetApprox
