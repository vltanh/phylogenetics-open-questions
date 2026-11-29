#!/usr/bin/env python3
"""Check the Challenge contains the exact independently copied library definitions."""
from pathlib import Path
import sys
root=Path(__file__).resolve().parents[1]
source=(root/'F81Alignment/Defs.lean').read_text()
challenge=(root/'palomar/F81Alignment/Challenge.lean').read_text()
actual=challenge.split('\n-- END SHARED DEFINITIONS\n',1)[0]
if actual != source:
 print('Challenge definitions do not match Defs.lean',file=sys.stderr)
 sys.exit(1)
print('Challenge definitions match Defs.lean exactly')
