#!/usr/bin/env python3
"""Check the Challenge contains the exact independently copied library definitions."""
from pathlib import Path
import sys
root=Path(__file__).resolve().parents[1]
source=(root/'F81Alignment/Defs.lean').read_text()
challenge=(root/'palomar/F81Alignment/Challenge.lean').read_text()
actual=challenge.split('\n-- END SHARED DEFINITIONS\n',1)[0]
actual=actual.replace('public import F81Alignment.GTRDefinitions\n', '', 1)
if actual != source:
 print('Challenge definitions do not match Defs.lean',file=sys.stderr)
 sys.exit(1)
print('Challenge definitions match Defs.lean exactly')

from sync_gtr_challenge_defs import expected_text
if (root/'palomar/F81Alignment/GTRDefinitions.lean').read_text() != expected_text():
 print('GTR Challenge primitive definitions differ from the library', file=sys.stderr)
 sys.exit(1)
print('GTR Challenge primitive definitions match the library exactly')
