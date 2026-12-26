#!/usr/bin/env python3
"""Synchronize literal standalone definitions; never run Lean."""
from pathlib import Path
import argparse

lean = Path(__file__).resolve().parents[1]
challenge = lean / 'palomar/QuadraticConsensus/Challenge.lean'
begin = '-- BEGIN SHARED DEFINITIONS\n'
end = '\n-- END SHARED DEFINITIONS'


def shared_definitions():
    defs = (lean / 'QuadraticConsensus/Defs.lean').read_text()
    body = defs.split('namespace QuadraticConsensus', 1)[1].rsplit('end QuadraticConsensus', 1)[0]
    costs = (lean / 'QuadraticConsensus/Complexity.lean').read_text()
    cost_body = costs.split('namespace QuadraticConsensus', 1)[1].split('theorem pointer_writes_bound', 1)[0]
    return ('namespace QuadraticConsensus' + body + 'end QuadraticConsensus\n\n'
        + 'namespace QuadraticConsensus' + cost_body + '\nend QuadraticConsensus')


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    text = challenge.read_text()
    before, rest = text.split(begin, 1)
    old, after = rest.split(end, 1)
    desired = shared_definitions()
    if args.check:
        assert old == desired, 'Challenge definitions differ from the substantive library'
        print('Shared definitions match exactly; no Lean compilation run.')
    else:
        challenge.write_text(before + begin + desired + end + after)
