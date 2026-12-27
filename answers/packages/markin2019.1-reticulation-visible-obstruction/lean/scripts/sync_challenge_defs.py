#!/usr/bin/env python3
"""Copy/check the exact canonical pure definitions in the standalone Challenge."""
from pathlib import Path
import argparse
R=Path(__file__).resolve().parents[1]
DEST = R / 'palomar/VisibleObstruction'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    for module in ('Defs', 'OrchardDefs'):
        content = (R / 'VisibleObstruction' / (module + '.lean')).read_text()
        content = content.replace('public import VisibleObstruction.Defs\n',
                                  'public import VisibleObstruction.StatementDefs\n')
        imports = [line for line in content.splitlines() if line.startswith(('import ', 'public import '))]
        expected = 'Mathlib' if module == 'Defs' else 'VisibleObstruction.StatementDefs'
        assert imports == ['public import ' + expected]
        target = DEST / ('Statement' + module + '.lean')
        if args.check:
            assert target.read_text() == content, target
        else:
            target.write_text(content)
    assert 'public import VisibleObstruction.StatementOrchardDefs\n' in (DEST / 'Challenge.lean').read_text()


if __name__ == '__main__':
    main()
