#!/usr/bin/env python3
"""Keep the independent Palomar Challenge's definitions byte-for-byte aligned."""
from pathlib import Path
import argparse
root = Path(__file__).resolve().parent.parent
begin, end = '-- BEGIN SHARED DEFINITIONS\n', '-- END SHARED DEFINITIONS\n'
parser = argparse.ArgumentParser()
parser.add_argument('--check', action='store_true')
args = parser.parse_args()
def span(text):
    assert text.count(begin) == text.count(end) == 1
    return text.index(begin), text.index(end) + len(end)
src = (root/'EssentialMedian/Defs.lean').read_text()
target = root/'palomar/EssentialMedian/Challenge.lean'
dst = target.read_text()
a,b = span(src); c,d = span(dst)
if args.check:
    assert src[a:b] == dst[c:d], 'Challenge definitions differ from library'
    print('Challenge definitions match exactly.')
else:
    target.write_text(dst[:c] + src[a:b] + dst[d:])
