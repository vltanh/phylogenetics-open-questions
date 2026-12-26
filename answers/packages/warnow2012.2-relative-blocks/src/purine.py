"""Encode unambiguous unaligned DNA as purine and pyrimidine signs."""

import sys

TRANS = str.maketrans('AGCTagct', '11001100')


def encode(lines):
    for line in lines:
        if line.startswith('>'):
            yield line
        else:
            bases = line.rstrip('\r\n')
            if any(a not in 'ACGTacgt' for a in bases):
                raise ValueError('expected unaligned A, C, G or T')
            yield bases.translate(TRANS) + '\n'


if __name__ == '__main__':
    sys.stdout.writelines(encode(sys.stdin))
