import re

from math import exp
from pathlib import Path
from random import Random

rng = Random(1064)
alphabet = 'ACGT'


def change(state, length):
    p = exp(-4 * length / 3)
    return state if rng.random() < p else rng.choice(alphabet)


def build_rows(taxa, length):
    depth = taxa.bit_length() - 1
    leaves = [list() for _ in range(taxa)]
    for site in range(length):
        states = [rng.choice(alphabet)]
        for level in range(depth):
            states = [change(states[i // 2], 0.35 if level == depth - 1
                             and i % 2 == site % 2 else 0.055)
                      for i in range(2 * len(states))]
        for row, state in zip(leaves, states):
            row.append(state)
    return ''.join(f'>T{index+1}\n' + ''.join(row) + '\n' for index, row in enumerate(leaves))


for taxa, sites in ((8, 800), (32, 8000)):
    Path(f'toy-{taxa}.fasta').write_text(build_rows(taxa, sites))


# Both programs receive the same named, unrooted topology under fixed-tree fits.
for taxa in (8, 32):
    source = Path(f'toy-{taxa}.fasta').read_text().splitlines()
    rows = [(name[1:], bases) for name, bases in zip(source[::2], source[1::2])]
    Path(f'toy-{taxa}.phy').write_text(f'{taxa} {len(rows[0][1])}\n' +
                                       ''.join(f'{name:<10} {bases}\n' for name, bases in rows))
    leaves = [f'T{index + 1}' for index in range(taxa)]
    while len(leaves) > 4:
        leaves = [f'({left},{right})' for left, right in zip(leaves[::2], leaves[1::2])]
    a, b, c, d = leaves
    tree = f'({a},{b},({c},{d}));'
    Path(f'toy-{taxa}.nwk').write_text(tree + '\n')
    with_lengths = re.sub(r'T(\d+)', lambda m: f'T{m[1]}:[0.05,0.28]' if int(m[1]) % 2
                          else f'T{m[1]}:[0.28,0.05]', tree)
    with_lengths = with_lengths[:-2].replace(')', '):[0.055,0.055]') + ');\n'
    Path(f'toy-{taxa}-splitstart.nwk').write_text(with_lengths)
