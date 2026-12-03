"""Compute the native (mismatches, spaces, gap runs) hull and its facets."""

import argparse
import json

from facets import from_sequences
from witness import vertex_word


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("marked_row")
    parser.add_argument("uniform_row")
    parser.add_argument("--witness",action="store_true")
    args = parser.parse_args()
    instance = from_sequences(args.marked_row,args.uniform_row)
    hull = instance.face_list()
    if args.witness:
        hull["witnesses"] = [vertex_word(instance,vertex) for vertex in hull["vertices"]]
    print(json.dumps(hull,indent=2))


if __name__ == "__main__":
    main()
