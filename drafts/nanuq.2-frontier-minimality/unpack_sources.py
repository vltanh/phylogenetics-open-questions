#!/usr/bin/env python3
"""Extract the unmodified PR source bundle into a new directory."""

import argparse
from pathlib import Path
import tarfile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path)
    destination = parser.parse_args().destination
    destination.mkdir(parents=True, exist_ok=False)
    bundle = Path(__file__).resolve().parent / "core_sources.tar.xz"
    with tarfile.open(bundle, "r:xz") as archive:
        archive.extractall(destination, filter="data")


if __name__ == "__main__":
    main()

