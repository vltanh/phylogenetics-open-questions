"""Independent checks for directed raw deletion."""

import parity
import raw_decks

if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python with assertions enabled.")
    raw_decks.main()
    parity.main()
