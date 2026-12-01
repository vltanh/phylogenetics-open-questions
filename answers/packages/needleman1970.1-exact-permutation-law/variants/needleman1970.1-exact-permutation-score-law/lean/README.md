# Verification handoff

Uncompiled proof draft. Challenge and Solution have identical definitions and statements; Challenge has four intentional sorry placeholders, Solution has none. Commands (with pinned toolchain and compatible Comparator installed):

    lake exe cache get
    lake build
    lake env lean scripts/Audit.lean
    lake env lake comparator --config=palomar/NeedlemanLaw/comparator.json

Do not interpret the source as kernel-verified until checks succeed.
