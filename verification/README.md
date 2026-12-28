# Checking the proof terms

[Manuscript](../paper/main.pdf) · [Lean sources](../formal) · [Checked declarations](frames/roots.txt) · [Statements as read by Nanoda](reports/frames/nanoda_bin-frames.txt)

- **Frames.** `UniformReview.setSpectrum` gives the unordered version. `Frames.completeSpectrum` gives the equivalence for positive g and n ≥ 2. Each group has 2g points, g marked. No separate resolution on the marked subdesign is required.

The [clean source build](logs/build-frames.txt) covered 50 project modules and 32 selected axiom reports. The exported terms include 10,819 named declarations, counting dependencies. The allowed axioms are `propext`, `Quot.sound` and `Classical.choice`. The definitions and quantifiers determining the mathematical interpretation deserve separate review.

## Replay

Run the following from this directory. The inventory reads the compressed file with standard-library Python 3.10+ and checks its digest, format, names and axioms. The subsequent commands require [separately installed checkers](NOTICES.md) on PATH. Use a fresh directory for temporary files, with space for the uncompressed export and several GB of available memory.

```sh
python3 -IBO check.py frames --inventory-only
python3 -IBO check.py frames --checker nanoda_bin --control
python3 -IBO check.py frames --checker con-leche --control
```

The control changes the type of `UniformReview.setSpectrum` to `False` in a temporary copy. Success requires acceptance of the original stream followed by rejection of the altered one. A Rust panic in the negative-control report records the deliberate mismatch. Both con-leche and con-ron use verified mode with one worker.

[Nanoda, con-leche and con-ron](logs/frames.txt) all accepted the proof terms. Each rejected the altered control. The [raw reports](reports/frames) contain the checker outputs. Use `--checker con-ron` to run the optional third checker separately.

## Regenerate

After setting up the pinned Lean dependencies as described in the [main guide](../README.md), run these commands from this directory. The first builds the proof sources in temporary storage and needs Lean 4.37.0, leanexport and leanchecker. Choose an unused destination.

```sh
(cd ../formal && lake env python3 -B ../verification/src/regenerate.py frames ../verification/rebuilt.ndjson.xz --fresh)
python3 -IBO check.py frames --reexport rebuilt.ndjson.xz --control
```

The script compares the uncompressed bytes with the distributed export and runs a separate proof checker. Investigate serialization differences before claiming that two exports are byte-identical.
