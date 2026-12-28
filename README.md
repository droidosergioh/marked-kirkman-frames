# Kirkman frames with a subdesign on half of each group

**Sergio Hernandez Lopez** · Preprint 1.0 · 28 December 2026 · [How to cite](CITATION.cff)

[Read the paper](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Lean project](formal) · [Independent proof checks](verification/README.md)

[Print the 48-person schedule](schedule/Schedule-48.pdf) · [Test the example](schedule/README.md) · [Inspect all 74 cases](logs/exceptions.csv)

The companion [Steiner subsystem paper](https://github.com/droidosergioh/kirkman-steiner-spectrum) uses some of these frames to classify the possible subsystem orders in Kirkman triple systems.

## Result

Let g be a positive integer and n ≥ 2. Split the points into n groups of 2g points, g of them marked in each group. Every triple must use three different groups. Every pair across groups occurs in exactly one triple. The triples split into classes, each partitioning the points outside one missing group. The marked points induce a 3-GDD, which means that no triple contains exactly two marks.

**Such a frame exists exactly when n ≥ 4, 6 divides g(n−1), and (g,n) differs from (2,4).** The theorem concerns existence of some such design for the parameters. It does not impose a resolution on the marked subdesign. One class per round and g classes missing each group give gn rounds in total.

[Dukes and Lamken](https://arxiv.org/abs/2110.07874) leave 6, 7 and 61 possible exceptions in Theorems 3.6, 3.8 and 3.9 of the preprint, respectively. All 74 are positive cases of the theorem. The [journal article](https://doi.org/10.1002/jcd.21844) appeared in 2022. These are counts of pairs on previously published lists, without a separate novelty claim for each pair.

## Check the data

Run these commands from the directory containing this file. The incidence and PDF checks use Python 3.10+ and a C++17 compiler. The PDF test additionally needs Poppler's `pdftotext` on PATH. No Python packages, network access or solver are required.

```sh
sha256sum -c SHA256SUMS
python3 -I -B -O exception.py
python3 -I -B -O read_pdf.py
python3 -I -B -O verify_all.py --exceptions
```

* `exception.py` independently exhausts all pairs of partial classes in the sole exceptional case. Exactly 16 partial assignments survive three holes, and none survive four.
* `read_pdf.py` decodes the rendered tables, without loading the input certificates. It checks the signed and colored tables and regenerates the 12 data-bearing Lean modules byte for byte. It passes the 37 expanded basis frames to both checkers. These realize 138,000 triples, 414,000 pairs and 103,500 marked pairs. The 40 partial classes in the two color tables are also checked.
* `verify_all.py` regenerates the Lean data from the text witnesses. It checks 163 construction inputs including all finite bases, and both checkers reject 77 damaged schedules. The `--exceptions` flag adds the 74 cases in the three published lists and compares the report to `logs/exceptions.csv`. These samples overlap. The published lists alone account for 13,615,944 triples, 40,847,832 pairs and 10,211,958 pairs among marked points.
* The Python checker visits every pair, including forbidden pairs. The C++ checker reads only g, n and the expanded CSV. It independently tests the holes, partitions, triples, marking and every pair multiplicity. The scripts use explicit errors that remain active with `python3 -O`.

The 37 original inputs are supplemented by short constructions in Sections 3 through 6. In particular, the four-group frame at g = 8 comes from two copies of the two-color table over the field of order four. The 35-group frame at g = 3 uses a five-part transversal design. The 39-group frame at g = 3 uses the nineteen-point master. The proof makes no claim that the input list has minimum size.

## Build and export a design

```sh
python3 -B -O build.py 2 7 34 58 67 --export examples
python3 -B -O build.py 10 4 --export examples
python3 -B -O build.py 6 4 10 18
python3 -B -O lists_dl.py > counts.csv
cmp counts.csv logs/exceptions.csv
c++ -O3 -std=c++17 -Wall -Wextra -Wpedantic verify.cpp -o verify
./verify 2 34 < examples/frame-2-34.csv
```

Give `build.py` one g and one or more values of n. The script constructs a design at any admissible parameters within available memory, and checks its incidences before reporting success. Expanding a design takes quadratic space. For all 74 expanded files add `--export DIRECTORY` to the `lists_dl.py` command. These uncompressed files are large. The automated test keeps only one at a time.

The four CSV columns are `class,x,y,z` with zero-based labels. Class c omits group floor(c/g). A point in group i has label 2gi+j for 0 ≤ j < 2g and is marked when j < g. Thus a CSV fixes all points, groups, marks and the entire resolution. A row is one unordered triple. Order within the file has no mathematical significance. Some constructions admit more than one choice of recursion. The proof and program need only give valid objects at the same parameters.

## Verify the proof for all parameters

Start with [`UniformReview.setSpectrum`](formal/Frames/Unordered.lean). It allows an arbitrary finite point set divided into the specified groups and an arbitrary choice of the marked half of each group. Classes and triples are unordered sets. The proof derives the number of classes missing each group in `missingCount`, and `formulations` proves equivalence with the indexed version.

The theorem `Frames.completeSpectrum` in [Spectrum.lean](formal/Frames/Spectrum.lean) is the central statement. Read it alongside `ExistsFrame` and `IsFrame` in [Exact.lean](formal/Frames/Exact.lean). A point has a Boolean status (false is marked), a group index and an index in that half. A class has a hole and an index within the g classes at that hole. Section 2 derives this class count for any resolution of the usual kind.

The release pins Lean 4.37.0 and mathlib revision `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`. It includes a Lake manifest and no compiled proof objects. With the pinned toolchain and Lake installed, obtain the dependencies if needed and run

```sh
cd formal
lake exe cache get
lake env python3 -B recheck.py --nanoda --fresh
```

The dependency download needs network and substantial disk space. Skip it when the mathlib cache is already installed. The script also works directly with Python in a configured `LEAN_PATH` environment. It compiles each local module in a temporary directory, treats warnings as errors and checks the reported axioms. The optional `--nanoda` flag expects `leanexport` and `nanoda_bin` on PATH. It sends the central declarations and their dependencies to a separate Rust implementation of type checking. The optional `--fresh` flag invokes `leanchecker --fresh -v Frames` to replay all imports. For a standard build use `lake build Frames` followed by `lake env lean Proofs.lean`.

The supplied record covers 50 local modules, 32 axiom reports, 10,819 declarations checked by Nanoda and a successful fresh replay. The only reported axioms are `propext`, `Classical.choice` and `Quot.sound`. All finite data in the proof are checked in Lean. No claim about the behavior of a search heuristic is needed. The PDF typesetting and the conversion from compact encodings to schedules have separate executable tests.

| Mathematical component | Files in formal/Frames |
|---|---|
| Exact coverage, true frames from one-sided coverage and counts | Plan, Exact |
| Necessary conditions and parity obstruction | Necessary, Balance, Patterns, FourLocal, Exception |
| Inflation, assembly, small masters | Inflate, Assembly, Master, Join, FourColumns, FiveColumns, Nineteen |
| Arithmetic and truncation | Grid, Truncate, Induction, Growth |
| Finite data and their kernel checks | Basis, OneBasis, Starters, Tabulation, Orbit, Develop, Seeds, Orbits, Fourteen, Fifteen, Eighteen, TwentyThree, Twos, Fours, ThirtyFour |
| Complete cases for g divisible by three | Small, Classification |
| The cases g = 1, 2 and 4 | Residues |
| Colored construction and final classification | Palette, Paint, PaintData, Spectrum |
| Unordered objects and prescribed marked halves | Unordered |

## Production and provenance

The manuscript can be built from `paper` by running `pdflatex -no-shell-escape -halt-on-error main.tex` three times. The 12 plain text tables are supplied. To regenerate them from the small witnesses, run `python3 -I -B -O print_tables.py` from this directory. The optional discovery programs have separate requirements in [SEARCH.md](SEARCH.md).

The companion preprint, [*The Steiner subsystem spectrum of Kirkman triple systems*](https://github.com/droidosergioh/kirkman-steiner-spectrum), shares the cases g = 1, 3 and the first three g = 6 ingredients, with common parts of the construction and formalization. The frame classification here includes the shared frame results. Its contributions include the binary obstruction and the color construction. The companion proves a different theorem about the possible orders of subsystems in complete resolutions. Neither argument invokes the other theorem. Keep the two `formal` folders and their Lean search paths separate, because their local module names overlap.

## Reproduce the paper

From the repository root, use a fresh output directory and pdfLaTeX with the TeX Live packages listed in [the source](paper/main.tex).

```sh
mkdir typeset
cd paper
for pass in 1 2 3
do
  pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode -output-directory=../typeset main.tex || exit 1
done
```

[Check the file hashes](SHA256SUMS) from the repository root with `sha256sum -c --quiet SHA256SUMS`. The [proof export guide](verification/README.md) explains how to replay the proof terms without a full source build.

## Disclosure

This paper was made with AI. The manuscript is a preprint. The computational checks are documented so that readers can evaluate the claims independently.

## Licenses

See [CC BY 4.0 for the manuscript](LICENSE-PAPER), [MIT for original software](LICENSE) and [third-party notices](THIRD-PARTY-NOTICES.md).
