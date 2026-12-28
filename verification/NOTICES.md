# Proof terms and their sources

The [proof export](frames/declarations.ndjson.xz) uses lean4export format 3.1.0. It includes the dependencies of the selected roots and represents declarations from the project, Lean and mathlib in JSON. The license texts below preserve the terms and credits of the upstream software. See also the [mathematical sources](../paper/main.pdf) and [third-party notices](../THIRD-PARTY-NOTICES.md).

No external papers or checker executables are bundled.

## Software and dependency versions

* [Lean 4.37.0](https://github.com/leanprover/lean4/tree/8ace68f13a4e75a6379035dc8cb6366221ca8c1d) with leanexport. [License](licenses/Lean-LICENSE.txt) and [additional notices](licenses/Lean-LICENSES.txt).
* The [dependency manifest](lake-manifest.json) pins the revisions. Some build-time dependencies may have no declarations in an exported stream.
* The checkers and their sources are separate from this package. The [Lean build configuration](https://github.com/leanprover/lean4/blob/v4.37.0/src/CMakeLists.txt) specifies the checker revisions.

| Dependency | Pinned commit | File |
|---|---|---|
| [mathlib](https://github.com/leanprover-community/mathlib4/tree/b19a33db3379b26e9dd8e640ee93c4f0548fca0a) | `b19a33db3379b26e9dd8e640ee93c4f0548fca0a` | [License](licenses/mathlib-LICENSE.txt) |
| [plausible](https://github.com/leanprover-community/plausible/tree/a8bf4891aaf66ddc65658bd750547a9bf92d24e9) | `a8bf4891aaf66ddc65658bd750547a9bf92d24e9` | [License](licenses/plausible-LICENSE.txt) |
| [LeanSearchClient](https://github.com/leanprover-community/LeanSearchClient/tree/bb1df0f7eae8bd95584b37b5f6bd33c6440d2e3c) | `bb1df0f7eae8bd95584b37b5f6bd33c6440d2e3c` | [License](licenses/LeanSearchClient-LICENSE.txt) |
| [importGraph](https://github.com/leanprover-community/import-graph/tree/f0ec96a5dd1e6b3bc30b24b8d4a8654f44400fb4) | `f0ec96a5dd1e6b3bc30b24b8d4a8654f44400fb4` | [License](licenses/importGraph-LICENSE.txt) |
| [proofwidgets](https://github.com/leanprover-community/ProofWidgets4/tree/b73b2425e20b658d63cd5ae2ed30be6348834470) | `b73b2425e20b658d63cd5ae2ed30be6348834470` | [License](licenses/proofwidgets-LICENSE.txt) |
| [aesop](https://github.com/leanprover-community/aesop/tree/ca855b22e68cfea2e5c1c10cc7df40ed293e1cc2) | `ca855b22e68cfea2e5c1c10cc7df40ed293e1cc2` | [License](licenses/aesop-LICENSE.txt) |
| [Qq](https://github.com/leanprover-community/quote4/tree/18f91fdfbd847b5caa9f53cab0431d61a070bb7e) | `18f91fdfbd847b5caa9f53cab0431d61a070bb7e` | [License](licenses/Qq-LICENSE.txt) |
| [batteries](https://github.com/leanprover-community/batteries/tree/18769424d1fbdc9c879be31a1c59d2f3aa5622b1) | `18769424d1fbdc9c879be31a1c59d2f3aa5622b1` | [License](licenses/batteries-LICENSE.txt) |
| [Cli](https://github.com/leanprover/lean4-cli/tree/34f029c3662d55f9d83b8231c636030769aaa555) | `34f029c3662d55f9d83b8231c636030769aaa555` | [License](licenses/Cli-LICENSE.txt) |

## Checker provenance

| Checker | Source at the bundled revision |
|---|---|
| Rust Nanoda | [ammkrn/nanoda_lib](https://github.com/ammkrn/nanoda_lib/tree/8de7e0c4ed3052745a7f8725164efd9e76d84c56) |
| con-leche | [leanprover/con-leche](https://github.com/leanprover/con-leche/tree/b39985264357084714510fb740b6bb1bd41d1e67) |
| con-ron | [leanprover/con-ron](https://github.com/leanprover/con-ron/tree/45af676e734c2abdf6d3178f86bdf945b701b963) |

The following SHA-256 values record the binaries used on x86-64 Linux. A locally
built binary or one for a different platform may have a different fingerprint.

```text
d42bdbe506509e88ecadfef183c0df6f55ddb4dd0c7a9933cb224000c0688490 lean
437c52be453b0bd769f2c9f852f4a8f1668888a8e7c50b063722e534c5993dd0 leanchecker
4f5226680a15811444273975284fcb78cf7f8e6af7afa6312ab41a5b945b8542 leanexport
ef7244959fe53aa85dfab5ce08ae0d53c3830f24258871620c8c10957287d5de con-ron
4f427da707e247bb9fc63e67ec92fdde3dd73a172d3945af84bec56485324f06 con-leche
5c34d6124b19dfd23c7d0377b520893cf8adec5c23fa0c809dde9e38eb201ffe nanoda_bin
```
