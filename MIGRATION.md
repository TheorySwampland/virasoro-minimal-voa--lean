# Migration

On 2026-12-19 the research repositories moved from the GitHub organization `ACACIA0047` to [TheorySwampland](https://github.com/TheorySwampland). Names and commits are unchanged.

Files pinned by recorded hashes, patches and raw records in this repository keep the old addresses. For a repository that TheorySwampland now holds, read `https://github.com/ACACIA0047/<name>` in them as `https://github.com/TheorySwampland/<name>`.

## Link

Files whose SHA-256 or Git blob hash is recorded elsewhere keep their original bytes, so some of their relative links no longer open:

* Copies under `input/` keep the links of their originals. Read such a link from the folder of the original, which the `README.md` or the manifest of that input names.

## Constructive QFT

On 2026-12-29 the private repository `ACACIA0047/constructive-qft-comparator` became `ACACIA0047/constructive-qft--comparator`. In the research workspace, read `Lean/constructive-qft-comparator` as `constructive-qft--comparator` at the workspace root.

The archived Atlas input keeps the original `lakefile.toml` and `lake-manifest.json` under `input/comparator/`. Use the new address with the exact revision and subdirectory recorded there. The Lake package name remains `constructive_qft_comparator`.
