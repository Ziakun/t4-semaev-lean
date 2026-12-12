# Formal verification of the valuation bound and the factorial theorem

The main compilation unit is [T4Complete.lean](T4Complete.lean). The full
statements can be inspected with [T4Audit.lean](T4Audit.lean). The audit
prints the definitions of the counted lifts and the Lambert order, checks
three theorem types, and requests the axiom dependencies of 20 declarations.

| Declaration | Statement |
| --- | --- |
| `T4.Geometric.semaev_V2` | For a good prime, at least three abscissas and a nonzero Semaev value, the number of actual ordered zero-sum lifts is at most twice the valuation. Expand `T4.Weighted.V2` and `T4.Weighted.zeroLifts`. |
| `T4.Final.theorem_factorial_unconditional_good_primes4` | A common density-one set of good primes works for the factorial criterion with base four and for the order one lower on the same interval. |
| `T4.Final.theorem_lambert4_unconditional` | The explicit Lambert order has the stated asymptotics and uniqueness. The base-sixteen test at that order eventually fails for every diverging reserve. |

The scope of the formal claim is given by these declarations. Numerical
examples, historical comparisons, and further paper deductions outside
these statements must be checked separately. The factor two in the local
bound and the base four in the sufficient condition are different quantities.

## Reproduce on Linux x86-64

Use Python 3.11 or newer, curl, GNU tar, zstd and a standard Linux build
environment. The full run requires network access to the Lean release,
GitHub source archives and the Mathlib cache. Allow ample disk space
for an unpacked Lean distribution, Mathlib and compiled dependencies.
The extracted environment can exceed 12 GiB. The archive contains source
code only. Run the following commands from this directory.

```sh
python3 reproduce.py --check-only
python3 reproduce.py ../t4-build --jobs 1
```

Choose an unused output directory. The first command checks the local
inventory offline, including all 823 prerequisite files. The second command
performs the following steps.

1. Verify the local source hashes. Extract the pinned Mathlib archive and
   the eight package archives in its manifest. Verify the SHA-256 of each
   archive before extraction. Extract the official Lean 4.35.0 release.
2. Read the local Lake path manifest, build the cache client and obtain the
   official Mathlib cache. The version pins are in [versions.json](versions.json).
3. Build the source dependencies of the main file using Lake. This is the
   expensive step. Follow its progress in `../t4-build/prerequisites.log`.
   The default of one Lean thread limits memory use. More threads are
   available via `--jobs`.
4. Run [verify.py](verify.py) to compile the main file and audit from
   source with `autoImplicit=false`, `warningAsError=true` and
   `maxRecDepth=4000`. Check the reported axiom lists and run
   `leanchecker --verbose T4Complete` to replay the new declarations
   against the imported environment.

The final command should print `PASS 20 axiom checks`. Inspect
`../t4-build/verification/receipt.json` for the exit codes and source
digests. Read `T4Audit.log` in that directory for the expanded definitions,
theorem signatures and axiom lists. The permitted axiom set consists of
`propext`, `Classical.choice` and `Quot.sound`. A successful audit concerns
the checked Lean statements. Interpreting their correspondence with the
paper remains a mathematical review task.

## Additional modes

To validate only the dependency sources, use a different output directory.
A directory supplied with `--downloads` may contain the archives named in
[versions.json](versions.json). Missing archives are fetched on demand.
This mode skips Lean installation, compilation and kernel checking.

```sh
python3 reproduce.py ../t4-sources --sources-only --downloads ../downloads
```

To repeat just the last stage after a successful prerequisite build, point
`--base` at a directory containing `runtime/mathlib4`,
`runtime/lean-4.35.0-linux` and `integration` with its Lake build outputs.

```sh
python3 reproduce.py ../t4-repeat --base ../t4-build --jobs 2
```

This mode verifies that the required source files match the supplied
inventory and assumes the existing prerequisite binaries correspond to
them. Its logs and receipt go directly into `../t4-repeat`. Neither mode
rebuilds the Lean compiler or every Mathlib module from source.

## Attribution and configuration

[NOTICE](NOTICE) lists the four source repositories, revisions, adaptations
and license files. [sources.tsv](provenance/sources.tsv) maps each imported
project module to its upstream file or to a local re-export. The two
compatibility patches are already reflected in the sources. The archived
configuration uses a local path manifest. No `lake update` is needed.
Mathlib is pinned at `56a005855ea17e0b0958f73ec801ae140b0a1679`.

The older base-sixteen names within the combined file identify intermediate
estimates. All required proofs beyond the imported project modules are
included in the main compilation unit. The source tree requires no separate
base-sixteen proof archive.
