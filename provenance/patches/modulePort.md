# Lean module port

The reference for the port is the immutable `t4-source-v1` source snapshot.
`provenance/sources.tsv` gives the original vendored source paths and original
snapshot hashes. The Git diff from the tag shows every port change to those
sources and to the build configuration. The compatibility patches in this
directory predate the port.

## Project modules

The single `T4Complete.lean` compilation unit is now an import entry point.
The section bodies keep their source credits and original declaration names.
`T4/WeightedFibres.lean` is the one implementation of the formal zero-lift
count and its bound predicate. `T4/LocalValuation.lean` proves that bound.
The input enters `T4/Factorial.lean` through `T4/WeightedIncidence.lean`.
The Lambert specialization uses the same factorial theorem.

| Original sections | New modules |
| --- | --- |
| SharpFactorialTail, WeightedTransfer | `T4.FactorialTails` |
| SharpFactorialAsymptotics | `T4.IntervalEndpoints` |
| BaseFourTail, FourMean | `T4.BaseFourMean` |
| FourBadFraction, FourPartial, FourCapstone | `T4.DyadicCollisions`, `T4.CollisionDensity`, `T4.FactorialAssembly` |
| WeightedFibres, WeightedSplitting, WeightedIncidence | `T4.WeightedFibres`, `T4.WeightedCollisionCounts`, `T4.WeightedIncidence` |
| LocalReduction, PadicReduction, AffineExistence, GoodReduction | `T4.Reduction` |
| SignedSeparation, LiftChoice | `T4.SignedSeparation`, `T4.LiftChoice` |
| SignFibres, ConcreteSigns | `T4.SignFibres` |
| OrbitNorm, ConjPoint, ConjugateLifts | `T4.ConjugateLifts` |
| ValuationAlgebra, RootMultiplicityBridge, PadicRootBound | `T4.PadicRootBound` |
| SnSlice, EllipticV2, FourFinal | `T4.LocalValuation`, `T4.Factorial` |
| SharpLambertThreshold4 | `T4.LambertOrder` |
| SharpLambertOld16For4, FastLambertReserve4, Lambert4NumericalFinal | `T4.LambertComparison` |
| LambertFour | `T4.Lambert` |

The 196 legacy prerequisite files use module headers and public imports for
their existing transitive interfaces. Their public definitions are exposed
where downstream proofs need unfolding. The local Semaev proofs use the public
`Polynomial.coeff_add` lemma in two places, and the bound
`k_succ_le_of_le_sub_three` is public because it appears in an exported type.
`T4.Orbit.exists_conjPoint` is public because the exported conjugation map
uses it. The two prerequisite compatibility exceptions for upstream warnings
in the original Lake configuration are retained.

Direct imports supply lemmas that were previously visible through legacy
transitive imports. Where Tau Ceti's coordinate definitions are hidden,
proofs use the public coordinate evaluation lemmas. Definitions exposed for
the port include those used in exported statement types. The larger
project-owned files group the related factorial estimates and the individual
dyadic or factorial assembly arguments. Vendored files keep their upstream
boundaries and copyright notices.

The statement file intentionally defines its mathematical terms in an
independent environment. `Challenge` and `Solution` share declaration names
and are separate compiler targets. The solution uses the definitions imported
from the proof instead of importing the statement file. The Comparator
configuration checks the theorem statements and the listed definition types.
The separate Lean audit proves equality of the definitions, using the public
recursion equations for `Sn` and definitional equality for the other entries.
