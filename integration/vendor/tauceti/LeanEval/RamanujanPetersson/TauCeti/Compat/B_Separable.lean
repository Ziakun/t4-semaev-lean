/- Compat for the TauCeti port (RamanujanPetersson): copied from newer Mathlib
   `Mathlib/RingTheory/LocalRing/ResidueField/Separable.lean` (Apache-2.0, Copyright (c) 2026
   Xavier Roblot), missing at pin 16edf57de79. -/
module

public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.RamificationInertia.Ramification
public import Mathlib.RingTheory.LocalRing.ResidueField.Instances
public import Mathlib.RingTheory.LocalRing.ResidueField.Separable

import Mathlib.RingTheory.Ideal.GoingUp

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 3

/-!
# Separable residue field extensions

For a prime `p` of `A`, we introduce a predicate stating that the residue field extensions
`κ(q)/κ(p)` are separable for every prime `q` of `B` lying over `p`. It holds automatically when
`κ(p)` is finite, and so at any nonzero prime of a ring with finite quotients.

## Main definitions

* `Algebra.HasSeparableResidueFieldsAt A B p`: the residue field extension `κ(q)/κ(p)` is
  separable for every prime `q` of `B` lying over `p`.

## Main results

* an instance deducing `Algebra.HasSeparableResidueFieldsAt` when the residue field `κ(p)` is
  perfect;
* `Algebra.HasSeparableResidueFieldsAt.isSeparable_quotient`: at a maximal prime, the predicate
  also gives the separability of the extensions of quotient rings;
* `Algebra.HasSeparableResidueFieldsAt.tower_top` and
  `Algebra.HasSeparableResidueFieldsAt.tower_bot`: the predicate passes to an intermediate ring.

## Implementation notes

The condition is on the residue fields rather than on the quotient rings `(B ⧸ q)/(A ⧸ p)` so that
it makes sense at any prime: the quotients are fields only at maximal primes.

The algebra structure on `κ(q)` over `κ(p)` in the predicate is the one induced by the algebra
structure on `Localization.AtPrime q` over `Localization.AtPrime p` given by
`Localization.AtPrime.algebraOfLiesOver`. Any other structure making `Localization.AtPrime q` an
algebra over `Localization.AtPrime p` in a compatible way with the action of `A` is equal to that
one, see `Localization.AtPrime.algebraMap_eq`.
-/

@[expose] public section

open Ideal

namespace Ideal

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

theorem ramificationIdx_eq_one_iff_of_hasSeparableResidueFieldsAt (q : Ideal S) [q.IsPrime]
    [Algebra.EssFiniteType R S] [Algebra.HasSeparableResidueFieldsAt R S (q.under R)] :
    q.ramificationIdx R = 1 ↔ Algebra.IsUnramifiedAt R q :=
  Ideal.ramificationIdx_eq_one_iff

end Ideal
