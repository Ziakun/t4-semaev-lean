-- SPDX-License-Identifier: Apache-2.0
/-
Copyright (c) 2026 The EllipticCoverage authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section

namespace EllipticCoverage.M3HasseChebyshev

def affPts (p : ℕ) [NeZero p] (a b : ZMod p) : Finset (ZMod p × ZMod p) :=
  Finset.univ.filter (fun P => P.2 ^ 2 = P.1 ^ 3 + a * P.1 + b)

lemma affPts_card_le_sq (p : ℕ) [NeZero p] (a b : ZMod p) :
    (affPts p a b).card ≤ p * p := by
  calc
    (affPts p a b).card ≤ Fintype.card (ZMod p × ZMod p) := Finset.card_le_univ _
    _ = p * p := by simp [Fintype.card_prod, ZMod.card]

end EllipticCoverage.M3HasseChebyshev
