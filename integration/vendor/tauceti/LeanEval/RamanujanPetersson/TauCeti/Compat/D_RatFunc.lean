/- Vendored from TauCetiProject/TauCeti
   (https://github.com/TauCetiProject/TauCeti), commit f0db0fdb27211d37c49fc67c79c7c23115698d2f, Apache-2.0 license
   (see TauCeti/LICENSE). Authors: The Tau Ceti contributors. Modifications: adapted to
   Mathlib 16edf57de79 / Lean v4.34.0-rc2. -/
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.RatFunc.Valuation

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 3

/-! Compat lemmas (group d): present in newer Mathlib, missing at our pin. -/

@[expose] public section

namespace RatFunc

variable (F : Type*) [Field F] [DecidableEq (RatFunc F)]

theorem inftyValuation_of_ne_zero {x : RatFunc F} (hx : x ≠ 0) :
    inftyValuationDef F x = WithZero.exp x.intDegree :=
  inftyValuation_of_nonzero F hx

end RatFunc
