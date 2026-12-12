/- Compatibility shim for Mathlib 16edf57de79: `Ideal.localized'_eq_map` lives in
   `Mathlib.RingTheory.LocalProperties.Basic` at this pin, so this module only re-exports it. -/
module

public import Mathlib.RingTheory.LocalProperties.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 3

public section

-- `Ideal.localized'_eq_map` is in `Mathlib.RingTheory.LocalProperties.Basic` at our pin;
-- this module just makes sure it is imported.
