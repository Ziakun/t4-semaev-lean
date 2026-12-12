/- Compat for the TauCeti port (RamanujanPetersson): bridges between
   `v.valueGroup` (newer Mathlib spelling) and `(MonoidWithZeroHom.ofClass v).valueGroup`
   (spelling in Mathlib `16edf57de79`), for instance search. -/
module

public import Mathlib.RingTheory.Valuation.Discrete.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 3

@[expose] public section

namespace Valuation

variable {R Γ : Type*} [Ring R] [LinearOrderedCommGroupWithZero Γ] (v : Valuation R Γ)

instance instNontrivialValueGroupOfClass [Nontrivial v.valueGroup] :
    Nontrivial (MonoidWithZeroHom.valueGroup (MonoidWithZeroHom.ofClass v)) :=
  ‹Nontrivial v.valueGroup›

end Valuation
