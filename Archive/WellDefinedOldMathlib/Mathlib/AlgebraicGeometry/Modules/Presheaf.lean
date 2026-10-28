import Mathlib.AlgebraicGeometry.Modules.Presheaf
import WellDefinedOldMathlib.Core
import WellDefinedOldMathlib.Mathlib.AlgebraicGeometry.Scheme

/-!
# Well-definedness tags for `Mathlib.AlgebraicGeometry.Modules.Presheaf`

Mirror of `Mathlib.AlgebraicGeometry.Modules.Presheaf` (see `Archive/scripts/mirror.py`). The imports
and the `--|` lines (a checklist of the declarations of
`Mathlib.AlgebraicGeometry.Modules.Presheaf`) are generated; everything else is edited by hand. A
tag goes below the checklist entry of its head.
-/

open WellDefined

--| abbrev AlgebraicGeometry.Scheme.ringCatSheaf.{u} (X : AlgebraicGeometry.Scheme) :
--|    TopCat.Sheaf RingCat ↑X.toPresheafedSpace
--|   The underlying sheaf of rings of a scheme.
-- total

--| abbrev AlgebraicGeometry.Scheme.PresheafOfModules.{u} (X : AlgebraicGeometry.Scheme) :
--|    Type (u + 1)
--|   The category of presheaves of modules over a scheme.
-- total

--| def AlgebraicGeometry.Scheme.Hom.toRingCatSheafHom.{u} {X Y : AlgebraicGeometry.Scheme}
--|    (f : X ⟶ Y) :
--|    Y.ringCatSheaf ⟶
--|      ((TopologicalSpace.Opens.map f.base).sheafPushforwardContinuous RingCat
--|            (Opens.grothendieckTopology ↥Y) (Opens.grothendieckTopology ↥X)).obj
--|        X.ringCatSheaf
--|   The morphism of sheaves of rings corresponding to a morphism of schemes.
-- total

/-! ## Tags of operations not declared in this module -/
