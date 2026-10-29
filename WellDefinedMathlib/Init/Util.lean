module

public import Init.Util
import all Init.Util
public import WellDefined
public import WellDefinedMathlib.Init.Data.Int.Basic
public import WellDefinedMathlib.Init.Data.String.Bootstrap

/-!
# Well-definedness tags for `Init.Util`

Mirror of `Init.Util` (see `scripts/mirror.py`). The imports and the `--|` lines (a checklist of
the declarations of `Init.Util`) are generated; everything else is edited by hand. A tag goes below
the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| def dbgTrace.{u} {α : Type u} (s : String) (f : Unit → α) : α
-- skip: debugging and pointer primitives

--| def dbgTraceVal.{u} {α : Type u} [ToString α] (a : α) : α
-- skip: debugging and pointer primitives

--| def dbgTraceIfShared.{u} {α : Type u} (s : String) (a : α) : α
--|   Display the given message if `a` is shared, that is, RC(a) > 1
-- skip: debugging and pointer primitives

--| def dbgStackTrace.{u} {α : Type u} (f : Unit → α) : α
--|   Print stack trace to stderr before evaluating given closure. Currently supported on Linux
--|   only.
-- skip: debugging and pointer primitives

--| def dbgStackTraceIf.{u} {α : Type u} (cond : Bool) (f : Unit → α) : α
--|   Print stack trace to stderr before evaluating given closure if `cond` is true. Currently
--|   supported on Linux only.
-- skip: debugging and pointer primitives

--| def dbgSleep.{u} {α : Type u} (ms : UInt32) (f : Unit → α) : α
-- skip: debugging and pointer primitives

--| def mkPanicMessage (modName : String) (line col : Nat) (msg : String) : String
-- skip: panic messages

--| def panicWithPos.{u} {α : Sort u} [Inhabited α] (modName : String) (line col : Nat)
--|    (msg : String) : α
-- What `panic! msg` expands to. Always junk: the value is `default`.
declare_well_defined {α : Sort _} [Inhabited α] (modName : String) (line col : Nat)
    (msg : String) : (panicWithPos modName line col msg : α) if False

--| def mkPanicMessageWithDecl (modName declName : String) (line col : Nat) (msg : String) :
--|    String
-- skip: panic messages

--| def panicWithPosWithDecl.{u} {α : Sort u} [Inhabited α] (modName declName : String)
--|    (line col : Nat) (msg : String) : α
-- What `panic! msg` expands to inside a declaration. Always junk.
declare_well_defined {α : Sort _} [Inhabited α] (modName declName : String)
    (line col : Nat) (msg : String) :
    (panicWithPosWithDecl modName declName line col msg : α) if False

--| opaque ptrAddrUnsafe.{u} {α : Type u} (a : α) : USize
--|   Returns the address at which an object is allocated.
--|
--|   This function is unsafe because it can distinguish between definitionally equal values.
-- skip: debugging and pointer primitives

--| opaque isExclusiveUnsafe.{u} {α : Type u} (a : α) : Bool
--|   Returns `true` if `a` is an exclusive object.
--|
--|   An object is exclusive if it is single-threaded and its reference counter is 1. This function
--|   is unsafe because it can distinguish between definitionally equal values.
-- skip: debugging and pointer primitives

--| def withPtrAddrUnsafe.{u, v} {α : Type u} {β : Type v} (a : α) (k : USize → β)
--|    (h : ∀ (u₁ u₂ : USize), k u₁ = k u₂) : β
-- skip: debugging and pointer primitives

--| def ptrEq.{u_1} {α : Type u_1} (a b : α) : Bool
--|   Compares two objects for pointer equality.
--|
--|   Two objects are pointer-equal if, at runtime, they are allocated at exactly the same address.
--|   This function is unsafe because it can distinguish between definitionally equal values.
-- skip: debugging and pointer primitives

--| def ptrEqList.{u_1} {α : Type u_1} (as bs : List α) : Bool
--|   Compares two lists of objects for element-wise pointer equality. Returns `true` if both lists
--|   are the same length and the objects at the corresponding indices of each list are pointer-
--|   equal.
--|
--|   Two objects are pointer-equal if, at runtime, they are allocated at exactly the same address.
--|   This function is unsafe because it can distinguish between definitionally equal values.
-- skip: debugging and pointer primitives

--| def withPtrEqUnsafe.{u} {α : Type u} (a b : α) (k : Unit → Bool)
--|    (h : a = b → k () = true) : Bool
-- skip: debugging and pointer primitives

--| def withPtrEq.{u} {α : Type u} (a b : α) (k : Unit → Bool) (h : a = b → k () = true) :
--|    Bool
-- skip: debugging and pointer primitives

--| def withPtrEqDecEq.{u} {α : Type u} (a b : α) (k : Unit → Decidable (a = b)) :
--|    Decidable (a = b)
--|   `withPtrEq` for `DecidableEq`
-- skip: debugging and pointer primitives

--| def withPtrAddr.{u, v} {α : Type u} {β : Type v} (a : α) (k : USize → β)
--|    (h : ∀ (u₁ u₂ : USize), k u₁ = k u₂) : β
-- skip: debugging and pointer primitives

/-! ## Tags of operations not declared in this module -/
