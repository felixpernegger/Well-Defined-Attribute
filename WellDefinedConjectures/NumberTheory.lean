import WellDefinedConjectures.NumberTheory.Erdos
import WellDefinedConjectures.NumberTheory.OEIS
import WellDefinedConjectures.NumberTheory.Wikipedia
import WellDefinedConjectures.NumberTheory.Green

/-!
# Open conjectures in number theory

50 open research conjectures in elementary number theory (AMS 11), taken from the
[formal-conjectures](https://github.com/google-deepmind/formal-conjectures) repository
(commit `2424bb4`), for testing the `well_defined` machinery. The conjectures are split by source into
`WellDefinedConjectures/NumberTheory/{Erdos,OEIS,Wikipedia,Green}.lean`, each conjecture in its
own section followed by `#well_defined_obligations`; this file only imports them.

Copyright 2025 The Formal Conjectures Authors, licensed under the Apache License, Version 2.0
(https://www.apache.org/licenses/LICENSE-2.0). Changes made here: each main open conjecture
`theorem foo (xs) : P := by sorry` is stated as `def foo : Prop := ∀ xs, P`, the wrapper
`answer(sorry) ↔ _` of yes/no questions is removed, the metadata attributes (`category`, `AMS`)
are removed, and only the file's definitions are kept (other theorems and lemmas are dropped).
-/
