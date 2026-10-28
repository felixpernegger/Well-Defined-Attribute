# Questionable tags

Tags in `Archive/WellDefinedOldMathlib/` where reasonable people could disagree, collected in one
place so they can be revisited together. The review rule is restrictive: if the docstring does not
say how an edge case is defined, or states a convention instead of a meaning, the edge case is
tagged as junk. Each entry here records one such judgement call.

One file per mirrored library:

| File | Tags in |
|---|---|
| `Core.md` | `Archive/WellDefinedOldMathlib/Init/`, `Archive/WellDefinedOldMathlib/Std/`, `Core.lean` |
| `Mathlib.md` | `Archive/WellDefinedOldMathlib/Mathlib/` |
| `FormalConjecturesForMathlib.md` | `Archive/WellDefinedOldMathlib/FormalConjecturesForMathlib/` |

`Overtagging.md` is separate: false alarms seen in probes and benchmarks (wrong conditions, noisy
conventions, discharger gaps), to revisit across all libraries.

## Rule

A questionable tag gets a comment in its mirror module that starts with `-- Questionable:`, and
an entry in the file of its library. `python3 Archive/scripts/mirror.py check` reports every
`-- Questionable` comment whose declaration (in backticks) has no entry. Comments outside a
checklist entry need an entry that names the mirror file. Older comments that predate this folder
say "questionable" or "restrictive choice" elsewhere in the text. They are listed here too, but
`check` does not enforce them.

## Entry format

```
- `Decl.name` ([mirror module](../WellDefinedOldMathlib/…/M.lean)): the condition chosen. Why it
  is questionable. The alternative, if it is dropped.
```

Group entries by kind of doubt where that helps, for example "stated convention" or "extra
hypothesis".
