# Hanbali inheritance formalization

## First theorem: normalization conserves the allocated estate

Once a reviewed policy selects a nonzero list of nonnegative integral share weights, dividing each weight by their sum yields a conserved allocation. The starter Lean module models rational shares exactly as numerators over one positive common denominator.

`HanbaliFaraid.lean` proves conservation, rejects zero/empty totals, classifies under/exact/over-allocation against a supplied denominator, and refuses allocation from unresolved, conflicting, or incompletely covered evidence. Closed numerical examples exercise all three balance cases and zero controls. An arithmetic result is not an inheritance ruling.

## Source and dependency boundary

- Shared [Hanbali formal kernel](https://github.com/larsbx/hanbali-formal-kernel) supplies the evidence resolution and coverage types; the kernel imports the existing [Islamic Deontic Algebra](https://github.com/larsbx/usul-al-fiqh-deontic-circuits).
- Intake targets: *al-Burhāniyya* and *al-ʿAdhb al-Fāʾiḍ* (edition, passage, source hashes and reading review pending); also reconcile exact primary textual fixed-share evidence before admitting any doctrinal rule.
- The code currently uses synthetic weights, not source-attested inheritance examples.

## FAR-01 conditional preview

The proposed exact-only preview subtracts three aggregate deductions from signed
gross assets before checking strict positivity. Unresolved or disputed title or
deductions are encoded as unknown or blocked. Each proposed payee must have
a distinct identity, a positive rule identifier and weight, and satisfied clearance.
A blocked row rejects the entire proposal rather than redistributing its share.
An inexact denominator never triggers automatic normalization. Numerators are
natural numbers in input order; divide by the unchanged denominator, without rounding.

The kernel selection, coverage and guard values are **assumptions**. A nonzero ID
is not a verified source or rule. The synthetic selected example deliberately
has no supporting records. No real estate, source admission, rule priority,
residuary selection or rounding policy is implemented. Competing proposals
must be supplied as a conflict; detecting competition is still open.

Run `python3 estate_controls.py` after the build, then
`lake env lean -DwarningAsError=true EstateControls.lean`. The independent
Fraction oracle generates 120 finite comparisons, not proof receipts.

## Remaining proof and source obligations

1. Bind aggregate deductions and title guards to itemized evidence; establish admissibility and priority.
2. Enumerate a finite heir relation/carrier with evidence and define eligibility and blocking (ḥajb) as source-pinned rules, including share reduction versus exclusion.
3. Formalize the fixed-share table and partition hypotheses; prove disjointness or report conflicts rather than forcing a single case.
4. Separate over-allocation (ʿawl), under-allocation (including possible radd) and residual taʿṣīb; make eligibility and precedences explicit instead of normalizing all underfilled estates.
5. Prove exact arithmetic conservation and non-negativity for reviewed policy fragments; test adversarial duplicated heirs, zero estate, blockers, and competing residuaries.

The first result does **not** establish a total allocation function for all estates, a relied-upon school position, or an executable fatwa. Actual decisions require independent human review, verified facts and source admissibility.

## Verification

Lean 4.34.1. Run `lake build` from a checkout with access to the pinned shared dependency. The module reports theorem axiom footprints and type-checks its closed regression controls as part of the build. No custom axioms or admitted proof placeholders are intended.
