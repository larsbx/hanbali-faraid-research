import HanbaliFormalKernel

namespace Hanbali.Faraid

/-- Exact allocation over a common denominator, after a reviewed allocation policy
    has supplied integral weights. This is arithmetic, not a rule for selecting heirs. -/
structure Allocation where
  numerators : List Nat
  denominator : Nat
  positive : 0 < denominator
  conserved : numerators.sum = denominator

/-- Partial on zero total, including the empty and all-zero cases. -/
def normalize (weights : List Nat) : Option Allocation :=
  if h : 0 < weights.sum then
    some ⟨weights, weights.sum, h, rfl⟩
  else none

theorem normalize_conserves (w : List Nat) (a : Allocation)
    (_ : normalize w = some a) : a.numerators.sum = a.denominator :=
  a.conserved

theorem zero_is_unallocated (w : List Nat) (h : w.sum = 0) :
    normalize w = none := by
  simp [normalize, h]

/-- Attach allocation to a selected proposal in a certified finite policy.
    Resolution and coverage are upstream inputs, not claims about legal doctrine. -/
def normalizeSelected (coverage : Coverage) : Outcome (List Nat) → Option Allocation
  | .selected weights _ =>
    match coverage with
    | .certified => normalize weights
    | .incomplete => none
  | _ => none

theorem unresolved_not_allocated (coverage : Coverage) (xs : List (Candidate (List Nat))) :
    normalizeSelected coverage (.unresolved xs) = none := rfl

theorem conflict_not_allocated (coverage : Coverage) (xs : List (Candidate (List Nat))) :
    normalizeSelected coverage (.conflict xs) = none := rfl

theorem incomplete_not_allocated (o : Outcome (List Nat)) :
    normalizeSelected .incomplete o = none := by cases o <;> rfl

/-- Compare assigned integer units against the proposed common denominator.
    Neither the arithmetic comparison nor normalization adjudicates awl/radd. -/
inductive Balance where
  | under | exact | over
  deriving DecidableEq, Repr

def balance (units : List Nat) (denominator : Nat) : Balance :=
  if units.sum < denominator then .under
  else if units.sum = denominator then .exact
  else .over

/-- Independent finite controls for the executable arithmetic. -/
example : balance [3, 4, 2] 8 = .over := by decide
example : balance [2, 1] 6 = .under := by decide
example : balance [2, 3, 1] 6 = .exact := by decide
example : (normalize [3, 4, 2]).map (·.denominator) = some 9 := by decide
example : (normalize [3, 4, 2]).map (·.numerators) = some [3, 4, 2] := by decide
example : (normalize [0, 0]).isNone = true := by decide
example : (normalize []).isNone = true := by decide

#print axioms normalize_conserves
#print axioms unresolved_not_allocated
#print axioms conflict_not_allocated
#print axioms incomplete_not_allocated
#print axioms zero_is_unallocated

end Hanbali.Faraid
