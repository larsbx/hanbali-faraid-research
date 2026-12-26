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

/-! FAR-01: a conditional exact-only fragment. Guard states and policy selection
are parameters, never attestations. Amounts share an abstract integral unit. -/
structure Estate where
  gross : Int
  liabilities : Nat
  administration : Nat
  bequests : Nat
  title : GuardState
  deductions : GuardState

def net (e : Estate) : Int :=
  e.gross - (e.liabilities + e.administration + e.bequests : Nat)

structure Claim where
  heir : Nat
  ruleId : Nat
  clearance : GuardState
  weight : Nat

structure Proposal where
  estate : Estate
  claims : List Claim
  denominator : Nat

def ready (p : Proposal) : Bool :=
  decide (p.estate.title = .satisfied ∧ p.estate.deductions = .satisfied ∧
    0 < net p.estate ∧ (p.claims.map Claim.heir).Nodup ∧
    0 < p.denominator ∧ balance (p.claims.map Claim.weight) p.denominator = .exact ∧
    p.claims.all (fun c => decide (c.clearance = .satisfied ∧ 0 < c.ruleId ∧ 0 < c.weight)) = true)

/-- Each (identity, numerator) uses the same unmodified denominator. -/
def payouts (p : Proposal) : List (Nat × Nat) :=
  p.claims.map fun c => (c.heir, (net p.estate).toNat * c.weight)

def preview (p : Proposal) : Option (List (Nat × Nat) × Nat) :=
  if ready p then some (payouts p, p.denominator) else none

def selectedPreview (coverage : Coverage) (o : Outcome Proposal) :
    Option (List (Nat × Nat) × Nat) :=
  match coverage, o with
  | .certified, .selected p _ => preview p
  | _, _ => none

theorem preview_ready {p : Proposal} {r} (h : preview p = some r) :
    ready p = true := by
  by_cases hr : ready p = true
  · exact hr
  · simp [preview, hr] at h

theorem preview_inputs {p : Proposal} {r} (h : preview p = some r) :
    p.estate.title = .satisfied ∧ p.estate.deductions = .satisfied ∧
    0 < net p.estate ∧ (p.claims.map Claim.heir).Nodup ∧
    0 < p.denominator ∧ balance (p.claims.map Claim.weight) p.denominator = .exact := by
  have hr := preview_ready h
  unfold ready at hr
  obtain ⟨ht, hd, hn, hu, hp, hb, _⟩ := of_decide_eq_true hr
  exact ⟨ht, hd, hn, hu, hp, hb⟩

theorem preview_clearance {p : Proposal} {r} (h : preview p = some r)
    (c : Claim) (hc : c ∈ p.claims) :
    c.clearance = .satisfied ∧ 0 < c.ruleId ∧ 0 < c.weight := by
  have hr := preview_ready h
  unfold ready at hr
  obtain ⟨_, _, _, _, _, _, ha⟩ := of_decide_eq_true hr
  exact of_decide_eq_true ((List.all_eq_true.mp ha) c hc)

theorem scaled_sum (cs : List Claim) (n : Nat) :
    (cs.map (fun c => n * c.weight)).sum = n * (cs.map Claim.weight).sum := by
  induction cs with
  | nil => simp
  | cons c cs ih => simp [ih, Nat.mul_add]

theorem preview_conservation {p : Proposal} {r} (h : preview p = some r) :
    0 < r.2 ∧ (r.1.map Prod.fst) = p.claims.map Claim.heir ∧
    (r.1.map Prod.snd).sum = (net p.estate).toNat * r.2 := by
  obtain ⟨_, _, _, _, hd, hb⟩ := preview_inputs h
  have he : (p.claims.map Claim.weight).sum = p.denominator := by
    unfold balance at hb
    split at hb
    · contradiction
    · split at hb
      · assumption
      · contradiction
  have hr := preview_ready h
  unfold preview at h
  rw [ite_eq_left hr] at h
  have eq := Option.some.inj h
  clear h
  subst r
  refine ⟨hd, ?_, ?_⟩
  · simp only [payouts, List.map_map, Function.comp_def]
  · simp only [payouts, List.map_map, Function.comp_def]
    exact (scaled_sum p.claims (net p.estate).toNat).trans
      (congrArg (fun d => (net p.estate).toNat * d) he)

theorem no_competing_preview (coverage : Coverage) (xs : List (Candidate Proposal)) :
    selectedPreview coverage (.conflict xs) = none := by cases coverage <;> rfl

theorem no_unresolved_preview (coverage : Coverage) (xs : List (Candidate Proposal)) :
    selectedPreview coverage (.unresolved xs) = none := by cases coverage <;> rfl

theorem no_incomplete_preview (o : Outcome Proposal) :
    selectedPreview .incomplete o = none := by cases o <;> rfl

#print axioms preview_ready
#print axioms preview_inputs
#print axioms preview_clearance
#print axioms scaled_sum
#print axioms preview_conservation
#print axioms no_competing_preview
#print axioms no_unresolved_preview
#print axioms no_incomplete_preview

private def fixture : Proposal :=
  ⟨⟨13, 1, 2, 3, .satisfied, .satisfied⟩,
   [⟨1, 7, .satisfied, 1⟩, ⟨2, 8, .satisfied, 2⟩], 3⟩

#guard decide (selectedPreview .certified (.selected fixture []) = some ([(1, 7), (2, 14)], 3))
#guard decide (preview { fixture with estate := { fixture.estate with title := .unknown } } = none)
#guard decide (preview { fixture with estate := { fixture.estate with deductions := .blocked } } = none)
#guard decide (preview { fixture with claims := [⟨1, 7, .satisfied, 1⟩, ⟨1, 8, .satisfied, 2⟩] } = none)
#guard decide (preview { fixture with claims := [⟨1, 0, .satisfied, 3⟩] } = none)
#guard decide (preview { fixture with claims := [⟨1, 7, .blocked, 3⟩] } = none)
#guard decide (preview { fixture with claims := [⟨1, 7, .unknown, 3⟩] } = none)

end Hanbali.Faraid
