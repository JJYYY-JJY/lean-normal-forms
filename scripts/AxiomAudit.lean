/-
Copyright (c) 2026 Junye Ji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junye Ji
-/
module

import NormalForms
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! # Published Kannan--Bachem endpoint axiom audit -/

open Lean Elab Command

run_cmd do
  let declarations : Array Name :=
    #[``NormalForms.Research.KannanBachem.decodePackedMatrixPrefix_encode_append,
      ``NormalForms.Research.KannanBachem.decodePackedSmithOutputPrefix_encode_append,
      ``NormalForms.Research.KannanBachem.smithExecution_replay,
      ``NormalForms.Research.KannanBachem.smithExecution_value,
      ``NormalForms.Research.KannanBachem.smithExecution_inverse_identities,
      ``NormalForms.Research.KannanBachem.smithExecution_eq_reference,
      ``NormalForms.Research.KannanBachem.smithWithCost_cost_eq_traceBitCost,
      ``NormalForms.Research.KannanBachem.smithCost_polynomial_in_encodingLength,
      ``NormalForms.Research.KannanBachem.smithOutputEncodingLength_polynomial,
      ``NormalForms.Research.KannanBachem.verifiedSmithPolynomialBitCost]
  let allowed : Array Name := #[``propext, ``Quot.sound, ``Classical.choice]
  let mut violations : Array (Name × Array Name) := #[]
  for declaration in declarations do
    let axioms ← Lean.collectAxioms declaration
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    if !forbidden.isEmpty then
      violations := violations.push (declaration, forbidden)
  if !violations.isEmpty then
    throwError s!"published endpoint axiom audit failed: {violations}"
  logInfo
    s!"published endpoint axiom audit passed ({declarations.size} declarations)"
