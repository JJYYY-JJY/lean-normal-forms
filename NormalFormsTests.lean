/-
Copyright (c) 2026 Junye Ji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junye Ji
-/
module

import NormalForms

set_option linter.privateModule false

/-! # Public endpoint and codec regression -/

namespace NormalFormsTests

open scoped Matrix
open NormalForms.Research.KannanBachem

#check VerifiedSmithPolynomialBitCostResult
#check verifiedSmithPolynomialBitCost
#check SmithExecution
#check smithExecution
#check smithExecution_value
#check smithExecution_replay
#check smithExecution_inverse_identities
#check smithExecution_eq_reference
#check smithWithCost_cost_eq_traceBitCost
#check smithCost_polynomial_in_encodingLength
#check smithOutputEncodingLength_polynomial
#check decodePackedMatrixPrefix_encode_append
#check decodePackedSmithOutputPrefix_encode_append
#check smithCostPolynomialDegree
#check smithOutputPolynomialDegree

private def input : Matrix (Fin 2) (Fin 2) Int :=
  !![2, 0;
     0, 3]

private theorem input_det_ne_zero : input.det ≠ 0 := by decide

example : VerifiedSmithPolynomialBitCostResult input input_det_ne_zero :=
  verifiedSmithPolynomialBitCost input input_det_ne_zero

example : Matrix (Fin 2) (Fin 2) Int :=
  (verifiedSmithPolynomialBitCost input input_det_ne_zero).run.value.S

example (suffix : List Bool) :
    decodePackedMatrixPrefix (encodeMatrix ⟨2, input⟩ ++ suffix) =
      some (⟨2, input⟩, suffix) :=
  decodePackedMatrixPrefix_encode_append ⟨2, input⟩ suffix

example (suffix : List Bool) :
    let result := (verifiedSmithPolynomialBitCost input input_det_ne_zero).run.value
    decodePackedSmithOutputPrefix (encodeSmithOutput result ++ suffix) =
      some (result.toPackedOutput, suffix) := by
  exact decodePackedSmithOutputPrefix_encode_append _ suffix

end NormalFormsTests
