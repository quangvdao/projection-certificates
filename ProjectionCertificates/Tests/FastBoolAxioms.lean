/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ProjectionCertificates.FastBool.Main
import ProjectionCertificates.FastBool.FieldModel

/-!
# FastBool statement and axiom checks

The eight end-to-end theorems and the field-model correspondence exist under their
documented names and depend only on the standard axioms.
-/

namespace ProjectionCertificates.Tests.FastBoolAxioms

open ProjectionCertificates.FastBool

#check @fastbool_p64_sound
#check @fastbool_p128_sound
#check @fastbool_p64_complete
#check @fastbool_p128_complete
#check @fastbool_p64_lift
#check @fastbool_p128_lift
#check @fastbool_p64_lift_real
#check @fastbool_p128_lift_real
#check @chainField_map_valMinAbs

open Lean in
run_cmd do
  let standard : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``fastbool_p64_sound, ``fastbool_p128_sound,
      ``fastbool_p64_complete, ``fastbool_p128_complete,
      ``fastbool_p64_lift, ``fastbool_p128_lift,
      ``fastbool_p64_lift_real, ``fastbool_p128_lift_real, ``chainField_map_valMinAbs] do
    for ax in ← collectAxioms decl do
      unless standard.contains ax do throwError "{decl} depends on the axiom {ax}"

end ProjectionCertificates.Tests.FastBoolAxioms
