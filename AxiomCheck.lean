import AxiomCheck.Walk
import DartLean

/-!
# Axiom check

Fails to build if a `dart_*`-tagged declaration of `DartLean` depends on `sorry` or a non-standard
axiom, wherever it is used. Not a default target: run `lake build AxiomCheck`. CI does.
-/

run_cmd Lean.Elab.Command.liftCoreM DartLean.AxiomCheck.checkTaggedDeclarations
