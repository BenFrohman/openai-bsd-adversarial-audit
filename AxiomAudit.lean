import Semantics

/-!
# Axiom Audit

Prints the axioms of every public theorem in `OpenAIBsdAudit` and `Semantics`.
All outputs must contain only `propext`, `Classical.choice`, and `Quot.sound`.
-/

#print axioms OpenAIBsdAudit.Continuation.strongBSD_continues_unique
#print axioms OpenAIBsdAudit.Continuation.localHasseWeil_unique_at_one
#print axioms OpenAIBsdAudit.Continuation.localHasseWeil_not_global_counterexample
#print axioms OpenAIBsdAudit.Continuation.meromorphic_point_perturbation_counterexample
#print axioms OpenAIBsdAudit.Period.omegaDensity_eq_two_mul_realPeriodIntegrand
#print axioms OpenAIBsdAudit.Period.omegaIntegral_eq_realPeriod
#print axioms OpenAIBsdAudit.Height.polarizedPairing_eq_bilinear
#print axioms OpenAIBsdAudit.Height.isHeightPairingFor_unique
#print axioms OpenAIBsdAudit.Height.bsd_height_normalization_factor_two
#print axioms OpenAIBsdAudit.audit_bundle
#print axioms OpenAIBsdAudit.Semantics.intended_correspondence
#print axioms OpenAIBsdAudit.Semantics.formal_claim_holds
#print axioms OpenAIBsdAudit.Semantics.paper_claim_holds
