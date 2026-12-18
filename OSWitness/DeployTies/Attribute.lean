/- SPDX-License-Identifier: Apache-2.0 -/
module
public import Lean.LabelAttribute
open Lean
public section
namespace OSWitness.DeployTies
initialize deploymentTags : LabelExtension ←
  registerLabelAttr `deploy_constraint "Deployment predicate with a library binding"
syntax (name := deploy_constraint) "deploy_constraint" : attr
end OSWitness.DeployTies
end
