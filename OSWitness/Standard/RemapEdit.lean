/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.MappingLaw

@[expose] public section
namespace OSWitness.Standard
open OSWitness.Deploy OSWitness.Deploy.Mapping
set_option autoImplicit false

/-- Edit only the second observation before the first boundary of thread zero. -/
def editRemap (c : Mapping.Contract) (new : Option Expected) : Mapping.Contract :=
  { c with view := fun tid p va =>
    match tid, p with
    | 0, .intermediate 0 1 => new
    | _, _ => c.view tid p va }

end OSWitness.Standard
end
