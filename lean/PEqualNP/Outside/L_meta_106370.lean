import Mathlib
import PEqualNP.Defs

-- L-meta-106370: written by our generic row engine (fparse + row_engine). Lower half: a certified frontier search
-- (k-sandhu merged L-meta-927 Run machinery, as packaged in our lb kit); upper half: an explicit circuit.
namespace PEqualNP.Outside.L_meta_106370_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity


set_option maxRecDepth 100000 in
def W_ : Circuit := ⟨[⟨.and, [0, 1]⟩], 2⟩

end PEqualNP.Outside.L_meta_106370_aux

set_option maxRecDepth 100000 in
open PEqualNP.Outside.L_meta_106370_aux in
theorem PEqualNP.Outside.L_meta_106370 : PEqualNP.MetaComplexity.HasCircuitSize 2 (fun x : Fin 2 → Bool => x 0 && x 1) 1 :=
  ⟨W_, by simp [PEqualNP.MetaComplexity.FanInTwo, W_], by decide, by decide +kernel⟩
