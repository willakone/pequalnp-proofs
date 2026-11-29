import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_221.Helpers

open PEqualNP.CircuitLowerBounds

-- one AND/OR circuit with the mask on its output wire and the complement on wire 27 (search: tools/promc2.c)
def circuit : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [8, 4]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [9, 5]⟩, ⟨.or, [10, 3]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [12, 3]⟩, ⟨.and, [11, 16]⟩, ⟨.or, [17, 15]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [9, 6]⟩, ⟨.or, [19, 3]⟩, ⟨.and, [22, 23]⟩, ⟨.or, [20, 24]⟩, ⟨.and, [7, 21]⟩, ⟨.or, [25, 26]⟩], 18⟩

end PEqualNP.Outside.L_clb_221.Helpers

theorem PEqualNP.Outside.L_clb_221 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 21 ∧ C.output < 8 + C.size ∧ ∃ j : ℕ, j < 8 + C.size ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => (13740 : ℕ).testBit (4 * u.val + v.val)) C ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => !((13740 : ℕ).testBit (4 * u.val + v.val))) { C with output := j } := by
  refine ⟨PEqualNP.Outside.L_clb_221.Helpers.circuit, ?_, by decide, by decide, 27, by decide, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_clb_221.Helpers.circuit]
