import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_157.Helpers

open PEqualNP.CircuitLowerBounds

-- one AND/OR circuit with the mask on its output wire and the complement on wire 15 (search: tools/promc2.c)
def circuit : Circuit :=
  ⟨[⟨.and, [0, 5]⟩, ⟨.or, [8, 3]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [10, 13]⟩, ⟨.or, [14, 9]⟩, ⟨.or, [4, 13]⟩, ⟨.and, [0, 16]⟩, ⟨.or, [17, 12]⟩], 18⟩

end PEqualNP.Outside.L_clb_157.Helpers

theorem PEqualNP.Outside.L_clb_157 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 12 ∧ C.output < 8 + C.size ∧ ∃ j : ℕ, j < 8 + C.size ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => (829 : ℕ).testBit (4 * u.val + v.val)) C ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => !((829 : ℕ).testBit (4 * u.val + v.val))) { C with output := j } := by
  refine ⟨PEqualNP.Outside.L_clb_157.Helpers.circuit, ?_, by decide, by decide, 15, by decide, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_clb_157.Helpers.circuit]
