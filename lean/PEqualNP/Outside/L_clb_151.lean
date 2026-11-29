import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_151.Helpers

open PEqualNP.CircuitLowerBounds

-- one AND/OR circuit with the mask on its output wire and the complement on wire 23 (search: tools/promc2.c)
def circuit : Circuit :=
  ⟨[⟨.or, [0, 2]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [8, 6]⟩, ⟨.or, [9, 7]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [13, 5]⟩, ⟨.and, [10, 14]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [2, 16]⟩, ⟨.or, [8, 4]⟩, ⟨.or, [5, 16]⟩, ⟨.and, [18, 19]⟩, ⟨.or, [20, 7]⟩, ⟨.and, [17, 21]⟩, ⟨.or, [22, 3]⟩], 15⟩

end PEqualNP.Outside.L_clb_151.Helpers

theorem PEqualNP.Outside.L_clb_151 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 16 ∧ C.output < 8 + C.size ∧ ∃ j : ℕ, j < 8 + C.size ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => (363 : ℕ).testBit (4 * u.val + v.val)) C ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => !((363 : ℕ).testBit (4 * u.val + v.val))) { C with output := j } := by
  refine ⟨PEqualNP.Outside.L_clb_151.Helpers.circuit, ?_, by decide, by decide, 23, by decide, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_clb_151.Helpers.circuit]
