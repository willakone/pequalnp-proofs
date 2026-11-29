import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_155.Helpers

open PEqualNP.CircuitLowerBounds

-- one AND/OR circuit with the mask on its output wire and the complement on wire 21 (search: tools/promc2.c)
def circuit : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [10, 7]⟩, ⟨.and, [9, 11]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [8, 13]⟩, ⟨.or, [14, 12]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [16, 3]⟩, ⟨.and, [2, 13]⟩, ⟨.or, [18, 7]⟩, ⟨.and, [10, 19]⟩, ⟨.or, [20, 17]⟩], 15⟩

end PEqualNP.Outside.L_clb_155.Helpers

theorem PEqualNP.Outside.L_clb_155 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 15 ∧ C.output < 8 + C.size ∧ ∃ j : ℕ, j < 8 + C.size ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => (382 : ℕ).testBit (4 * u.val + v.val)) C ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => !((382 : ℕ).testBit (4 * u.val + v.val))) { C with output := j } := by
  refine ⟨PEqualNP.Outside.L_clb_155.Helpers.circuit, ?_, by decide, by decide, 21, by decide, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_clb_155.Helpers.circuit]
