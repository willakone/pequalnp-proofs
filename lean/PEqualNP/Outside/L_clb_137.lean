import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_137.Helpers

open PEqualNP.CircuitLowerBounds

-- one AND/OR circuit with the mask on its output wire and the complement on wire 21 (search: tools/promc2.c)
def circuit : Circuit :=
  ⟨[⟨.or, [0, 2]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [8, 4]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [12, 11]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [15, 6]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [17, 7]⟩, ⟨.and, [14, 16]⟩, ⟨.or, [19, 18]⟩, ⟨.or, [20, 3]⟩], 13⟩

end PEqualNP.Outside.L_clb_137.Helpers

theorem PEqualNP.Outside.L_clb_137 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 14 ∧ C.output < 8 + C.size ∧ ∃ j : ℕ, j < 8 + C.size ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => (293 : ℕ).testBit (4 * u.val + v.val)) C ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => !((293 : ℕ).testBit (4 * u.val + v.val))) { C with output := j } := by
  refine ⟨PEqualNP.Outside.L_clb_137.Helpers.circuit, ?_, by decide, by decide, 21, by decide, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_clb_137.Helpers.circuit]
