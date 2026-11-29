import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_217.Helpers

open PEqualNP.CircuitLowerBounds

-- one AND/OR circuit with the mask on its output wire and the complement on wire 25 (search: tools/promc2.c)
def circuit : Circuit :=
  ⟨[⟨.or, [0, 5]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [4, 3]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [12, 11]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [14, 10]⟩, ⟨.or, [15, 13]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [17, 4]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [19, 18]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [21, 20]⟩, ⟨.or, [22, 3]⟩, ⟨.or, [14, 10]⟩, ⟨.and, [24, 23]⟩], 16⟩

end PEqualNP.Outside.L_clb_217.Helpers

theorem PEqualNP.Outside.L_clb_217 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 19 ∧ C.output < 8 + C.size ∧ ∃ j : ℕ, j < 8 + C.size ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => (5804 : ℕ).testBit (4 * u.val + v.val)) C ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => !((5804 : ℕ).testBit (4 * u.val + v.val))) { C with output := j } := by
  refine ⟨PEqualNP.Outside.L_clb_217.Helpers.circuit, ?_, by decide, by decide, 25, by decide, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_clb_217.Helpers.circuit]
