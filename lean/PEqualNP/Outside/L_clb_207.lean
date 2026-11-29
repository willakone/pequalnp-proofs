import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_207.Helpers

open PEqualNP.CircuitLowerBounds

-- one AND/OR circuit with the mask on its output wire and the complement on wire 16 (search: tools/promc2.c)
def circuit : Circuit :=
  ⟨[⟨.and, [0, 4]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [11, 9]⟩, ⟨.or, [8, 13]⟩, ⟨.and, [12, 10]⟩, ⟨.or, [14, 15]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [1, 17]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [18, 5]⟩, ⟨.and, [20, 19]⟩, ⟨.or, [11, 9]⟩, ⟨.and, [17, 22]⟩, ⟨.or, [21, 23]⟩], 24⟩

end PEqualNP.Outside.L_clb_207.Helpers

theorem PEqualNP.Outside.L_clb_207 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 17 ∧ C.output < 8 + C.size ∧ ∃ j : ℕ, j < 8 + C.size ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => (4958 : ℕ).testBit (4 * u.val + v.val)) C ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => !((4958 : ℕ).testBit (4 * u.val + v.val))) { C with output := j } := by
  refine ⟨PEqualNP.Outside.L_clb_207.Helpers.circuit, ?_, by decide, by decide, 16, by decide, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_clb_207.Helpers.circuit]
