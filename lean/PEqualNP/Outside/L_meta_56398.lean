import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_56398 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (17947 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [3, 4]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [2, 9]⟩, ⟨.and, [0, 10]⟩, ⟨.and, [9, 11]⟩, ⟨.or, [9, 11]⟩, ⟨.or, [7, 12]⟩, ⟨.or, [5, 13]⟩, ⟨.not, [15]⟩, ⟨.or, [14, 16]⟩], 17⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
