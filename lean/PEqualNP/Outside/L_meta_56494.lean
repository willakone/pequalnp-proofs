import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_56494 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (49854 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.and, [1, 2]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [1, 8]⟩, ⟨.not, [8]⟩, ⟨.not, [9]⟩, ⟨.and, [2, 11]⟩, ⟨.or, [9, 12]⟩, ⟨.or, [3, 13]⟩, ⟨.and, [10, 13]⟩, ⟨.or, [0, 15]⟩, ⟨.and, [14, 16]⟩], 17⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
