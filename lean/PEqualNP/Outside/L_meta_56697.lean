import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_56697 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2116661 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [0, 2]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [3, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [7, 10]⟩, ⟨.not, [10]⟩, ⟨.or, [10, 12]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [13, 16]⟩], 17⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
