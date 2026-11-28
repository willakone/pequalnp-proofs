import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58058 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2313784 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.and, [2, 3]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [0, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [2, 10]⟩, ⟨.and, [10, 11]⟩, ⟨.not, [12]⟩, ⟨.or, [6, 13]⟩, ⟨.and, [7, 14]⟩, ⟨.or, [15, 16]⟩, ⟨.not, [17]⟩], 18⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
