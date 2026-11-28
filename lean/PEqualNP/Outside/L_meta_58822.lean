import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58822 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2114594 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.and, [2, 3]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [4, 8]⟩, ⟨.not, [9]⟩, ⟨.not, [9]⟩, ⟨.and, [7, 10]⟩, ⟨.or, [7, 11]⟩, ⟨.not, [13]⟩, ⟨.or, [4, 14]⟩, ⟨.and, [5, 15]⟩, ⟨.or, [12, 16]⟩, ⟨.not, [17]⟩, ⟨.and, [13, 18]⟩, ⟨.and, [18, 19]⟩], 20⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
