import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58902 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2182457 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [0, 2]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [3, 9]⟩, ⟨.or, [4, 9]⟩, ⟨.and, [2, 10]⟩, ⟨.or, [2, 11]⟩, ⟨.not, [13]⟩, ⟨.or, [0, 14]⟩, ⟨.or, [7, 14]⟩, ⟨.and, [1, 15]⟩, ⟨.or, [12, 17]⟩, ⟨.not, [18]⟩, ⟨.and, [16, 19]⟩], 20⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
