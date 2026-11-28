import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57461 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4343975 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.and, [1, 2]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [3, 4]⟩, ⟨.not, [4]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [0, 10]⟩, ⟨.not, [11]⟩, ⟨.or, [3, 12]⟩, ⟨.or, [6, 13]⟩, ⟨.not, [14]⟩, ⟨.and, [9, 15]⟩, ⟨.or, [8, 16]⟩], 17⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
