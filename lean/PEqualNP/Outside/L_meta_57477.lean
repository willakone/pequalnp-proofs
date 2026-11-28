import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57477 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4361530 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.not, [4]⟩, ⟨.and, [1, 5]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [0, 7]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [2, 9]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [3, 10]⟩, ⟨.and, [11, 13]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [4, 14]⟩, ⟨.and, [15, 16]⟩], 17⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
