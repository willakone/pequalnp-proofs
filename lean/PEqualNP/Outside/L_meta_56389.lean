import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_56389 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (16538 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.and, [1, 2]⟩, ⟨.not, [5]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [6, 12]⟩, ⟨.or, [0, 14]⟩, ⟨.not, [15]⟩, ⟨.or, [13, 16]⟩], 17⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
