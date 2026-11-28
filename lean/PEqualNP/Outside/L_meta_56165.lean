import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_56165 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (274893759 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [0, 1]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [2, 9]⟩, ⟨.or, [6, 10]⟩, ⟨.not, [11]⟩, ⟨.or, [7, 12]⟩, ⟨.and, [8, 12]⟩, ⟨.or, [7, 14]⟩, ⟨.not, [15]⟩], 16⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
