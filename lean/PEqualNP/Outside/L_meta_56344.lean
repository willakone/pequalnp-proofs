import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_56344 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (34630321581 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [2, 3]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [7, 11]⟩, ⟨.or, [6, 12]⟩, ⟨.and, [9, 13]⟩, ⟨.or, [12, 14]⟩, ⟨.not, [15]⟩], 16⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
