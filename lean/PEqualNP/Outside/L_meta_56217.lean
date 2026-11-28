import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_56217 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (279105343 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [2, 4]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [3, 9]⟩, ⟨.and, [4, 10]⟩, ⟨.or, [6, 11]⟩, ⟨.not, [12]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [0, 15]⟩], 16⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
