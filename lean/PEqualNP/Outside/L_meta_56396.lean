import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_56396 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (17336 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.and, [1, 3]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [0, 6]⟩, ⟨.not, [7]⟩, ⟨.not, [8]⟩, ⟨.and, [0, 9]⟩, ⟨.and, [8, 10]⟩, ⟨.or, [11, 13]⟩, ⟨.and, [12, 15]⟩, ⟨.or, [14, 16]⟩], 17⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
