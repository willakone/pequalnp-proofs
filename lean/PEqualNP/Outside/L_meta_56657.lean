import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_56657 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2114492 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [0, 3]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [2, 6]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 8]⟩, ⟨.not, [10]⟩, ⟨.or, [0, 11]⟩, ⟨.and, [3, 11]⟩, ⟨.and, [9, 11]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [14, 16]⟩], 17⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
