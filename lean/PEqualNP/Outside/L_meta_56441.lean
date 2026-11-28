import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_56441 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (17963 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [0, 2]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [2, 10]⟩, ⟨.or, [1, 11]⟩, ⟨.or, [4, 12]⟩, ⟨.and, [6, 13]⟩, ⟨.not, [14]⟩, ⟨.and, [6, 15]⟩, ⟨.or, [9, 16]⟩], 17⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
