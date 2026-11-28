import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_56625 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (116377 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [0, 1]⟩, ⟨.not, [3]⟩, ⟨.not, [3]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [2, 10]⟩, ⟨.or, [6, 12]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [5, 14]⟩, ⟨.not, [15]⟩, ⟨.and, [13, 16]⟩], 17⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
