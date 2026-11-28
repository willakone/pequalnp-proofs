import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57478 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4361534 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [2, 4]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [5, 7]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [3, 9]⟩, ⟨.and, [6, 12]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [10, 13]⟩, ⟨.or, [0, 15]⟩, ⟨.and, [14, 16]⟩], 17⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
