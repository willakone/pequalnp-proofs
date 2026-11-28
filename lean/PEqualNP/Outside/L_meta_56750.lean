import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_56750 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2147383 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [0, 1]⟩, ⟨.not, [4]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [8, 10]⟩, ⟨.not, [11]⟩, ⟨.or, [3, 12]⟩, ⟨.not, [13]⟩, ⟨.and, [0, 14]⟩, ⟨.or, [12, 15]⟩, ⟨.and, [8, 16]⟩], 17⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
