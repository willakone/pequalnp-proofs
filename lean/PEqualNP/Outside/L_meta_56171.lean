import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_56171 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (274894271 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [0, 1]⟩, ⟨.or, [0, 1]⟩, ⟨.not, [3]⟩, ⟨.and, [2, 8]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [5, 9]⟩, ⟨.or, [5, 11]⟩, ⟨.not, [13]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [10, 15]⟩], 16⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
