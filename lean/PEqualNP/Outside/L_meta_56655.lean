import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_56655 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2113976 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [0, 3]⟩, ⟨.not, [3]⟩, ⟨.not, [4]⟩, ⟨.not, [5]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [2, 10]⟩, ⟨.and, [6, 12]⟩, ⟨.and, [11, 13]⟩, ⟨.or, [11, 13]⟩, ⟨.not, [14]⟩, ⟨.and, [15, 16]⟩], 17⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
