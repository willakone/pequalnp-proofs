import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_56659 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2114623 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [0, 2]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [1, 9]⟩, ⟨.not, [10]⟩, ⟨.or, [4, 11]⟩, ⟨.or, [5, 13]⟩, ⟨.or, [11, 14]⟩, ⟨.and, [12, 15]⟩, ⟨.not, [16]⟩], 17⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
