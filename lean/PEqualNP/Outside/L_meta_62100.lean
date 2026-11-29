import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62100

def C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 15]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 21]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 16]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 19]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 18]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 20]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 17]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [22, 23]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [28, 24]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [29, 25]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [30, 26]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [31, 27]⟩], 32⟩

end PEqualNP.Outside.L_meta_62100

theorem PEqualNP.Outside.L_meta_62100 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 45591266199 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_62100.C, by simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_62100.C],
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide, by decide, by decide +kernel⟩
