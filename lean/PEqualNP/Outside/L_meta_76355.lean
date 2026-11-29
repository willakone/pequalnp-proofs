import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_76355

def C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 15]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 16]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 18]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [21, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 17]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 19]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [20, 22]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [26, 23]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [27, 24]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [28, 25]⟩], 29⟩

end PEqualNP.Outside.L_meta_76355

theorem PEqualNP.Outside.L_meta_76355 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 36042173487 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_76355.C, by simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_76355.C],
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide, by decide, by decide +kernel⟩
