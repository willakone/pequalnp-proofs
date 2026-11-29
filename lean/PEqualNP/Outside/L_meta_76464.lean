import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_76464

def C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 15]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 15]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [19, 16]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [21, 17]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [20, 18]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [22, 23]⟩], 24⟩

end PEqualNP.Outside.L_meta_76464

theorem PEqualNP.Outside.L_meta_76464 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 51580733216 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_76464.C, by simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_76464.C],
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide, by decide, by decide +kernel⟩
