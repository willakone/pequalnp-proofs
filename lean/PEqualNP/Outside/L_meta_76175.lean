import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_76175

def C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [16, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [17, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 19]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 19]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [15, 21]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [22, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [23, 20]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [24, 18]⟩], 25⟩

end PEqualNP.Outside.L_meta_76175

theorem PEqualNP.Outside.L_meta_76175 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 15178304125 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_76175.C, by simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_76175.C],
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide, by decide, by decide +kernel⟩
