import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69965

def C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [16, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_69965

theorem PEqualNP.Outside.L_meta_69965 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9640131 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_69965.C, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_69965.C],
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide, by decide, by decide +kernel⟩
