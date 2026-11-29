import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70185

def C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [15, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_70185

theorem PEqualNP.Outside.L_meta_70185 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11768997 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70185.C, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_70185.C],
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide, by decide, by decide +kernel⟩
