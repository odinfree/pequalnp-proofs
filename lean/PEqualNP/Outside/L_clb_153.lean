import PEqualNP.Defs

-- L-clb-153 (lane O1): circuit found by exact SAT synthesis over the sixteen one-each inputs.

namespace PEqualNP.Outside.L_clb_153
open PEqualNP.CircuitLowerBounds

def C : Circuit := ⟨[⟨GateOp.or, [1, 6]⟩, ⟨GateOp.or, [0, 2]⟩, ⟨GateOp.or, [7, 9]⟩, ⟨GateOp.and, [8, 10]⟩, ⟨GateOp.or, [5, 7]⟩, ⟨GateOp.and, [2, 12]⟩, ⟨GateOp.or, [3, 13]⟩, ⟨GateOp.or, [4, 6]⟩, ⟨GateOp.and, [4, 10]⟩, ⟨GateOp.or, [11, 14]⟩, ⟨GateOp.or, [1, 16]⟩, ⟨GateOp.and, [0, 12]⟩, ⟨GateOp.or, [5, 15]⟩, ⟨GateOp.and, [18, 20]⟩, ⟨GateOp.or, [19, 21]⟩], 22⟩

end PEqualNP.Outside.L_clb_153

theorem PEqualNP.Outside.L_clb_153 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 15 ∧ C.output < 8 + C.size ∧ ∃ j : ℕ, j < 8 + C.size ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => (379 : ℕ).testBit (4 * u.val + v.val)) C ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => !((379 : ℕ).testBit (4 * u.val + v.val))) { C with output := j } :=
  ⟨PEqualNP.Outside.L_clb_153.C, by
    intro g hg
    simp only [PEqualNP.Outside.L_clb_153.C, List.mem_cons, List.not_mem_nil, or_false] at hg
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl := hg
    all_goals exact ⟨by simp, by simp⟩,
   by decide, by decide, 17, by decide, by decide, by decide⟩
