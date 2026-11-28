import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_53283

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  { gates := [
      ⟨GateOp.or, [1, 2]⟩,
      ⟨GateOp.or, [5, 3]⟩,
      ⟨GateOp.or, [6, 4]⟩,
      ⟨GateOp.and, [0, 7]⟩,
      ⟨GateOp.or, [2, 3]⟩,
      ⟨GateOp.or, [9, 4]⟩,
      ⟨GateOp.and, [1, 10]⟩,
      ⟨GateOp.or, [8, 11]⟩
    ],
    output := 12 }

theorem fan : FanInTwo ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem ev : ∀ i j : Fin 5, ckt.eval (List.ofFn fun k : Fin 5 => decide (k = i ∨ k = j)) = (926 : ℕ).testBit (5 * min i.val j.val + max i.val j.val) := by
  decide +kernel

end PEqualNP.Outside.L_meta_53283

theorem PEqualNP.Outside.L_meta_53283 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 8 ∧ ∀ i j : Fin 5, C.eval (List.ofFn fun k : Fin 5 => decide (k = i ∨ k = j)) = (926 : ℕ).testBit (5 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_53283.ckt, PEqualNP.Outside.L_meta_53283.fan, by decide, PEqualNP.Outside.L_meta_53283.ev⟩
