import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115966

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  { gates := [
      ⟨GateOp.not, [2]⟩,
      ⟨GateOp.and, [0, 6]⟩,
      ⟨GateOp.and, [1, 2]⟩,
      ⟨GateOp.or, [7, 8]⟩
    ],
    output := 9 }

theorem fan : FanInTwo ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem ev : ∀ i j : Fin 6, ckt.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (315 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide +kernel

end PEqualNP.Outside.L_meta_115966

theorem PEqualNP.Outside.L_meta_115966 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 4 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (315 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_115966.ckt, PEqualNP.Outside.L_meta_115966.fan, by decide, PEqualNP.Outside.L_meta_115966.ev⟩
