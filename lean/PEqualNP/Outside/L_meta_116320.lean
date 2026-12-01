import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_116320_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.or, [5, 7]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [2, 11]⟩, ⟨.or, [6, 10]⟩, ⟨.and, [0, 13]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [9, 15]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [6, 17]⟩, ⟨.and, [1, 18]⟩, ⟨.or, [16, 19]⟩, ⟨.or, [12, 20]⟩, ⟨.or, [14, 21]⟩], 22⟩
lemma fan : FanInTwo ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma rb : ReadsBack 10 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
end PEqualNP.Outside.L_meta_116320_aux

theorem PEqualNP.Outside.L_meta_116320 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17315175 (5 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_116320_aux.ckt, PEqualNP.Outside.L_meta_116320_aux.fan, PEqualNP.Outside.L_meta_116320_aux.rb, by decide, by decide +kernel⟩
