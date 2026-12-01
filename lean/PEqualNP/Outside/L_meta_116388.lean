import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_116388_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.or, [6, 4]⟩, ⟨.or, [5, 2]⟩, ⟨.or, [9, 0]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [8, 5]⟩, ⟨.or, [1, 11]⟩, ⟨.and, [10, 13]⟩, ⟨.and, [3, 14]⟩, ⟨.or, [0, 7]⟩, ⟨.or, [17, 16]⟩, ⟨.and, [18, 15]⟩, ⟨.or, [19, 20]⟩], 21⟩
lemma fan : FanInTwo ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma rb : ReadsBack 10 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
end PEqualNP.Outside.L_meta_116388_aux

theorem PEqualNP.Outside.L_meta_116388 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18126979 (5 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_116388_aux.ckt, PEqualNP.Outside.L_meta_116388_aux.fan, PEqualNP.Outside.L_meta_116388_aux.rb, by decide, by decide +kernel⟩
