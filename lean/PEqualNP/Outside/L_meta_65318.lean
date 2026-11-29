import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65318_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.or, [0, 6]⟩, ⟨.or, [5, 9]⟩, ⟨.or, [5, 10]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [3, 11]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [8, 18]⟩, ⟨.and, [17, 19]⟩, ⟨.or, [15, 20]⟩, ⟨.or, [16, 21]⟩], 22⟩
lemma fan : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma rb : ReadsBack 10 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
end PEqualNP.Outside.L_meta_65318_aux

theorem PEqualNP.Outside.L_meta_65318 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19447276 (5 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_65318_aux.ckt, PEqualNP.Outside.L_meta_65318_aux.fan, PEqualNP.Outside.L_meta_65318_aux.rb, by decide, by decide +kernel⟩
