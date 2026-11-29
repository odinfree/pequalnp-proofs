import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65836_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.or, [5, 6]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [3, 14]⟩, ⟨.and, [2, 12]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [7, 18]⟩, ⟨.and, [4, 13]⟩, ⟨.or, [19, 20]⟩, ⟨.or, [17, 21]⟩], 22⟩
lemma fan : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma rb : ReadsBack 10 ckt := by
  intro j hj i hi
  simp only [ckt, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp only [gateAt, ckt, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil, or_false] at hi <;> omega
end PEqualNP.Outside.L_meta_65836_aux

theorem PEqualNP.Outside.L_meta_65836 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20419716 (5 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_65836_aux.ckt, PEqualNP.Outside.L_meta_65836_aux.fan, PEqualNP.Outside.L_meta_65836_aux.rb, by decide, by decide +kernel⟩
