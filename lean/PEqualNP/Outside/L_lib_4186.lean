import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_4186_aux

abbrev Point := Fin 7 → Bool

def rel : Finset Point :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 4, 6, 8, 9, 10, 11, 12, 14, 16, 17, 18, 20, 22, 24, 25, 26, 27, 36, 38, 39, 42, 45, 46, 47, 52, 54, 58, 62, 65, 69, 73, 75, 80, 81, 82, 85, 88, 89, 91, 100, 101, 102, 103, 105, 107, 109, 110, 111, 113, 115, 116, 117, 118, 119, 121, 123, 125, 126, 127} : Finset Nat) ↔ (1 : Nat) = 1))

def a : Point := fun _ => false
def b : Point := fun i => decide (i.val = 0)
def d : Point := fun i => decide (i.val = 1)
def x : Point := fun i => decide (i.val < 2)

set_option maxRecDepth 8000 in
private theorem ma : a ∈ rel := by
  simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and]
  decide
set_option maxRecDepth 8000 in
private theorem mb : b ∈ rel := by
  simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and]
  decide
set_option maxRecDepth 8000 in
private theorem md : d ∈ rel := by
  simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and]
  decide
set_option maxRecDepth 8000 in
private theorem mx : x ∉ rel := by
  simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and]
  decide

noncomputable def c (p : Point) : ZMod 3 :=
  (if a = p then -1 else 0) + (if b = p then 1 else 0) + (if d = p then 1 else 0)

theorem total : (∑ p ∈ rel, c p) = 1 := by
  classical
  simp [c, Finset.sum_add_distrib, ma, mb, md] <;> decide

theorem coord (i : Fin 7) :
    (∑ p ∈ rel, c p * (if p i then 1 else 0 : ZMod 3)) = (if x i then 1 else 0) := by
  classical
  simp only [c, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq, ma, mb, md, ite_true]
  fin_cases i <;> decide

theorem inFiltered (P : Point → Prop) (h : P x) :
    x ∈ @Finset.filter Point P (fun y => Classical.propDecidable (P y)) Finset.univ := by
  letI : DecidablePred P := fun y => Classical.propDecidable (P y)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩

theorem outside : x ∉ rel := mx

end PEqualNP.Outside.L_lib_4186_aux

open PEqualNP.Outside.L_lib_4186_aux

set_option maxRecDepth 8000 in
theorem PEqualNP.Outside.L_lib_4186 :
¬ (let rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 4, 6, 8, 9, 10, 11, 12, 14, 16, 17, 18, 20, 22, 24, 25, 26, 27, 36, 38, 39, 42, 45, 46, 47, 52, 54, 58, 62, 65, 69, 73, 75, 80, 81, 82, 85, 88, 89, 91, 100, 101, 102, 103, 105, 107, 109, 110, 111, 113, 115, 116, 117, 118, 119, 121, 123, 125, 126, 127} : Finset Nat) ↔ (1 : Nat) = 1))
let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
hull 3 rel = rel) := by
  classical
  intro heq
  apply outside
  apply (congrArg (fun R : Finset Point => x ∈ R) heq).mp
  apply inFiltered
  exact ⟨c, total, coord⟩
