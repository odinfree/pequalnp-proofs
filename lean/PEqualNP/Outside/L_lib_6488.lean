import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_6488

def pt (n : Nat) : Fin 6 → Bool := fun i => n.testBit i.val

def F : List Nat := [21, 33, 34, 25, 18, 0, 54, 13, 46, 28, 59, 39, 36, 40, 11]

def Z : List (List Nat) := [[0, 1, 1, 29, 23, 1, 23, 5, 5, 29, 23, 5, 5, 1, 1], [1, 0, 32, 1, 1, 1, 32, 1, 32, 1, 35, 35, 32, 32, 1], [1, 32, 0, 1, 2, 2, 38, 1, 38, 2, 35, 35, 32, 32, 2], [29, 1, 1, 0, 24, 1, 23, 9, 9, 24, 57, 1, 1, 9, 9], [23, 1, 2, 24, 0, 2, 50, 1, 2, 24, 26, 2, 2, 2, 2], [1, 1, 2, 1, 2, 0, 2, 1, 2, 12, 1, 1, 32, 32, 1], [23, 32, 38, 23, 50, 2, 0, 5, 38, 30, 50, 38, 38, 32, 2], [5, 1, 1, 9, 1, 1, 5, 0, 12, 12, 9, 5, 5, 9, 9], [5, 32, 38, 9, 2, 2, 38, 12, 0, 12, 42, 38, 38, 42, 10], [29, 1, 2, 24, 24, 12, 30, 12, 12, 0, 24, 5, 12, 12, 9], [23, 35, 35, 57, 26, 1, 50, 9, 42, 24, 0, 35, 32, 42, 43], [5, 35, 35, 1, 2, 1, 38, 5, 38, 5, 35, 0, 37, 32, 3], [5, 32, 32, 1, 2, 32, 38, 5, 38, 12, 32, 37, 0, 32, 1], [1, 32, 32, 9, 2, 32, 32, 9, 42, 12, 42, 32, 32, 0, 9], [1, 1, 2, 9, 2, 1, 2, 9, 10, 9, 43, 3, 1, 9, 0]]

def fpt (j : Fin 15) : Fin 6 → Bool := pt (F.getD j.val 0)

def zpt (j k : Fin 15) : Fin 6 → Bool := pt ((Z.getD j.val []).getD k.val 0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ones : ∀ j : Fin 15, Nat.testBit (((2592074001 : Nat) + (3371430806 : Nat) * 4294967296)) (∑ i : Fin 6, if fpt j i then 2 ^ (i : Nat) else 0) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zeros : ∀ j k : Fin 15, j ≠ k →
    Nat.testBit (((2592074001 : Nat) + (3371430806 : Nat) * 4294967296)) (∑ i : Fin 6, if zpt j k i then 2 ^ (i : Nat) else 0) = false ∧
      ∀ i : Fin 6, zpt j k i = fpt j i ∨ zpt j k i = fpt k i := by
  decide +kernel

end PEqualNP.Outside.L_lib_6488

open PEqualNP.Outside.L_lib_6488 in
theorem PEqualNP.Outside.L_lib_6488 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2592074001 : Nat) + (3371430806 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
  intro h
  dsimp only at h
  obtain ⟨cover, hcard, hiff⟩ := h
  have hx : ∀ j : Fin 15, ∃ c ∈ cover, ∀ i : Fin 6, c i = (2 : Fin 3) ∨ c i = (if fpt j i then 1 else 0) :=
    fun j => (hiff (fpt j)).1 (ones j)
  choose f hf hcov using hx
  have hinj : Function.Injective f := by
    intro j k hjk
    by_contra hne
    obtain ⟨hz, hbox⟩ := zeros j k hne
    have hc : ∃ c ∈ cover, ∀ i : Fin 6, c i = (2 : Fin 3) ∨ c i = (if zpt j k i then 1 else 0) := by
      refine ⟨f j, hf j, fun i => ?_⟩
      rcases hbox i with h | h
      · rw [h]; exact hcov j i
      · rw [h, hjk]; exact hcov k i
    have h2 := (hiff (zpt j k)).2 hc
    rw [hz] at h2
    exact absurd h2 (by decide)
  have hle := Fintype.card_le_of_injective (fun j => (⟨f j, hf j⟩ : cover)) (by
    intro a b hab; exact hinj (congrArg Subtype.val hab))
  simp only [Fintype.card_fin, Fintype.card_coe] at hle
  omega
