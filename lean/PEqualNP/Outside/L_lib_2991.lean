import PEqualNP.Defs
import Mathlib


namespace PEqualNP.Outside.L_lib_2991_aux

open scoped BigOperators Classical

private abbrev step3 (a b : Fin 3) : ℤ :=
  if (a.val + 1) % 3 = b.val then (1 : ℤ) else -1

private lemma step3_ne_mod3 (a b : Fin 3) (h : a ≠ b) :
    ((b.val : ℤ) - (a.val : ℤ) - step3 a b) % 3 = 0 := by
  fin_cases a <;> fin_cases b <;> simp_all [step3]

private lemma step3_abs_one (a b : Fin 3) : step3 a b = 1 ∨ step3 a b = -1 := by
  dsimp only [step3]; split_ifs <;> simp

private lemma step3_square (a b c d : Fin 3)
    (hab : a ≠ b) (hbc : b ≠ c) (hcd : c ≠ d) (hda : d ≠ a) :
    step3 a b + step3 b c = step3 a d + step3 d c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all [step3]

private lemma step3_symm_zero (a b : Fin 3) (h : a ≠ b) :
    step3 a b + step3 b a = 0 := by
  fin_cases a <;> fin_cases b <;> simp_all [step3]

private def mod3Fin (z : ℤ) : Fin 3 :=
  ⟨(z % 3).toNat, by
    have h1 : 0 ≤ z % 3 := Int.emod_nonneg z (by omega)
    have h2 : z % 3 < 3 := Int.emod_lt_of_pos z (by omega)
    omega⟩

private lemma mod3Fin_ne_of_diff_one {x y : ℤ} (h : y - x = 1 ∨ y - x = -1) :
    mod3Fin x ≠ mod3Fin y := by
  intro heq
  have hv : (x % 3).toNat = (y % 3).toNat := congrArg Fin.val heq
  have hx0 : 0 ≤ x % 3 := Int.emod_nonneg x (by omega)
  have hy0 : 0 ≤ y % 3 := Int.emod_nonneg y (by omega)
  have hm : x % 3 = y % 3 := by omega
  rcases h with h1 | h1 <;> omega

private lemma step3_mod3Fin {x y : ℤ} (h : y - x = 1 ∨ y - x = -1) :
    step3 (mod3Fin x) (mod3Fin y) = y - x := by
  dsimp only [step3, mod3Fin]
  have hx0 : 0 ≤ x % 3 := Int.emod_nonneg x (by omega)
  have hx3 : x % 3 < 3 := Int.emod_lt_of_pos x (by omega)
  have hy0 : 0 ≤ y % 3 := Int.emod_nonneg y (by omega)
  have hy3 : y % 3 < 3 := Int.emod_lt_of_pos y (by omega)
  rcases h with h1 | h1
  · have hc : ((x % 3).toNat + 1) % 3 = (y % 3).toNat := by omega
    rw [if_pos hc, h1]
  · have hc : ¬ ((x % 3).toNat + 1) % 3 = (y % 3).toNat := by omega
    rw [if_neg hc, h1]

-- Bounds on the vertical rise along a 2-column ladder of height h = 3*n
private lemma ladder_rise_bounds (n : ℕ) (hn : 1 ≤ n) (c0 c1 : ℕ → Fin 3)
    (hhor : ∀ j ≤ 3 * n, c0 j ≠ c1 j)
    (hv0 : ∀ j < 3 * n, c0 j ≠ c0 (j + 1))
    (hv1 : ∀ j < 3 * n, c1 j ≠ c1 (j + 1))
    (hb0 : c0 0 = 1) (hb1 : c1 0 = 0)
    (ht0 : c0 (3 * n) = 0) (ht1 : c1 (3 * n) = 1) :
    -(3 * (n : ℤ)) + 4 ≤ (∑ j ∈ Finset.range (3 * n), step3 (c1 j) (c1 (j + 1))) ∧
    (∑ j ∈ Finset.range (3 * n), step3 (c1 j) (c1 (j + 1))) ≤ 3 * (n : ℤ) - 2 := by
  let R1 : ℤ := ∑ j ∈ Finset.range (3 * n), step3 (c1 j) (c1 (j + 1))
  let R0 : ℤ := ∑ j ∈ Finset.range (3 * n), step3 (c0 j) (c0 (j + 1))
  change -(3 * (n : ℤ)) + 4 ≤ R1 ∧ R1 ≤ 3 * (n : ℤ) - 2
  have hsum_le : ∀ (g : ℕ → Fin 3) (L : ℕ),
      -(L : ℤ) ≤ (∑ j ∈ Finset.range L, step3 (g j) (g (j + 1))) ∧
      (∑ j ∈ Finset.range L, step3 (g j) (g (j + 1))) ≤ (L : ℤ) := by
    intro g L
    induction L with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      rcases step3_abs_one (g m) (g (m + 1)) with h1 | h1 <;> (rw [h1]; omega)
  have hmod : ∀ L : ℕ, L ≤ 3 * n →
      ((c1 L).val - (c1 0).val - (∑ j ∈ Finset.range L, step3 (c1 j) (c1 (j + 1)))) % 3 = 0 := by
    intro L
    induction L with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [Finset.sum_range_succ]
      have h1 := ih (by omega)
      have h2 := step3_ne_mod3 (c1 m) (c1 (m + 1)) (hv1 m (by omega))
      omega
  have hR1_mod : R1 % 3 = 1 := by
    have h1 := hmod (3 * n) le_rfl
    rw [hb1, ht1] at h1
    change ((1 : ℤ) - (0 : ℤ) - R1) % 3 = 0 at h1
    omega
  have hdiff : R1 - R0 = 2 := by
    have htele : ∀ L : ℕ, L ≤ 3 * n →
        (∑ j ∈ Finset.range L, step3 (c1 j) (c1 (j + 1))) -
        (∑ j ∈ Finset.range L, step3 (c0 j) (c0 (j + 1))) =
        step3 (c0 L) (c1 L) - step3 (c0 0) (c1 0) := by
      intro L
      induction L with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have h1 := ih (by omega)
        have hsq := step3_square (c0 m) (c1 m) (c1 (m + 1)) (c0 (m + 1))
          (hhor m (by omega)) (hv1 m (by omega)) (Ne.symm (hhor (m + 1) (by omega))) (Ne.symm (hv0 m (by omega)))
        linarith
    have h1 := htele (3 * n) le_rfl
    rw [hb0, hb1, ht0, ht1] at h1
    have hs1 : step3 (0 : Fin 3) (1 : Fin 3) = 1 := by decide
    have hs2 : step3 (1 : Fin 3) (0 : Fin 3) = -1 := by decide
    rw [hs1, hs2] at h1
    change R1 - R0 = 1 - (-1) at h1
    omega
  have hR1_b := hsum_le c1 (3 * n)
  have hR0_b := hsum_le c0 (3 * n)
  change -(3 * (n : ℤ)) ≤ R1 ∧ R1 ≤ 3 * (n : ℤ) at hR1_b
  change -(3 * (n : ℤ)) ≤ R0 ∧ R0 ≤ 3 * (n : ℤ) at hR0_b
  omega

-- Explicit 2-column ladder achieving rise = -3*n + 4 + 6*r for any 0 <= r < n
private def ladH1 (r j : ℕ) : ℤ :=
  if j ≤ 3 * r + 2 then (j : ℤ) else 2 * (3 * (r : ℤ) + 2) - (j : ℤ)

private def ladH0 (r j : ℕ) : ℤ :=
  if j = 0 then 1 else ladH1 r j - 1

private lemma ladH1_step (r j : ℕ) :
    ladH1 r (j + 1) - ladH1 r j = if j < 3 * r + 2 then 1 else -1 := by
  dsimp only [ladH1]
  split_ifs <;> omega

private lemma ladH0_step (r j : ℕ) :
    ladH0 r (j + 1) - ladH0 r j = 1 ∨ ladH0 r (j + 1) - ladH0 r j = -1 := by
  by_cases hj : j = 0
  · subst hj
    right
    dsimp only [ladH0, ladH1]
    rw [if_neg (by omega), if_pos (by omega), if_pos rfl]
    omega
  · have hne : j + 1 ≠ 0 := by omega
    dsimp only [ladH0]
    rw [if_neg hne, if_neg hj]
    have h1 := ladH1_step r j
    split_ifs at h1
    · left; omega
    · right; omega

private lemma ladH_hor (r j : ℕ) :
    ladH1 r j - ladH0 r j = 1 ∨ ladH1 r j - ladH0 r j = -1 := by
  dsimp only [ladH0, ladH1]
  split_ifs <;> first | (left; omega) | (right; omega)

private lemma lad_rise_eq (n r : ℕ) (hr : r < n) :
    (∑ j ∈ Finset.range (3 * n), step3 (mod3Fin (ladH1 r j)) (mod3Fin (ladH1 r (j + 1)))) =
      -(3 * (n : ℤ)) + 4 + 6 * (r : ℤ) := by
  have htele : ∀ L : ℕ,
      (∑ j ∈ Finset.range L, step3 (mod3Fin (ladH1 r j)) (mod3Fin (ladH1 r (j + 1)))) =
        ladH1 r L - ladH1 r 0 := by
    intro L
    induction L with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      have hst : ladH1 r (m + 1) - ladH1 r m = 1 ∨ ladH1 r (m + 1) - ladH1 r m = -1 := by
        rw [ladH1_step]; split_ifs <;> simp
      rw [step3_mod3Fin hst]
      ring
  rw [htele (3 * n)]
  dsimp only [ladH1]
  rw [if_pos (Nat.zero_le _), if_neg (by omega)]
  omega

private lemma lad_endpoints (n r : ℕ) (hr : r < n) :
    mod3Fin (ladH0 r 0) = 1 ∧ mod3Fin (ladH1 r 0) = 0 ∧
    mod3Fin (ladH0 r (3 * n)) = 0 ∧ mod3Fin (ladH1 r (3 * n)) = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Fin.ext; dsimp [mod3Fin, ladH0]
  · apply Fin.ext; dsimp [mod3Fin, ladH1]
  · apply Fin.ext; dsimp [mod3Fin, ladH0, ladH1]
    rw [if_neg (by omega), if_neg (by omega)]
    have h1 : (2 * (3 * (r : ℤ) + 2) - (3 * (n : ℤ)) - 1) % 3 = 0 := by omega
    rw [h1]; rfl
  · apply Fin.ext; dsimp [mod3Fin, ladH1]
    rw [if_neg (by omega)]
    have h1 : (2 * (3 * (r : ℤ) + 2) - (3 * (n : ℤ))) % 3 = 1 := by omega
    rw [h1]; rfl

-- Core equivalence: fits m (x) iff x is NOT bijective!
lemma fits_iff_not_bijective (k : ℕ) (x : Fin (2 * (k + 1)) → Fin (2 * (k + 1))) :
    let n := k + 1
    let p := 2 * n
    let h := 3 * n
    let bottom := fun (i : ℕ) => 1 + i * (h + 1)
    let Y := bottom p
    let live := fun (a y : ℕ) => ∀ i < p, ¬ (a = 2 ∧ bottom i < y ∧ y < bottom i + h)
    let ok := fun (f : Fin 5 → Fin (Y + 1) → Fin 3) (name : ℕ → ℕ) (t : ℕ) =>
      let c := fun (a y : ℕ) => f (Fin.ofNat 5 a) (Fin.ofNat (Y + 1) y)
      (∀ a ≤ 4, ∀ y ≤ Y,
        (¬ live a y → c a y = 0) ∧
        (live a y → (a < 4 → live (a + 1) y → c a y ≠ c (a + 1) y) ∧
          (y < Y → live a (y + 1) → c a y ≠ c a (y + 1)))) ∧
      (∀ a ≤ 4, a ≠ 2 →
        let b : Fin 3 := if a = 0 ∨ a = 4 then 1 else 0
        let u : Fin 3 := if a = 0 ∨ a = 4 then 0 else 1
        c a 0 = u ∧ c a Y = b ∧ ∀ i < p, c a (bottom i) = b ∧ c a (bottom i + h) = u) ∧
      (∀ i < p,
        let y := bottom i
        let rise :=
          (∑ a ∈ Finset.range 2, (step3 (c (1 + a) y) (c (2 + a) y) -
            step3 (c (1 + a) (y + h)) (c (2 + a) (y + h)))) +
          (∑ j ∈ Finset.range h, (step3 (c 3 (y + j)) (c 3 (y + j + 1)) -
            step3 (c 1 (y + j)) (c 1 (y + j + 1))))
        rise % (6 * (p : ℤ)) = (6 * ((n : ℤ) - (name i : ℤ) + (t : ℤ))) % (6 * (p : ℤ)))
    (∃ (f : Fin 5 → Fin (Y + 1) → Fin 3) (t : Fin p), ok f (fun i => (x (Fin.ofNat p i)).val) t.val) ↔
      ¬ Function.Bijective x := by
  intro n p h bottom Y live ok
  constructor
  · rintro ⟨f, t, hloc, hbd, hrise⟩ hbij
    rcases hbij.2 t with ⟨i0, hi0⟩
    have hi0_lt : i0.val < p := i0.isLt
    let c := fun (a y : ℕ) => f (Fin.ofNat 5 a) (Fin.ofNat (Y + 1) y)
    let y0 := bottom i0.val
    have hlive_side : ∀ (a : ℕ) (y : ℕ), a ≠ 2 → live a y := fun a y ha i _ h => ha h.1
    have hy0_le : y0 + h ≤ Y := by
      dsimp only [Y, y0, bottom, h]
      have : i0.val + 1 ≤ p := by omega
      nlinarith
    have hhor_sum_zero : ∀ y, y ≤ Y → live 2 y → c 1 y = c 3 y →
        (∑ a ∈ Finset.range 2, step3 (c (1 + a) y) (c (2 + a) y)) = 0 := by
      intro y hy hl2 h13
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      have h12 : c 1 y ≠ c 2 y := ((hloc 1 (by omega) y hy).2 (hlive_side 1 y (by omega))).1 (by omega) hl2
      rw [← h13]
      exact step3_symm_zero (c 1 y) (c 2 y) h12
    have hlive_bot : live 2 y0 := by
      intro j _ ⟨_, h1, h2⟩
      dsimp only [y0, bottom] at h1 h2
      by_cases hji : j = i0.val
      · subst hji; omega
      · by_cases hlt : j < i0.val
        · have : j + 1 ≤ i0.val := by omega
          nlinarith
        · have : i0.val + 1 ≤ j := by omega
          nlinarith
    have hlive_top : live 2 (y0 + h) := by
      intro j _ ⟨_, h1, h2⟩
      dsimp only [y0, bottom] at h1 h2
      by_cases hji : j = i0.val
      · subst hji; omega
      · by_cases hlt : j < i0.val
        · have : j + 1 ≤ i0.val := by omega
          nlinarith
        · have : i0.val + 1 ≤ j := by omega
          nlinarith
    have hL1 := ladder_rise_bounds n (by dsimp [n]; omega)
      (fun j => c 0 (y0 + j)) (fun j => c 1 (y0 + j))
      (fun j hj => ((hloc 0 (by omega) (y0 + j) (by dsimp [h] at hy0_le; omega)).2
        (hlive_side 0 _ (by omega))).1 (by omega) (hlive_side 1 _ (by omega)))
      (fun j hj => ((hloc 0 (by omega) (y0 + j) (by dsimp [h] at hy0_le; omega)).2
        (hlive_side 0 _ (by omega))).2 (by dsimp [h] at hy0_le; omega) (hlive_side 0 _ (by omega)))
      (fun j hj => ((hloc 1 (by omega) (y0 + j) (by dsimp [h] at hy0_le; omega)).2
        (hlive_side 1 _ (by omega))).2 (by dsimp [h] at hy0_le; omega) (hlive_side 1 _ (by omega)))
      (by simpa [y0, c] using ((hbd 0 (by omega) (by omega)).2.2 i0.val hi0_lt).1)
      (by simpa [y0, c] using ((hbd 1 (by omega) (by omega)).2.2 i0.val hi0_lt).1)
      (by simpa [y0, h, c] using ((hbd 0 (by omega) (by omega)).2.2 i0.val hi0_lt).2)
      (by simpa [y0, h, c] using ((hbd 1 (by omega) (by omega)).2.2 i0.val hi0_lt).2)
    have hL3 := ladder_rise_bounds n (by dsimp [n]; omega)
      (fun j => c 4 (y0 + j)) (fun j => c 3 (y0 + j))
      (fun j hj => Ne.symm (((hloc 3 (by omega) (y0 + j) (by dsimp [h] at hy0_le; omega)).2
        (hlive_side 3 _ (by omega))).1 (by omega) (hlive_side 4 _ (by omega))))
      (fun j hj => ((hloc 4 (by omega) (y0 + j) (by dsimp [h] at hy0_le; omega)).2
        (hlive_side 4 _ (by omega))).2 (by dsimp [h] at hy0_le; omega) (hlive_side 4 _ (by omega)))
      (fun j hj => ((hloc 3 (by omega) (y0 + j) (by dsimp [h] at hy0_le; omega)).2
        (hlive_side 3 _ (by omega))).2 (by dsimp [h] at hy0_le; omega) (hlive_side 3 _ (by omega)))
      (by simpa [y0, c] using ((hbd 4 (by omega) (by omega)).2.2 i0.val hi0_lt).1)
      (by simpa [y0, c] using ((hbd 3 (by omega) (by omega)).2.2 i0.val hi0_lt).1)
      (by simpa [y0, h, c] using ((hbd 4 (by omega) (by omega)).2.2 i0.val hi0_lt).2)
      (by simpa [y0, h, c] using ((hbd 3 (by omega) (by omega)).2.2 i0.val hi0_lt).2)
    have hris := hrise i0.val hi0_lt
    dsimp only at hris
    have hof : Fin.ofNat p i0.val = i0 := Fin.ext (by simp [Fin.ofNat, Nat.mod_eq_of_lt hi0_lt])
    rw [hof, hi0] at hris
    have hc13_bot : c 1 y0 = c 3 y0 := by
      have h1 := ((hbd 1 (by omega) (by omega)).2.2 i0.val hi0_lt).1
      have h3 := ((hbd 3 (by omega) (by omega)).2.2 i0.val hi0_lt).1
      simpa [y0, c] using h1.trans h3.symm
    have hc13_top : c 1 (y0 + h) = c 3 (y0 + h) := by
      have h1 := ((hbd 1 (by omega) (by omega)).2.2 i0.val hi0_lt).2
      have h3 := ((hbd 3 (by omega) (by omega)).2.2 i0.val hi0_lt).2
      simpa [y0, c] using h1.trans h3.symm
    have hhor0 : (∑ a ∈ Finset.range 2, (step3 (c (1 + a) y0) (c (2 + a) y0) -
        step3 (c (1 + a) (y0 + h)) (c (2 + a) (y0 + h)))) = 0 := by
      rw [Finset.sum_sub_distrib, hhor_sum_zero y0 (by omega) hlive_bot hc13_bot,
        hhor_sum_zero (y0 + h) hy0_le hlive_top hc13_top, sub_self]
    change ((∑ a ∈ Finset.range 2, (step3 (c (1 + a) y0) (c (2 + a) y0) -
        step3 (c (1 + a) (y0 + h)) (c (2 + a) (y0 + h)))) +
        (∑ j ∈ Finset.range h, (step3 (c 3 (y0 + j)) (c 3 (y0 + j + 1)) -
        step3 (c 1 (y0 + j)) (c 1 (y0 + j + 1))))) % (6 * (p : ℤ)) =
        (6 * ((n : ℤ) - (t.val : ℤ) + (t.val : ℤ))) % (6 * (p : ℤ)) at hris
    rw [hhor0, zero_add, Finset.sum_sub_distrib] at hris
    have hsub : (n : ℤ) - (t.val : ℤ) + (t.val : ℤ) = (n : ℤ) := by ring
    rw [hsub] at hris
    have hr_small : -(6 * (n : ℤ) - 6) ≤
        (∑ j ∈ Finset.range h, step3 (c 3 (y0 + j)) (c 3 (y0 + j + 1))) -
        (∑ j ∈ Finset.range h, step3 (c 1 (y0 + j)) (c 1 (y0 + j + 1))) ∧
        (∑ j ∈ Finset.range h, step3 (c 3 (y0 + j)) (c 3 (y0 + j + 1))) -
        (∑ j ∈ Finset.range h, step3 (c 1 (y0 + j)) (c 1 (y0 + j + 1))) ≤ 6 * (n : ℤ) - 6 := by
      dsimp only [h]
      have h1 := hL1; have h3 := hL3
      have heq1 : (∑ j ∈ Finset.range (3 * n), step3 (c 1 (y0 + j)) (c 1 (y0 + j + 1))) =
          (∑ j ∈ Finset.range (3 * n), step3 (c 1 (y0 + j)) (c 1 (y0 + (j + 1)))) := by
        refine Finset.sum_congr rfl (fun j _ => by rw [show y0 + j + 1 = y0 + (j + 1) by omega])
      have heq3 : (∑ j ∈ Finset.range (3 * n), step3 (c 3 (y0 + j)) (c 3 (y0 + j + 1))) =
          (∑ j ∈ Finset.range (3 * n), step3 (c 3 (y0 + j)) (c 3 (y0 + (j + 1)))) := by
        refine Finset.sum_congr rfl (fun j _ => by rw [show y0 + j + 1 = y0 + (j + 1) by omega])
      rw [heq1, heq3]
      omega
    have h6p : (6 * (p : ℤ)) = 12 * (n : ℤ) := by dsimp [p]; omega
    rw [h6p] at hris
    have h6n_mod : (6 * (n : ℤ)) % (12 * (n : ℤ)) = 6 * (n : ℤ) :=
      Int.emod_eq_of_lt (by dsimp [n]; omega) (by dsimp [n]; omega)
    rw [h6n_mod] at hris
    set R := (∑ j ∈ Finset.range h, step3 (c 3 (y0 + j)) (c 3 (y0 + j + 1))) -
      (∑ j ∈ Finset.range h, step3 (c 1 (y0 + j)) (c 1 (y0 + j + 1)))
    by_cases hR0 : 0 ≤ R
    · have hmod : R % (12 * (n : ℤ)) = R :=
        Int.emod_eq_of_lt hR0 (by dsimp [n] at *; omega)
      rw [hmod] at hris
      dsimp [n] at *; omega
    · have hmod : R % (12 * (n : ℤ)) = R + 12 * (n : ℤ) := by
        rw [← Int.add_emod_right R (12 * (n : ℤ))]
        exact Int.emod_eq_of_lt (by dsimp [n] at *; omega) (by dsimp [n] at *; omega)
      rw [hmod] at hris
      dsimp [n] at *; omega
  · -- (←): If x is not bijective, pick a missing t : Fin p and construct f explicitly!
    intro hnbij
    have hnsurj : ¬ Function.Surjective x := fun hsurj =>
      hnbij (Finite.surjective_iff_bijective.mp hsurj)
    have ht_ex : ∃ t : Fin p, ∀ i : Fin p, x i ≠ t := by
      by_contra hall
      push Not at hall
      exact hnsurj hall
    rcases ht_ex with ⟨t, ht_miss⟩
    let dOf : ℕ → ℕ := fun i => (n + p + t.val - (x (Fin.ofNat p i)).val) % p
    let r1Of : ℕ → ℕ := fun i => if dOf i < n then 0 else p - dOf i
    let r3Of : ℕ → ℕ := fun i => if dOf i < n then dOf i else 0
    have hd_ne_n : ∀ i : ℕ, dOf i ≠ n := by
      intro i heq
      have hxlt : (x (Fin.ofNat p i)).val < p := (x (Fin.ofNat p i)).isLt
      have htlt : t.val < p := t.isLt
      have hp2n : p = 2 * n := rfl
      have hval : (x (Fin.ofNat p i)).val = t.val := by
        dsimp only [dOf] at heq
        set a := (x (Fin.ofNat p i)).val
        by_cases h1 : n + p + t.val - a < p
        · rw [Nat.mod_eq_of_lt h1] at heq; omega
        · by_cases h2 : n + p + t.val - a < 2 * p
          · have hsub : n + p + t.val - a = p + (n + p + t.val - a - p) := by omega
            rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at heq
            omega
          · have hsub : n + p + t.val - a = 2 * p + (n + p + t.val - a - 2 * p) := by omega
            have hlt2 : n + p + t.val - a - 2 * p < p := by omega
            rw [hsub, show 2 * p + (n + p + t.val - a - 2 * p) = p * 2 + (n + p + t.val - a - 2 * p) by ring,
              Nat.mul_add_mod, Nat.mod_eq_of_lt hlt2] at heq
            omega
      exact ht_miss (Fin.ofNat p i) (Fin.ext hval)
    have hr1_lt : ∀ i : ℕ, r1Of i < n := by
      intro i; dsimp only [r1Of]
      have h1 : dOf i < p := Nat.mod_lt _ (by dsimp [p, n]; omega)
      have h2 := hd_ne_n i
      split_ifs <;> (dsimp [p, n] at *; omega)
    have hr3_lt : ∀ i : ℕ, r3Of i < n := by
      intro i; dsimp only [r3Of]
      split_ifs <;> (dsimp [n] at *; omega)
    -- Define the explicit grid coloring col : ℕ → ℕ → Fin 3
    let col : ℕ → ℕ → Fin 3 := fun a y =>
      if y = 0 then (if a = 0 ∨ a = 4 then 0 else if a = 2 then 2 else 1)
      else if y = Y then (if a = 0 ∨ a = 4 then 1 else if a = 2 then 1 else 0)
      else
        let i := (y - 1) / (h + 1)
        let j := (y - 1) % (h + 1)
        if a = 0 then mod3Fin (ladH0 (r1Of i) j)
        else if a = 1 then mod3Fin (ladH1 (r1Of i) j)
        else if a = 2 then (if j = 0 then 1 else if j = h then 2 else 0)
        else if a = 3 then mod3Fin (ladH1 (r3Of i) j)
        else mod3Fin (ladH0 (r3Of i) j)
    let f : Fin 5 → Fin (Y + 1) → Fin 3 := fun a y => col a.val y.val
    have hc_eq : ∀ a ≤ 4, ∀ y ≤ Y, f (Fin.ofNat 5 a) (Fin.ofNat (Y + 1) y) = col a y := by
      intro a ha y hy
      dsimp only [f, Fin.ofNat]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hcol_bot : ∀ i < p, ∀ a ≤ 4,
        col a (bottom i) = (if a = 0 ∨ a = 4 then 1 else if a = 2 then 1 else 0) := by
      intro i hi a ha
      have h1 : bottom i ≠ 0 := by dsimp [bottom]; omega
      have h2 : bottom i ≠ Y := by dsimp [bottom, Y]; nlinarith
      have hdiv : (bottom i - 1) / (h + 1) = i := by
        dsimp [bottom]; rw [Nat.add_sub_cancel_left]; exact Nat.mul_div_cancel i (by omega)
      have hmod : (bottom i - 1) % (h + 1) = 0 := by
        dsimp [bottom]; rw [Nat.add_sub_cancel_left]; exact Nat.mul_mod_left i (h + 1)
      dsimp only [col]
      rw [if_neg h1, if_neg h2, hdiv, hmod]
      have ep1 := lad_endpoints n (r1Of i) (hr1_lt i)
      have ep3 := lad_endpoints n (r3Of i) (hr3_lt i)
      have : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> simp [ep1.1, ep1.2.1, ep3.1, ep3.2.1]
    have hcol_top : ∀ i < p, ∀ a ≤ 4,
        col a (bottom i + h) = (if a = 0 ∨ a = 4 then 0 else if a = 2 then 2 else 1) := by
      intro i hi a ha
      have h1 : bottom i + h ≠ 0 := by dsimp [bottom]; omega
      have h2 : bottom i + h ≠ Y := by
        dsimp [bottom, Y]
        have : i + 1 ≤ p := by omega
        nlinarith
      have hdiv : (bottom i + h - 1) / (h + 1) = i := by
        have heq : bottom i + h - 1 = i * (h + 1) + h := by dsimp [bottom]; omega
        rw [heq, mul_comm i (h + 1), Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
      have hmod : (bottom i + h - 1) % (h + 1) = h := by
        have heq : bottom i + h - 1 = i * (h + 1) + h := by dsimp [bottom]; omega
        rw [heq, mul_comm i (h + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      dsimp only [col]
      rw [if_neg h1, if_neg h2, hdiv, hmod]
      have ep1 := lad_endpoints n (r1Of i) (hr1_lt i)
      have ep3 := lad_endpoints n (r3Of i) (hr3_lt i)
      have : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl
      · simp [h, ep1.2.2.1]
      · simp [h, ep1.2.2.2]
      · have hh0 : h ≠ 0 := by dsimp [h, n]; omega
        simp [hh0]
      · simp [h, ep3.2.2.2]
      · simp [h, ep3.2.2.1]
    have hcol_hole : ∀ i < p, ∀ j ≤ h,
        col 0 (bottom i + j) = mod3Fin (ladH0 (r1Of i) j) ∧
        col 1 (bottom i + j) = mod3Fin (ladH1 (r1Of i) j) ∧
        col 2 (bottom i + j) = (if j = 0 then 1 else if j = h then 2 else 0) ∧
        col 3 (bottom i + j) = mod3Fin (ladH1 (r3Of i) j) ∧
        col 4 (bottom i + j) = mod3Fin (ladH0 (r3Of i) j) := by
      intro i hi j hj
      have h1 : bottom i + j ≠ 0 := by dsimp [bottom]; omega
      have h2 : bottom i + j ≠ Y := by
        intro heq
        dsimp [bottom, Y] at heq
        have hi1 : i + 1 ≤ p := by omega
        nlinarith
      have hdiv : (bottom i + j - 1) / (h + 1) = i := by
        have heq : bottom i + j - 1 = i * (h + 1) + j := by dsimp [bottom]; omega
        rw [heq, mul_comm i (h + 1), Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
      have hmod : (bottom i + j - 1) % (h + 1) = j := by
        have heq : bottom i + j - 1 = i * (h + 1) + j := by dsimp [bottom]; omega
        rw [heq, mul_comm i (h + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hbot0 : bottom i ≠ 0 := by dsimp [bottom]; omega
      dsimp only [col]
      simp [hbot0, h2, hdiv, hmod]
    refine ⟨f, t, ?_, ?_, ?_⟩
    · -- Local properness + zero on holes
      intro a ha y hy
      dsimp only
      rw [hc_eq a ha y hy]
      constructor
      · intro hnot
        have hnot' : ∃ i < p, a = 2 ∧ bottom i < y ∧ y < bottom i + h := by
          dsimp only [live] at hnot; push Not at hnot; exact hnot
        rcases hnot' with ⟨i, hi, rfl, h1, h2⟩
        let j := y - bottom i
        have hyj : y = bottom i + j := by omega
        rw [hyj, (hcol_hole i hi j (by omega)).2.2.1]
        rw [if_neg (by omega), if_neg (by omega)]
      · intro hlv
        constructor
        · intro ha4 hlv_r
          rw [hc_eq (a + 1) (by omega) y hy]
          by_cases hy0 : y = 0
          · subst hy0; dsimp only [col]
            have : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
            rcases this with rfl | rfl | rfl | rfl <;> simp
          · by_cases hyY : y = Y
            · subst hyY; dsimp only [col]
              have hY0 : Y ≠ 0 := by dsimp [Y, bottom]; omega
              have : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
              rcases this with rfl | rfl | rfl | rfl <;> simp [hY0]
            · let i := (y - 1) / (h + 1)
              let j := (y - 1) % (h + 1)
              have hi_lt : i < p := by
                have hylt : y - 1 < p * (h + 1) := by dsimp [Y, bottom] at hy hyY; omega
                exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hylt)
              have hj_le : j ≤ h := by
                have := Nat.mod_lt (y - 1) (by omega : 0 < h + 1); omega
              have hy_eq : y = bottom i + j := by
                dsimp only [bottom, i, j]
                have hdm := Nat.div_add_mod (y - 1) (h + 1)
                rw [mul_comm] at hdm
                omega
              have hh := hcol_hole i hi_lt j hj_le
              rw [hy_eq]
              have : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
              rcases this with rfl | rfl | rfl | rfl
              · rw [hh.1, hh.2.1]; exact mod3Fin_ne_of_diff_one (ladH_hor (r1Of i) j)
              · -- (1, 2) live => j = 0 or j = h
                have hj0h : j = 0 ∨ j = h := by
                  by_contra hmid
                  exact hlv_r i hi_lt ⟨rfl, by omega, by omega⟩
                rcases hj0h with hj0 | hjh
                · rw [hj0, add_zero, hcol_bot i hi_lt 1 (by omega), hcol_bot i hi_lt 2 (by omega)]; simp
                · rw [hjh, hcol_top i hi_lt 1 (by omega), hcol_top i hi_lt 2 (by omega)]; simp
              · -- (2, 3) live => j = 0 or j = h
                have hj0h : j = 0 ∨ j = h := by
                  by_contra hmid
                  exact hlv i hi_lt ⟨rfl, by omega, by omega⟩
                rcases hj0h with hj0 | hjh
                · rw [hj0, add_zero, hcol_bot i hi_lt 2 (by omega), hcol_bot i hi_lt 3 (by omega)]; simp
                · rw [hjh, hcol_top i hi_lt 2 (by omega), hcol_top i hi_lt 3 (by omega)]; simp
              · rw [hh.2.2.2.1, hh.2.2.2.2]
                exact (mod3Fin_ne_of_diff_one (ladH_hor (r3Of i) j)).symm
        · intro hyY hlv_u
          rw [hc_eq a ha (y + 1) (by omega)]
          by_cases hy0 : y = 0
          · subst hy0
            have h1b : (0 + 1 : ℕ) = bottom 0 := by dsimp [bottom]; omega
            rw [h1b, hcol_bot 0 (by dsimp [p, n]; omega) a ha]
            dsimp only [col]
            have : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
            rcases this with rfl | rfl | rfl | rfl | rfl <;> simp
          · let i := (y - 1) / (h + 1)
            let j := (y - 1) % (h + 1)
            have hi_lt : i < p := by
              have hylt : y - 1 < p * (h + 1) := by dsimp [Y, bottom] at hyY; omega
              exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hylt)
            have hj_le : j ≤ h := by
              have := Nat.mod_lt (y - 1) (by omega : 0 < h + 1); omega
            have hy_eq : y = bottom i + j := by
              dsimp only [bottom, i, j]
              have hdm := Nat.div_add_mod (y - 1) (h + 1)
              rw [mul_comm] at hdm
              omega
            by_cases hjh : j = h
            · -- Transition from top of hole i to bottom of hole i+1 (or Y)
              rw [hy_eq, hjh, hcol_top i hi_lt a ha]
              by_cases hilast : i + 1 = p
              · have hy1Y : bottom i + h + 1 = Y := by
                  dsimp [bottom, Y]; rw [← hilast]; ring
                rw [hy1Y]; dsimp only [col]
                have hY0 : Y ≠ 0 := by dsimp [Y, bottom]; omega
                have : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
                rcases this with rfl | rfl | rfl | rfl | rfl <;> simp [hY0]
              · have hy1b : bottom i + h + 1 = bottom (i + 1) := by dsimp [bottom]; ring
                rw [hy1b, hcol_bot (i + 1) (by omega) a ha]
                have : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
                rcases this with rfl | rfl | rfl | rfl | rfl <;> simp
            · -- Inside hole i: j < h
              have hjlt : j < h := by omega
              rw [hy_eq, show bottom i + j + 1 = bottom i + (j + 1) by omega]
              have hh1 := hcol_hole i hi_lt j (by omega)
              have hh2 := hcol_hole i hi_lt (j + 1) (by omega)
              have : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
              rcases this with rfl | rfl | rfl | rfl | rfl
              · rw [hh1.1, hh2.1]; exact mod3Fin_ne_of_diff_one (ladH0_step (r1Of i) j)
              · rw [hh1.2.1, hh2.2.1]
                exact mod3Fin_ne_of_diff_one (by rw [ladH1_step]; split_ifs <;> simp)
              · exfalso
                by_cases hj0 : j = 0
                · exact hlv_u i hi_lt ⟨rfl, by omega, by dsimp [h, n] at *; omega⟩
                · exact hlv i hi_lt ⟨rfl, by omega, by omega⟩
              · rw [hh1.2.2.2.1, hh2.2.2.2.1]
                exact mod3Fin_ne_of_diff_one (by rw [ladH1_step]; split_ifs <;> simp)
              · rw [hh1.2.2.2.2, hh2.2.2.2.2]; exact mod3Fin_ne_of_diff_one (ladH0_step (r3Of i) j)
    · -- Boundary values
      intro a ha ha2
      dsimp only
      refine ⟨?_, ?_, ?_⟩
      · rw [hc_eq a ha 0 (Nat.zero_le _)]; dsimp only [col]; simp [ha2]
      · rw [hc_eq a ha Y le_rfl]; dsimp only [col]
        have hY0 : Y ≠ 0 := by dsimp [Y, bottom]; omega
        simp [hY0, ha2]
      · intro i hi
        refine ⟨?_, ?_⟩
        · have hle : bottom i ≤ Y := by dsimp [Y, bottom]; nlinarith
          rw [hc_eq a ha (bottom i) hle, hcol_bot i hi a ha]; simp [ha2]
        · have hle : bottom i + h ≤ Y := by
            dsimp [Y, bottom]
            have hi1 : i + 1 ≤ p := by omega
            nlinarith
          rw [hc_eq a ha (bottom i + h) hle, hcol_top i hi a ha]; simp [ha2]
    · -- Hole rise equation
      intro i hi
      let y0 := bottom i
      have hy0_le : y0 + h ≤ Y := by
        dsimp [Y, y0, bottom]
        have hi1 : i + 1 ≤ p := by omega
        nlinarith
      have hhor_bot : (∑ a ∈ Finset.range 2, step3 (f (Fin.ofNat 5 (1 + a)) (Fin.ofNat (Y + 1) y0))
          (f (Fin.ofNat 5 (2 + a)) (Fin.ofNat (Y + 1) y0))) = 0 := by
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        rw [hc_eq 1 (by omega) y0 (by omega), hc_eq 2 (by omega) y0 (by omega), hc_eq 3 (by omega) y0 (by omega)]
        rw [hcol_bot i hi 1 (by omega), hcol_bot i hi 2 (by omega), hcol_bot i hi 3 (by omega)]
        decide
      have hhor_top : (∑ a ∈ Finset.range 2, step3 (f (Fin.ofNat 5 (1 + a)) (Fin.ofNat (Y + 1) (y0 + h)))
          (f (Fin.ofNat 5 (2 + a)) (Fin.ofNat (Y + 1) (y0 + h)))) = 0 := by
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        rw [hc_eq 1 (by omega) (y0 + h) hy0_le, hc_eq 2 (by omega) (y0 + h) hy0_le, hc_eq 3 (by omega) (y0 + h) hy0_le]
        rw [hcol_top i hi 1 (by omega), hcol_top i hi 2 (by omega), hcol_top i hi 3 (by omega)]
        decide
      have hhor_zero : (∑ a ∈ Finset.range 2,
          (step3 (f (Fin.ofNat 5 (1 + a)) (Fin.ofNat (Y + 1) y0)) (f (Fin.ofNat 5 (2 + a)) (Fin.ofNat (Y + 1) y0)) -
           step3 (f (Fin.ofNat 5 (1 + a)) (Fin.ofNat (Y + 1) (y0 + h))) (f (Fin.ofNat 5 (2 + a)) (Fin.ofNat (Y + 1) (y0 + h))))) = 0 := by
        rw [Finset.sum_sub_distrib, hhor_bot, hhor_top, sub_self]
      have hv1 : (∑ j ∈ Finset.range h,
          step3 (f (Fin.ofNat 5 1) (Fin.ofNat (Y + 1) (y0 + j)))
                (f (Fin.ofNat 5 1) (Fin.ofNat (Y + 1) (y0 + j + 1)))) =
          -(3 * (n : ℤ)) + 4 + 6 * (r1Of i : ℤ) := by
        have hcon : (∑ j ∈ Finset.range h,
            step3 (f (Fin.ofNat 5 1) (Fin.ofNat (Y + 1) (y0 + j)))
                  (f (Fin.ofNat 5 1) (Fin.ofNat (Y + 1) (y0 + j + 1)))) =
            (∑ j ∈ Finset.range (3 * n), step3 (mod3Fin (ladH1 (r1Of i) j)) (mod3Fin (ladH1 (r1Of i) (j + 1)))) := by
          dsimp only [h]
          refine Finset.sum_congr rfl ?_
          intro j hj
          have hjlt := Finset.mem_range.mp hj
          rw [hc_eq 1 (by omega) (y0 + j) (by dsimp [h] at hy0_le; omega),
            hc_eq 1 (by omega) (y0 + j + 1) (by dsimp [h] at hy0_le; omega),
            (hcol_hole i hi j (by dsimp [h]; omega)).2.1]
          have hadd : y0 + j + 1 = bottom i + (j + 1) := by dsimp [y0]; omega
          rw [hadd, (hcol_hole i hi (j + 1) (by dsimp [h]; omega)).2.1]
        rw [hcon]; exact lad_rise_eq n (r1Of i) (hr1_lt i)
      have hv3 : (∑ j ∈ Finset.range h,
          step3 (f (Fin.ofNat 5 3) (Fin.ofNat (Y + 1) (y0 + j)))
                (f (Fin.ofNat 5 3) (Fin.ofNat (Y + 1) (y0 + j + 1)))) =
          -(3 * (n : ℤ)) + 4 + 6 * (r3Of i : ℤ) := by
        have hcon : (∑ j ∈ Finset.range h,
            step3 (f (Fin.ofNat 5 3) (Fin.ofNat (Y + 1) (y0 + j)))
                  (f (Fin.ofNat 5 3) (Fin.ofNat (Y + 1) (y0 + j + 1)))) =
            (∑ j ∈ Finset.range (3 * n), step3 (mod3Fin (ladH1 (r3Of i) j)) (mod3Fin (ladH1 (r3Of i) (j + 1)))) := by
          dsimp only [h]
          refine Finset.sum_congr rfl ?_
          intro j hj
          have hjlt := Finset.mem_range.mp hj
          rw [hc_eq 3 (by omega) (y0 + j) (by dsimp [h] at hy0_le; omega),
            hc_eq 3 (by omega) (y0 + j + 1) (by dsimp [h] at hy0_le; omega),
            (hcol_hole i hi j (by dsimp [h]; omega)).2.2.2.1]
          have hadd : y0 + j + 1 = bottom i + (j + 1) := by dsimp [y0]; omega
          rw [hadd, (hcol_hole i hi (j + 1) (by dsimp [h]; omega)).2.2.2.1]
        rw [hcon]; exact lad_rise_eq n (r3Of i) (hr3_lt i)
      dsimp only
      rw [show bottom i = y0 from rfl, hhor_zero, zero_add, Finset.sum_sub_distrib, hv3, hv1]
      have hdiff_dvd : (p : ℤ) ∣ (((r3Of i : ℤ) - (r1Of i : ℤ)) - ((n : ℤ) - ((x (Fin.ofNat p i)).val : ℤ) + (t.val : ℤ))) := by
        have hxlt : (x (Fin.ofNat p i)).val < p := (x (Fin.ofNat p i)).isLt
        have hdlt : dOf i < p := Nat.mod_lt _ (by dsimp [p, n]; omega)
        let M := n + p + t.val - (x (Fin.ofNat p i)).val
        have hM_eq : (M : ℤ) = (p : ℤ) + ((n : ℤ) - ((x (Fin.ofNat p i)).val : ℤ) + (t.val : ℤ)) := by
          dsimp only [M]; omega
        have hdiv_mod : (dOf i : ℤ) + (p : ℤ) * ((M / p : ℕ) : ℤ) = (M : ℤ) := by
          dsimp only [dOf, M]
          have := Nat.div_add_mod (n + p + t.val - (x (Fin.ofNat p i)).val) p
          omega
        dsimp only [r3Of, r1Of]
        split_ifs with hlt
        · refine ⟨1 - ((M / p : ℕ) : ℤ), ?_⟩
          have hexp : (p : ℤ) * (1 - ((M / p : ℕ) : ℤ)) = (p : ℤ) - (p : ℤ) * ((M / p : ℕ) : ℤ) := by ring
          rw [hexp]; simp only [Nat.cast_zero]; linarith
        · refine ⟨- ((M / p : ℕ) : ℤ), ?_⟩
          have hsub : ((p - dOf i : ℕ) : ℤ) = (p : ℤ) - (dOf i : ℤ) := by omega
          have hexp : (p : ℤ) * (- ((M / p : ℕ) : ℤ)) = -((p : ℤ) * ((M / p : ℕ) : ℤ)) := by ring
          rw [hexp, hsub]; simp only [Nat.cast_zero]; linarith
      have h6eq : -(3 * (n : ℤ)) + 4 + 6 * (r3Of i : ℤ) - (-(3 * (n : ℤ)) + 4 + 6 * (r1Of i : ℤ)) =
          6 * ((r3Of i : ℤ) - (r1Of i : ℤ)) := by ring
      rw [h6eq]
      rcases hdiff_dvd with ⟨q0, hq0⟩
      rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
      exact Int.emod_eq_zero_of_dvd ⟨q0, by linarith⟩


end PEqualNP.Outside.L_lib_2991_aux

namespace PEqualNP.Outside.L_lib_2991_aux
open Finset
open scoped Classical
variable {α : Type*} [DecidableEq α]

def shapes (B : Finset (List α)) (i : ℕ) := B.image fun w => (w.take i).toFinset

def prefixes (B : Finset (List α)) (i : ℕ) := B.image (List.take i)

def bucket (B : Finset (List α)) (i : ℕ) (S : Finset α) :=
  (prefixes B i).filter fun w => w.toFinset = S

lemma shape_card {B : Finset (List α)} {n i : ℕ} (hi : i ≤ n)
    (hwords : ∀ w ∈ B, w.length = n ∧ w.Nodup) {S : Finset α} (hs : S ∈ shapes B i) :
    S.card = i := by
  obtain ⟨w, hw, rfl⟩ := mem_image.mp hs
  rw [List.toFinset_card_of_nodup ((hwords w hw).2.take), List.length_take, (hwords w hw).1, Nat.min_eq_left hi]

lemma common_next {A B C D : Finset α} {i : ℕ} (ha : A.card = i) (hb : B.card = i)
    (hc : C.card = i+1) (hd : D.card = i+1) (hne : A ≠ B)
    (hac : A ⊆ C) (hbc : B ⊆ C) (had : A ⊆ D) (hbd : B ⊆ D) : C = D := by
  have hn : ¬ B ⊆ A := fun h => hne ((eq_of_subset_of_card_le h (by omega)).symm)
  have hlt : A ⊂ A ∪ B := Finset.ssubset_iff_subset_ne.mpr ⟨subset_union_left, by
    intro h
    exact hn (h ▸ subset_union_right)⟩
  have hcard := card_lt_card hlt
  have eC := eq_of_subset_of_card_le (union_subset hac hbc) (by omega)
  have eD := eq_of_subset_of_card_le (union_subset had hbd) (by omega)
  exact eC.symm.trans eD

lemma prefix_split {B : Finset (List α)} {n i : ℕ} (hi : i < n)
    (hw : ∀ w ∈ B, w.length = n ∧ w.Nodup)
    {v : List α} (hv : v ∈ prefixes B (i+1)) :
    ∃ u ∈ prefixes B i, ∃ a ∉ u, v = u ++ [a] := by
  obtain ⟨w, hm, rfl⟩ := mem_image.mp hv
  have hik : i < w.length := by rw [(hw w hm).1]; omega
  refine ⟨w.take i, mem_image_of_mem _ hm, w[i], ?_, ?_⟩
  · have h := ((hw w hm).2.take (i := i+1))
    change (w.take (i+1)).Nodup at h
    rw [List.take_succ_eq_append_getElem hik, List.nodup_append] at h
    exact fun ha => h.2.2 _ ha _ (by simp) rfl
  · exact List.take_succ_eq_append_getElem hik

lemma take_inj_bucket {B : Finset (List α)} {n i : ℕ} (hi : i < n)
    (hw : ∀ w ∈ B, w.length = n ∧ w.Nodup) (S : Finset α)
    {v w : List α} (hv : v ∈ bucket B (i+1) S) (hw' : w ∈ bucket B (i+1) S)
    (he : v.take i = w.take i) : v = w := by
  obtain ⟨hv, hs⟩ := mem_filter.mp hv
  obtain ⟨hw', ht⟩ := mem_filter.mp hw'
  obtain ⟨u, hu, a, ha, rfl⟩ := prefix_split hi hw hv
  obtain ⟨u', hu', b, hb, rfl⟩ := prefix_split hi hw hw'
  have len : ∀ z ∈ prefixes B i, z.length = i := by
    intro z hz
    obtain ⟨t, hm, rfl⟩ := mem_image.mp hz
    simp [List.length_take, (hw t hm).1, Nat.min_eq_left hi.le]
  have eu : u = u' := by simpa [List.take_append, len u hu, len u' hu'] using he
  subst u'
  have eq := hs.trans ht.symm
  have ha' : a ∈ (u ++ [b]).toFinset := eq ▸ (by simp : a ∈ (u ++ [a]).toFinset)
  have : a = b := by simpa [ha] using ha'
  simp [this]

lemma parents {B : Finset (List α)} {n i : ℕ} (hi : i < n)
    (hw : ∀ w ∈ B, w.length = n ∧ w.Nodup) (S : Finset α) {v : List α}
    (hv : v ∈ bucket B (i+1) S) :
    v.take i ∈ prefixes B i ∧ (v.take i).toFinset ⊆ S := by
  obtain ⟨hp, hs⟩ := mem_filter.mp hv
  obtain ⟨w, hm, rfl⟩ := mem_image.mp hp
  simp only [List.take_take, Nat.min_eq_left (Nat.le_succ i)]
  refine ⟨mem_image_of_mem _ hm, ?_⟩
  rw [← hs]
  intro a ha
  exact List.mem_toFinset.mpr (List.take_subset_take_left w (by omega) (List.mem_toFinset.mp ha))

lemma shape_mem_of_prefix {B : Finset (List α)} {i : ℕ} {v : List α} (h : v ∈ prefixes B i) :
    v.toFinset ∈ shapes B i := by
  obtain ⟨w, hw, rfl⟩ := mem_image.mp h
  exact mem_image_of_mem _ hw

lemma bucket_le_all {B : Finset (List α)} {n i : ℕ} (hi : i < n)
    (hw : ∀ w ∈ B, w.length = n ∧ w.Nodup) (S : Finset α) :
    (bucket B (i+1) S).card ≤ (prefixes B i).card :=
  card_le_card_of_injOn (List.take i) (fun _ hv => (parents hi hw S hv).1)
    (fun _ hv _ hv' => take_inj_bucket hi hw S hv hv')

lemma two_enum {β : Type*} [DecidableEq β] {s : Finset β} {a b : β}
    (h : s.card ≤ 2) (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) :
    s = {a,b} := by
  symm
  apply eq_of_subset_of_card_le
  · exact insert_subset ha (singleton_subset_iff.mpr hb)
  · simpa [hab] using h

lemma narrow_parent {B : Finset (List α)} {n i : ℕ} (hi : i < n)
    (hw : ∀ w ∈ B, w.length = n ∧ w.Nodup) (width : (shapes B i).card ≤ 2)
    {C D : Finset α} (hc : C ∈ shapes B (i+1)) (hd : D ∈ shapes B (i+1)) (hne : C ≠ D) :
    ∃ T ∈ ({C,D} : Finset _), ∃ A : Finset α,
      ∀ v ∈ bucket B (i+1) T, (v.take i).toFinset = A := by
  let pred := fun T : Finset α => (shapes B i).filter fun A => A ⊆ T
  have small : (pred C).card ≤ 1 ∨ (pred D).card ≤ 1 := by
    by_contra! contra
    obtain ⟨A,hA,B',hB,hne'⟩ := Finset.one_lt_card.mp contra.1
    obtain ⟨aC,ac⟩ := mem_filter.mp hA
    obtain ⟨bC,bc⟩ := mem_filter.mp hB
    have eqd : pred D = shapes B i := eq_of_subset_of_card_le (filter_subset _ _)
      (by have := contra.2; omega)
    have ad := (mem_filter.mp (eqd ▸ aC : A ∈ pred D)).2
    have bd := (mem_filter.mp (eqd ▸ bC : B' ∈ pred D)).2
    exact hne (common_next (shape_card hi.le hw aC) (shape_card hi.le hw bC)
      (shape_card hi hw hc) (shape_card hi hw hd) hne' ac bc ad bd)
  obtain ⟨T,ht,hsmall⟩ : ∃ T ∈ ({C,D} : Finset _), (pred T).card ≤ 1 := by
    rcases small with h|h
    · exact ⟨C, by simp, h⟩
    · exact ⟨D, by simp, h⟩
  obtain ⟨A,hA⟩ := card_le_one_iff_subset_singleton.mp hsmall
  refine ⟨T,ht,A, fun v hv => mem_singleton.mp (hA ?_)⟩
  have hp := parents hi hw T hv
  exact mem_filter.mpr ⟨shape_mem_of_prefix hp.1,hp.2⟩

lemma layer_bounds {B : Finset (List α)} {n : ℕ}
    (hw : ∀ w ∈ B, w.length = n ∧ w.Nodup)
    (width : ∀ i ≤ n, (shapes B i).card ≤ 2) (i : ℕ) (hi : i ≤ n) :
    (prefixes B i).card ≤ Nat.fib (i+2) ∧
    ∀ S, (bucket B i S).card ≤ Nat.fib (i+1) := by
  induction i with
  | zero =>
    have h : (prefixes B 0).card ≤ 1 := card_le_one.mpr (by
      intro a ha b hb
      obtain ⟨w,_,rfl⟩ := mem_image.mp ha
      obtain ⟨v,_,rfl⟩ := mem_image.mp hb
      rfl)
    exact ⟨by simpa using h, fun S => (card_le_card (filter_subset _ _)).trans (by simpa using h)⟩
  | succ i ih =>
    obtain ⟨tot, per⟩ := ih (by omega)
    have hstep := fun S => (bucket_le_all hi hw S).trans tot
    refine ⟨?_,hstep⟩
    by_cases small : (shapes B (i+1)).card ≤ 1
    · obtain ⟨C,hC⟩ := card_le_one_iff_subset_singleton.mp small
      have sub : prefixes B (i+1) ⊆ bucket B (i+1) C := fun v hv =>
        mem_filter.mpr ⟨hv,mem_singleton.mp (hC (shape_mem_of_prefix hv))⟩
      exact (card_le_card sub).trans ((hstep C).trans (Nat.fib_mono (by omega)))
    obtain ⟨C,hC,D,hD,hCD⟩ := one_lt_card.mp (by omega : 1 < (shapes B (i+1)).card)
    have hshape := two_enum (width _ hi) hC hD hCD
    have hpre : prefixes B (i+1) ⊆ bucket B (i+1) C ∪ bucket B (i+1) D := by
      intro v hv
      have hm := shape_mem_of_prefix hv
      rw [hshape] at hm
      simpa [bucket, hv] using hm
    have hcount := (card_le_card hpre).trans (card_union_le _ _)
    obtain ⟨T,hT,A,ht⟩ := narrow_parent hi hw (width _ (by omega)) hC hD hCD
    have bound : (bucket B (i+1) T).card ≤ Nat.fib (i+1) :=
      (card_le_card_of_injOn (s := bucket B (i+1) T) (t := bucket B i A) (List.take i)
        (fun v hv => mem_filter.mpr ⟨(parents hi hw T hv).1, ht v hv⟩)
        (fun _ hv _ hw' => take_inj_bucket hi hw T hv hw')).trans (per A)
    simp only [mem_insert, mem_singleton] at hT
    rw [Nat.fib_add_two]
    change _ ≤ Nat.fib (i+1) + Nat.fib (i+2)
    have h1 := hstep C
    have h2 := hstep D
    rcases hT with rfl|rfl <;> omega

end PEqualNP.Outside.L_lib_2991_aux

namespace PEqualNP.Outside.L_lib_2991_aux
open Finset
open scoped Classical

def readFrom {α Q : Type*} (step : ℕ → Q → α → Q) : ℕ → Q → List α → Q
  | _, q, [] => q
  | i, q, a :: xs => readFrom step (i+1) (step i q a) xs

lemma read_append {α Q : Type*} (step : ℕ → Q → α → Q) (i : ℕ) (q : Q) (u v : List α) :
    readFrom step i q (u++v) = readFrom step (i+u.length) (readFrom step i q u) v := by
  induction u generalizing i q with
  | nil => simp [readFrom]
  | cons a u ih => simpa [readFrom, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (i+1) (step i q a)

lemma read_indexed {α Q : Type*} (step : ℕ → Q → α → Q) (i : ℕ) (q : Q) (u : List α)
    (a : ℕ → α) (h : ∀ j (hj : j < u.length), a (i+j) = u[j]) :
    readFrom step i q u = (List.range' i u.length).foldl (fun r j => step j r (a j)) q := by
  induction u generalizing i q with
  | nil => rfl
  | cons x u ih =>
    have e := h 0 (by simp)
    simp at e
    simp only [List.length_cons, List.range'_succ, List.foldl_cons, readFrom, e]
    apply ih
    intro j hj
    have hh : a (i + (j+1)) = u[j] := h (j+1) (by simpa using hj)
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hh

lemma reader_width {n : ℕ} (hn : 2 ≤ n) (hev : n = 2 ∨ 3 < n)
    (B : Finset (List (Fin n))) (start : Fin 3) (step : ℕ → Fin 3 → Fin n → Fin 3)
    (ok : Fin 3 → Prop) (hacc : ∀ u, u.length = n → (u ∈ B ↔ ok (readFrom step 0 start u)))
    (hw : ∀ u ∈ B, u.length = n ∧ u.Nodup) :
    ∀ i ≤ n, (shapes B i).card ≤ 2 := by
  intro i hi
  let run := readFrom step 0 start
  have fill (w : List (Fin n)) (hm : w ∈ B) :
      w.toFinset = univ := eq_of_subset_of_card_le (subset_univ _) (by
        simp [List.toFinset_card_of_nodup (hw w hm).2, (hw w hm).1])
  have splice (u w : List (Fin n)) (hu : u.length = i) (hm : w ∈ B)
      (eq : run u = run (w.take i)) : u ++ w.drop i ∈ B := by
    have len : (w.take i).length = i := by simp [List.length_take,(hw w hm).1, Nat.min_eq_left hi]
    apply (hacc _ (by simp [hu,(hw w hm).1]; omega)).2
    have hwok := (hacc _ (hw w hm).1).1 hm
    conv at hwok => arg 1; arg 4; rw [← List.take_append_drop i w]
    change readFrom step 0 start u = readFrom step 0 start (w.take i) at eq
    simpa only [read_append, hu, len, Nat.zero_add, ← eq] using hwok
  have sets (u w : List (Fin n)) (hu : u.length = i) (hm : w ∈ B)
      (eq : run u = run (w.take i)) : u.toFinset = (w.take i).toFinset := by
    have memb := splice u w hu hm eq
    have f := fill _ memb
    have fw := fill w hm
    have nod := (hw _ memb).2
    have orig := (hw w hm).2
    rw [← List.take_append_drop i w] at orig fw
    rw [List.nodup_append] at orig nod
    ext a
    have a1 : a ∈ (u ++ w.drop i).toFinset := f ▸ mem_univ a
    have a2 : a ∈ (w.take i ++ w.drop i).toFinset := fw ▸ mem_univ a
    simp only [List.mem_toFinset,List.mem_append] at *
    grind
  let R := shapes B i
  have existsRep (s : R) : ∃ w ∈ B, (w.take i).toFinset = s.val := mem_image.mp s.property
  choose rep hrep erep using existsRep
  let code := fun s : R => run ((rep s).take i)
  have inj : Function.Injective code := by
    intro a b e
    have h := sets ((rep a).take i) (rep b) (by simp [List.length_take,(hw _ (hrep a)).1,Nat.min_eq_left hi]) (hrep b) e
    exact Subtype.ext ((erep a).symm.trans (h.trans (erep b)))
  by_contra! big
  have cardeq : Fintype.card R = Fintype.card (Fin 3) := by
    have h := Fintype.card_le_of_injective _ inj
    simp [R] at h ⊢
    omega
  have surj := ((Fintype.bijective_iff_injective_and_card _).2 ⟨inj,cardeq⟩).2
  have extendAll (u : List (Fin n)) (hu : u.length = i) :
      u.Nodup ∧ u.toFinset ∈ R := by
    obtain ⟨s, eq⟩ := surj (run u)
    have m := splice u (rep s) hu (hrep s) eq.symm
    refine ⟨(hw _ m).2.of_append_left, ?_⟩
    rw [sets u (rep s) hu (hrep s) eq.symm, erep]
    exact s.property
  have i_le : i ≤ 1 := by
    by_contra! h
    let z : Fin n := ⟨0,by omega⟩
    have nd := (extendAll (List.replicate i z) (by simp)).1
    simpa [List.nodup_replicate, Nat.not_le.mpr h] using nd
  by_cases zero : i = 0
  · subst i
    have ss : shapes B 0 ⊆ {∅} := by intro v hv; obtain ⟨w,_,rfl⟩ := mem_image.mp hv; simp
    have := card_le_card ss
    simp at this
    omega
  have ei : i = 1 := by omega
  subst i
  have bound := Fintype.card_le_of_injective _ inj
  have allsingle (s : R) : ∃ a, s.val = {a} := by
    obtain ⟨w,hm,ee⟩ := mem_image.mp (s.property : s.val ∈ shapes B 1)
    cases w with
    | nil => have := (hw _ hm).1; simp at this; omega
    | cons a w => exact ⟨a,by simpa using ee.symm⟩
  choose symb es using allsingle
  have le : R.card ≤ n := by
    have := Fintype.card_le_of_injective symb (show Function.Injective symb from
      fun a b e => Subtype.ext ((es a).trans ((congrArg (fun x => ({x} : Finset (Fin n))) e).trans (es b).symm)))
    simpa using this
  have ge : n ≤ R.card := by
    let enc (a : Fin n) : R := ⟨[a].toFinset, (extendAll [a] rfl).2⟩
    have := Fintype.card_le_of_injective enc (show Function.Injective enc from
      fun a b e => by simpa [enc] using congrArg Subtype.val e)
    simpa using this
  simp [R] at bound
  dsimp only [R] at le ge
  omega

end PEqualNP.Outside.L_lib_2991_aux

namespace PEqualNP.Outside.L_lib_2991_aux
open Finset
open scoped Classical

lemma fib_upper {p : ℕ} [NeZero p] (hp : 2 ≤ p) (even : p = 2 ∨ 3 < p)
    (B : Finset (Fin p → Fin p)) (start : Fin 3) (step : ℕ → Fin 3 → Fin p → Fin 3) (reject : Fin 3 → Prop)
    (hr : ∀ x, x ∈ B ↔ reject ((List.range p).foldl (fun q i => step i q (x (Fin.ofNat p i))) start))
    (perm : ∀ x ∈ B, Function.Bijective x) : B.card ≤ Nat.fib (p+1) := by
  classical
  let L := B.image List.ofFn
  have words : ∀ w ∈ L, w.length = p ∧ w.Nodup := by
    intro w hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    exact ⟨List.length_ofFn, List.nodup_ofFn.mpr (perm x hx).1⟩
  have acc (w : List (Fin p)) (hl : w.length = p) :
      w ∈ L ↔ reject (readFrom step 0 start w) := by
    let x : Fin p → Fin p := fun i => w[i.val]'(by rw [hl]; exact i.isLt)
    have eq : List.ofFn x = w := by apply List.ext_getElem <;> simp [hl,x]
    have equiv : w ∈ L ↔ x ∈ B := by
      rw [← eq]
      simp [L, List.ofFn_injective.eq_iff]
    rw [equiv, hr]
    congr 1
    rw [read_indexed step 0 start w (fun i => x (Fin.ofNat p i))]
    · simp [hl, List.range_eq_range']
    · intro j hj
      have h : j < p := hl ▸ hj
      simp [x,Fin.ofNat, Nat.mod_eq_of_lt h]
  have width := reader_width hp even L start step reject acc words
  have one : bucket L p univ = L := by
    ext w
    simp only [bucket,prefixes,mem_filter,mem_image]
    constructor
    · rintro ⟨⟨u,hu,rfl⟩,_⟩
      simpa [List.take_of_length_le (words u hu).1.le] using hu
    · intro hw
      refine ⟨⟨w,hw,List.take_of_length_le (words w hw).1.le⟩,?_⟩
      apply eq_of_subset_of_card_le (subset_univ _)
      simp [List.toFinset_card_of_nodup (words w hw).2, (words w hw).1]
  have ans := (layer_bounds words width p le_rfl).2 univ
  rw [one,show L.card = B.card from card_image_of_injective B List.ofFn_injective] at ans
  exact ans

end PEqualNP.Outside.L_lib_2991_aux

namespace PEqualNP.Outside.L_lib_2991_aux
open Finset
open scoped Classical
variable {α : Type*} [DecidableEq α]

def tiles : List α → Finset (List α)
  | [] => {[]}
  | [a] => {[a]}
  | a::b::t => (tiles (b::t)).image (a::·) ∪ (tiles t).image (fun v => b::a::v)

lemma tile_perm {u v : List α} (h : v ∈ tiles u) : v.Perm u := by
  induction u using tiles.induct generalizing v with
  | case1 => simpa [tiles] using h
  | case2 a => simpa [tiles] using h
  | case3 a b t ih1 ih2 =>
    simp only [tiles,mem_union,mem_image] at h
    rcases h with ⟨v,hv,rfl⟩|⟨v,hv,rfl⟩
    · exact (ih1 hv).cons a
    · exact (((ih2 hv).cons a).cons b).trans (List.Perm.swap _ _ _)

lemma tiles_card (u : List α) (hu : u.Nodup) : (tiles u).card = Nat.fib (u.length+1) := by
  induction u using tiles.induct with
  | case1 => simp [tiles]
  | case2 a => simp [tiles]
  | case3 a b t ih1 ih2 =>
    have hne : a ≠ b := by simpa using fun h : a = b => (List.nodup_cons.mp hu).1 (by simp [h])
    have dis : Disjoint ((tiles (b::t)).image (a::·)) ((tiles t).image (fun v => b::a::v)) := by
      apply disjoint_left.mpr
      intro v hv hw
      obtain ⟨u,_,rfl⟩ := mem_image.mp hv
      obtain ⟨u',_,e⟩ := mem_image.mp hw
      exact hne (List.cons.inj e).1.symm
    rw [tiles, card_union_of_disjoint dis, card_image_of_injective _ (List.cons_injective (a := a)),
      card_image_of_injective _ (show Function.Injective (fun v : List α => b::a::v) from fun _ _ h => (List.cons.inj (List.cons.inj h).2).2),
      ih1 hu.of_cons, ih2 hu.of_cons.of_cons]
    simp only [List.length_cons]
    rw [show Nat.fib (t.length+1+1+1) = Nat.fib (t.length+1) + Nat.fib (t.length+1+1) from Nat.fib_add_two]
    omega

def band (u v : List α) : Prop := ∀ i j a, u[i]? = some a → v[j]? = some a → i ≤ j+1 ∧ j ≤ i+1

lemma band_cons {a : α} {u v : List α} (hu : a ∉ u) (hv : a ∉ v) :
    band (a::u) (a::v) ↔ band u v := by
  constructor
  · intro h i j x ei ej
    have := h (i+1) (j+1) x ei ej
    omega
  · intro h i j x ei ej
    cases i <;> cases j
    · omega
    · simp at ei; subst x; exact (hv (List.mem_of_getElem? ej)).elim
    · simp at ej; subst x; exact (hu (List.mem_of_getElem? ei)).elim
    · have := h _ _ _ ei ej; omega

lemma band_cross {a b : α} {u v : List α}
    (ha : a ∉ u) (hb : b ∉ u) (ha' : a ∉ v) (hb' : b ∉ v) :
    band (a::b::u) (b::a::v) ↔ band u v := by
  constructor
  · intro h i j x ei ej
    have := h (i+2) (j+2) x ei ej
    omega
  · intro h i j x ei ej
    obtain _|_|i := i <;> obtain _|_|j := j
    all_goals first | omega | skip
    all_goals simp only [List.getElem?_cons_zero,List.getElem?_cons_succ, Option.some.injEq] at ei ej
    all_goals first
      | subst x; exact (ha (List.mem_of_getElem? ei)).elim
      | subst x; exact (hb (List.mem_of_getElem? ei)).elim
      | subst x; exact (ha' (List.mem_of_getElem? ej)).elim
      | subst x; exact (hb' (List.mem_of_getElem? ej)).elim
      | have := h _ _ _ ei ej; omega

lemma tiles_iff {u v : List α} (hu : u.Nodup) : v ∈ tiles u ↔ v.Perm u ∧ band u v := by
  induction u using tiles.induct generalizing v with
  | case1 =>
    simp only [tiles, mem_singleton, List.perm_nil]
    exact ⟨fun e => ⟨e,by subst v; simp [band]⟩,And.left⟩
  | case2 a =>
    constructor
    · intro h
      simp [tiles] at h
      subst v
      exact ⟨.refl _, (band_cons (by simp) (by simp)).2 (by simp [band])⟩
    · rintro ⟨h,_⟩
      simpa [tiles] using h
  | case3 a b t ih1 ih2 =>
    obtain ⟨hna,hnb⟩ := List.nodup_cons.mp hu
    have ha : a ∉ t := fun h => hna (by simp [h])
    have hb := (List.nodup_cons.mp hnb).1
    constructor
    · intro h
      refine ⟨tile_perm h,?_⟩
      rw [tiles,mem_union] at h
      rcases h with h|h <;> obtain ⟨r,hr,rfl⟩ := mem_image.mp h
      · obtain ⟨perm,bb⟩ := (ih1 hnb).1 hr
        exact (band_cons hna (fun h => hna (perm.mem_iff.mp h))).2 bb
      · obtain ⟨perm,bb⟩ := (ih2 hnb.of_cons).1 hr
        exact (band_cross ha hb (fun h => ha (perm.mem_iff.mp h)) (fun h => hb (perm.mem_iff.mp h))).2 bb
    · rintro ⟨perm,bb⟩
      have hl := perm.length_eq
      cases v with
      | nil => simp at hl
      | cons x v =>
       cases v with
       | nil => simp at hl
       | cons y r =>
        rw [tiles,mem_union]
        by_cases ex : x = a
        · subst x
          have sub := perm.cons_inv
          exact Or.inl (mem_image.mpr ⟨_, (ih1 hnb).2 ⟨sub,
            (band_cons hna (fun h => hna (sub.mem_iff.mp h))).1 bb⟩,rfl⟩)
        · have force (w z : List α) (a b x y : α)
              (bw : band (a::b::w) (x::y::z)) (hm : a ∈ x::y::z) (hne : x ≠ a) : y = a := by
            obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hm
            have h := (bw 0 j a rfl hj).2
            interval_cases j <;> simp_all
          have ey := force t r a b x y bb (perm.mem_iff.mpr (by simp)) ex
          have xb : b = x := force r t x y a b (fun i j q ei ej => (bb j i q ej ei).symm)
            (perm.mem_iff.mp (by simp)) (Ne.symm ex)
          subst x; subst y
          have sub : r.Perm t := ((List.Perm.swap _ _ _).trans perm).cons_inv.cons_inv
          exact Or.inr (mem_image.mpr ⟨_,(ih2 hnb.of_cons).2 ⟨sub,
            (band_cross ha hb (fun h => ha (sub.mem_iff.mp h)) (fun h => hb (sub.mem_iff.mp h))).1 bb⟩,rfl⟩)

end PEqualNP.Outside.L_lib_2991_aux

namespace PEqualNP.Outside.L_lib_2991_aux
open Finset
open scoped Classical

def closeWord {p : ℕ} (x y : Fin p → Fin p) :=
  ∃ σ : Equiv.Perm (Fin p), (∀ i, Nat.dist (σ i).val i.val ≤ 1) ∧ ∀ i, y i = x (σ i)

lemma near_tiles {p : ℕ} (x y : Fin p → Fin p) (hx : Function.Bijective x) :
    closeWord x y ↔ List.ofFn y ∈ tiles (List.ofFn x) := by
  rw [tiles_iff (List.nodup_ofFn.mpr hx.1)]
  constructor
  · rintro ⟨σ,hs,hy⟩
    have ey : y = x ∘ σ := funext hy
    refine ⟨ey ▸ σ.ofFn_comp_perm x,?_⟩
    intro i j a hi hj
    obtain ⟨li,xi⟩ := List.getElem?_eq_some_iff.mp hi
    obtain ⟨lj,yj⟩ := List.getElem?_eq_some_iff.mp hj
    simp only [List.length_ofFn] at li lj
    have hxy : x ⟨i,li⟩ = y ⟨j,lj⟩ := by simpa using xi.trans yj.symm
    have e := congrArg Fin.val (hx.1 (hxy.trans (hy _)))
    have h := hs ⟨j,lj⟩
    simp only [Nat.dist] at h
    change i = (σ ⟨j,lj⟩).val at e
    change (σ ⟨j,lj⟩).val - j + (j - (σ ⟨j,lj⟩).val) ≤ 1 at h
    omega
  · rintro ⟨perm,bb⟩
    have hy : Function.Injective y := List.nodup_ofFn.mp (perm.nodup_iff.mpr (List.nodup_ofFn.mpr hx.1))
    let e := Equiv.ofBijective x hx
    let f := Equiv.ofBijective y ((Finite.injective_iff_bijective).mp hy)
    let σ := f.trans e.symm
    have eq (i) : x (σ i) = y i := e.apply_symm_apply (f i)
    refine ⟨σ,?_,fun i => (eq i).symm⟩
    intro i
    have h := bb (σ i).val i.val (y i) (by simp [eq]) (by simp)
    unfold Nat.dist
    omega

lemma near_card {p : ℕ} (B : Finset (Fin p → Fin p)) (x : Fin p → Fin p) (hx : Function.Bijective x)
    (hb : ∀ y, y ∈ B ↔ closeWord x y) : B.card = Nat.fib (p+1) := by
  have eq : B.image List.ofFn = tiles (List.ofFn x) := by
    ext w
    constructor
    · rintro hw
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hw
      exact (near_tiles x y hx).mp ((hb y).mp hy)
    · intro h
      have len : w.length = p := (tile_perm h).length_eq.trans List.length_ofFn
      let y : Fin p → Fin p := fun i => w[i.val]'(by rw [len]; exact i.isLt)
      have ey : List.ofFn y = w := by apply List.ext_getElem <;> simp [len,y]
      exact mem_image.mpr ⟨y,(hb y).2 ((near_tiles x y hx).2 (ey ▸ h)),ey⟩
  have := congrArg Finset.card eq
  simpa only [card_image_of_injective B List.ofFn_injective,
    tiles_card _ (List.nodup_ofFn.mpr hx.1), List.length_ofFn] using this

end PEqualNP.Outside.L_lib_2991_aux

namespace PEqualNP.Outside.L_lib_2991_aux
open Finset
open scoped Classical
variable {α : Type*} [DecidableEq α]

def tileStep (ref : ℕ → Option α) (i : ℕ) (q : Fin 3) (x : α) : Fin 3 :=
  if q = 0 then
    if ref i = some x then 0 else if ref (i+1) = some x then 1 else 2
  else if q = 1 ∧ ref (i-1) = some x then 0 else 2

lemma deadRun (ref : ℕ → Option α) (u : List α) (i : ℕ) :
    readFrom (tileStep ref) i 2 u = 2 := by
  induction u generalizing i with
  | nil => rfl
  | cons a t ih => simpa [readFrom,tileStep] using ih (i+1)

lemma scan_tiles (ref : ℕ → Option α) (u : List α) (hu : u.Nodup) (i : ℕ)
    (hr : ∀ j, ref (i+j) = u[j]?) (v : List α) (hl : v.length = u.length) :
    readFrom (tileStep ref) i 0 v = 0 ↔ v ∈ tiles u := by
  induction u using tiles.induct generalizing i v with
  | case1 =>
    have : v = [] := List.length_eq_zero_iff.mp hl
    simp [this,tiles,readFrom]
  | case2 a =>
    cases v with
    | nil => simp at hl
    | cons x z =>
      have : z = [] := by simpa using hl
      subst z
      have e := hr 0
      have e' := hr 1
      simp at e e'
      simp [readFrom,tileStep,e,e',tiles]
      grind
  | case3 a b t ih1 ih2 =>
    have e := hr 0
    have e' := hr 1
    simp at e e'
    have hn : a ≠ b := fun eq => (List.nodup_cons.mp hu).1 (by simp [eq])
    cases v with
    | nil => simp at hl
    | cons x tail =>
      cases tail with
      | nil => simp at hl
      | cons y r =>
        have s1 := ih1 hu.of_cons (i+1) (fun j => by simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hr (j+1)) (y::r) (by simpa using hl)
        have s2 := ih2 hu.of_cons.of_cons (i+2) (fun j => by simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hr (j+2)) r (by simpa using hl)
        by_cases ea : a = x
        · subst x
          simp only [readFrom] at s1 ⊢
          simpa [tileStep,e,e',tiles,hn,Ne.symm hn] using s1
        · by_cases eb : b = x
          · subst x
            by_cases ey : a = y
            · subst y
              simp [readFrom,tileStep,e,e',ea,tiles,s2]
            · simp [readFrom,tileStep,e,e',ea,ey,tiles,deadRun]
          · simp only [readFrom] at s1
            change readFrom (tileStep ref) (i+1) (tileStep ref i 0 x) (y::r) = 0 ↔ _
            simp [tileStep,e,e',ea,eb,tiles,deadRun]

end PEqualNP.Outside.L_lib_2991_aux

namespace PEqualNP.Outside.L_lib_2991_aux
open Finset
open scoped Classical
lemma near_reader {p : ℕ} [NeZero p] (x : Fin p → Fin p) (hx : Function.Bijective x) :
    ∃ (start : Fin 3) (step : ℕ → Fin 3 → Fin p → Fin 3) (reject : Fin 3 → Prop),
      ∀ y, closeWord x y ↔ reject ((List.range p).foldl (fun q i => step i q (y (Fin.ofNat p i))) start) := by
  let ref := fun (j : ℕ) => (List.ofFn x)[j]?
  refine ⟨0, tileStep ref, (· = 0),?_⟩
  intro y
  have qr := scan_tiles ref (List.ofFn x) (List.nodup_ofFn.mpr hx.1) 0 (by simp [ref]) (List.ofFn y) (by simp)
  rw [near_tiles x y hx, ← qr,read_indexed _ _ _ _ (fun i => y (Fin.ofNat p i))]
  · simp [List.range_eq_range']
  · intro j hj
    simp only [List.length_ofFn] at hj
    simp [Fin.ofNat,Nat.mod_eq_of_lt hj]

end PEqualNP.Outside.L_lib_2991_aux
open PEqualNP.Outside.L_lib_2991_aux
namespace PEqualNP.Outside.L_lib_2991_aux

theorem bound_and_construction : letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ k : Nat,
  let n := k+1
  let p := 2*n
  let m := p
  let V := Fin m
  let h := 3*n
  let bottom := fun (i : Nat) => 1+i*(h+1)
  let fits := fun (holes : Nat) (names : Nat → Nat) =>
    let Y := bottom holes
    let live := fun (x y : Nat) => ∀ i < holes, ¬ (x=2 ∧ bottom i < y ∧ y < bottom i+h)
    let step := fun (a b : Fin 3) => if (a.val+1) % 3 = b.val then (1 : Int) else -1
    let ok := fun (f : Fin 5 → Fin (Y+1) → Fin 3) (name : Nat → Nat) (t : Nat) =>
      let c := fun (x y : Nat) => f (Fin.ofNat 5 x) (Fin.ofNat (Y+1) y)
      (∀ x ≤ 4, ∀ y ≤ Y,
        (¬ live x y → c x y = 0) ∧
        (live x y → (x < 4 → live (x+1) y → c x y ≠ c (x+1) y) ∧
          (y < Y → live x (y+1) → c x y ≠ c x (y+1)))) ∧
      (∀ x ≤ 4, x ≠ 2 →
        let b : Fin 3 := if x=0 ∨ x=4 then 1 else 0
        let u : Fin 3 := if x=0 ∨ x=4 then 0 else 1
        c x 0 = u ∧ c x Y = b ∧ ∀ i < holes, c x (bottom i) = b ∧ c x (bottom i+h) = u) ∧
      (∀ i < holes,
        let y := bottom i
        let rise :=
          (∑ x ∈ Finset.range 2, (step (c (1+x) y) (c (2+x) y) -
            step (c (1+x) (y+h)) (c (2+x) (y+h)))) +
          (∑ j ∈ Finset.range h, (step (c 3 (y+j)) (c 3 (y+j+1)) -
            step (c 1 (y+j)) (c 1 (y+j+1))))
        rise % (6*(p : Int)) = (6*((n : Int) - (name i : Int) + (t : Int))) % (6*(p : Int)))
    ∃ (f : Fin 5 → Fin (Y+1) → Fin 3) (t : Fin p), ok f names t.val
  let F := fun (x : V → Fin p) => fits m (fun i => (x (Fin.ofNat m i)).val)
  let Word := V → Fin p
  let reader := fun (q : Nat) (out : Word → Prop) =>
    ∃ (start : Fin q) (stepAt : Nat → Fin q → Fin p → Fin q) (reject : Fin q → Prop),
      ∀ x : Word, out x ↔ reject ((List.range p).foldl
        (fun state i => stepAt i state (x (Fin.ofNat p i))) start)
  let near := fun (x y : Word) => ∃ σ : Equiv.Perm V,
    (∀ i : V, Nat.dist (σ i).val i.val ≤ 1) ∧ ∀ i : V, y i = x (σ i)
  let soundFamily := fun (B : Finset Word) =>
    reader 3 (fun x => x ∈ B) ∧ ∀ x ∈ B, ¬ F x
  ∀ B : Finset Word,
    (soundFamily B → B.card ≤ Nat.fib (p+1)) ∧
    ((∃ x : Word, ¬ F x ∧ ∀ y : Word, y ∈ B ↔ near x y) →
      soundFamily B ∧ B.card = Nat.fib (p+1)) := by
  classical
  intro k n p m V h bottom fits F Word reader near soundFamily B
  have geo (x : Word) : F x ↔ ¬ Function.Bijective x := by
    dsimp only [F,fits,n,p,h,bottom,m]
    convert fits_iff_not_bijective k x
  constructor
  · rintro ⟨⟨q,step,rej,hr⟩,hs⟩
    exact fib_upper (p := p) (by dsimp only [p,n]; omega) (by dsimp only [p,n]; omega) B q step rej hr
      (fun x hx => by by_contra h; exact hs x hx ((geo x).2 h))
  · rintro ⟨x,hx,hB⟩
    have bx : Function.Bijective x := by by_contra nh; exact hx ((geo x).2 nh)
    obtain ⟨q,step,rej,hr⟩ := near_reader x bx
    refine ⟨⟨⟨q,step,rej,fun y => (hB y).trans (hr y)⟩,?_⟩,near_card B x bx hB⟩
    intro y hy fy
    obtain ⟨σ,_,ey⟩ := (hB y).1 hy
    exact (geo y).1 fy (show Function.Bijective y from (funext ey) ▸ bx.comp σ.bijective)

end PEqualNP.Outside.L_lib_2991_aux

namespace PEqualNP.Outside.L_lib_2991_aux
open Finset
open scoped Classical
variable {α : Type*} [DecidableEq α] {B : Finset (List α)} {n : ℕ}

lemma full_parent {i : ℕ} (hi : i < n) (hw : ∀ w ∈ B, w.length = n ∧ w.Nodup)
    {S : Finset α} (e : (prefixes B i).card ≤ (bucket B (i+1) S).card) :
    ∀ A ∈ shapes B i, A ⊆ S := by
  have ee : ((bucket B (i+1) S).image (List.take i)) = prefixes B i := by
    apply eq_of_subset_of_card_le
    · intro u hu
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
      exact (parents hi hw S hv).1
    · rwa [card_image_of_injOn (fun _ hv _ hv' => take_inj_bucket hi hw S hv hv')]
  intro A hA
  obtain ⟨w,hm,rfl⟩ := mem_image.mp hA
  have h : w.take i ∈ (bucket B (i+1) S).image (List.take i) := ee ▸ mem_image_of_mem _ hm
  obtain ⟨v,hv,ev⟩ := mem_image.mp h
  rw [← ev]
  exact (parents hi hw S hv).2

lemma pair_bounds {i : ℕ} (hi : i < n) (hw : ∀ w ∈ B, w.length = n ∧ w.Nodup)
    (width : ∀ j ≤ n, (shapes B j).card ≤ 2)
    (h : 1 < (shapes B (i+1)).card) :
    ∃ C D A : Finset α, C ≠ D ∧ shapes B (i+1) = {C,D} ∧
      (prefixes B (i+1)).card ≤ (bucket B (i+1) C).card + (bucket B (i+1) D).card ∧
      (bucket B (i+1) D).card ≤ (bucket B i A).card ∧
      (∀ v ∈ bucket B (i+1) D, (v.take i).toFinset = A) := by
  obtain ⟨s,hs,t,ht,ne⟩ := one_lt_card.mp h
  have es := two_enum (width _ hi) hs ht ne
  have sub : prefixes B (i+1) ⊆ bucket B (i+1) s ∪ bucket B (i+1) t := by
    intro v hv
    have hm := shape_mem_of_prefix hv
    rw [es] at hm
    simpa [bucket,hv] using hm
  obtain ⟨T,hT,A,hr⟩ := narrow_parent hi hw (width _ (by omega)) hs ht ne
  have ub := (card_le_card sub).trans (card_union_le _ _)
  have ab : (bucket B (i+1) T).card ≤ (bucket B i A).card :=
    card_le_card_of_injOn (List.take i) (fun v hv => mem_filter.mpr ⟨(parents hi hw T hv).1,hr v hv⟩)
      (fun _ hv _ hv' => take_inj_bucket hi hw T hv hv')
  simp only [mem_insert,mem_singleton] at hT
  rcases hT with rfl|rfl
  · exact ⟨t,T,A,ne.symm,es.trans (Finset.pair_comm ..),by omega,ab,hr⟩
  · exact ⟨s,T,A,ne,es,ub,ab,hr⟩

lemma saturated_prev {i : ℕ} (hi : i < n) (hw : ∀ w ∈ B, w.length = n ∧ w.Nodup)
    (width : ∀ j ≤ n, (shapes B j).card ≤ 2)
    (sat : (prefixes B (i+1)).card = Nat.fib (i+3)) :
    ∃ C D A : Finset α, C ≠ D ∧ shapes B (i+1) = {C,D} ∧
      (prefixes B i).card = Nat.fib (i+2) ∧
      (bucket B (i+1) C).card = Nat.fib (i+2) ∧
      (bucket B i A).card = Nat.fib (i+1) ∧
      A ∈ shapes B i ∧ A ⊆ C ∧ A ⊆ D := by
  have tot := (layer_bounds hw width i hi.le).1
  have fib : Nat.fib (i+3) = Nat.fib (i+1) + Nat.fib (i+2) := Nat.fib_add_two
  have pos : 0 < Nat.fib (i+1) := Nat.fib_pos.mpr (by omega)
  have nons : 1 < (shapes B (i+1)).card := by
    by_contra! hh
    obtain ⟨S,hS⟩ := card_le_one_iff_subset_singleton.mp hh
    have sub : prefixes B (i+1) ⊆ bucket B (i+1) S := fun v hv =>
      mem_filter.mpr ⟨hv,mem_singleton.mp (hS (shape_mem_of_prefix hv))⟩
    have h := (card_le_card sub).trans (bucket_le_all hi hw S)
    omega
  obtain ⟨C,D,A,ne,es,hs,ha,hr⟩ := pair_bounds hi hw width nons
  have hc := bucket_le_all hi hw C
  have hb := (layer_bounds hw width i hi.le).2 A
  have hn : 0 < (bucket B (i+1) D).card := by omega
  obtain ⟨v,hv⟩ := card_pos.mp hn
  have hmem := shape_mem_of_prefix (parents hi hw D hv).1
  have hsub := (parents hi hw D hv).2
  rw [hr v hv] at hmem hsub
  exact ⟨C,D,A,ne,es,by omega,by omega,by omega,hmem,
    full_parent hi hw (by omega) A hmem,hsub⟩

end PEqualNP.Outside.L_lib_2991_aux

namespace PEqualNP.Outside.L_lib_2991_aux
open Finset
open scoped Classical
variable {n : ℕ} {B : Finset (List (Fin n))}

lemma central_layers (hn : 2 ≤ n) (hw : ∀ w ∈ B, w.length = n ∧ w.Nodup)
    (width : ∀ j ≤ n, (shapes B j).card ≤ 2) (sat : B.card = Nat.fib (n+1)) :
    ∀ i ≤ n, ∃ C : Finset (Fin n), C ∈ shapes B i ∧
      (∀ A ∈ shapes B (i-1), A ⊆ C) ∧ (∀ D ∈ shapes B (i+1), C ⊆ D) := by
  have hnB : B.Nonempty := card_pos.mp (sat ▸ Nat.fib_pos.mpr (by omega))
  have full (j : ℕ) (hj : n ≤ j) : shapes B j = {univ} := by
    apply eq_singleton_iff_unique_mem.mpr
    have e (w : List (Fin n)) (hm : w ∈ B) : (w.take j).toFinset = univ := by
      rw [List.take_of_length_le (by rw [(hw w hm).1]; omega)]
      apply eq_of_subset_of_card_le (subset_univ _)
      simp [List.toFinset_card_of_nodup (hw w hm).2,(hw w hm).1]
    obtain ⟨w,hm⟩ := hnB
    exact ⟨mem_image.mpr ⟨w,hm,e w hm⟩, fun _ h => by obtain ⟨v,hv,rfl⟩ := mem_image.mp h; exact e v hv⟩
  have endBuck : bucket B n univ = B := by
    ext v
    constructor
    · intro h
      obtain ⟨w,hm,rfl⟩ := mem_image.mp (mem_filter.mp h).1
      simpa [List.take_of_length_le (hw w hm).1.le] using hm
    · intro h
      have ev := List.take_of_length_le (hw v h).1.le
      have hv : v ∈ prefixes B n := mem_image.mpr ⟨v,h,ev⟩
      exact mem_filter.mpr ⟨hv,mem_singleton.mp (full n le_rfl ▸ shape_mem_of_prefix hv)⟩
  have allsat (j : ℕ) (hj : j < n) : (prefixes B j).card = Nat.fib (j+2) := by
    apply Nat.decreasingInduction' (n := n-1) (motive := fun t => (prefixes B t).card = Nat.fib (t+2)) ?_ (by omega : j ≤ n-1) ?_
    · intro t ht _ h
      obtain ⟨C,D,A,_,_,he,_⟩ := saturated_prev (n := n) (i := t) (by omega) hw width h
      exact he
    ·
      have b := bucket_le_all (n := n) (i := n-1) (by omega) hw (univ : Finset (Fin n))
      have e : n-1+1 = n := by omega
      rw [e,endBuck,sat] at b
      have u := (layer_bounds hw width (n-1) (by omega)).1
      rw [show n-1+2=n+1 by omega] at u ⊢
      omega
  intro i hi
  by_cases z : i=0
  · subst i
    have ee : shapes B 0 = {∅} := by
      apply eq_singleton_iff_unique_mem.mpr
      obtain ⟨w,hw⟩ := hnB
      exact ⟨mem_image.mpr ⟨w,hw,by simp⟩,fun _ hh => by obtain ⟨v,_,rfl⟩ := mem_image.mp hh; simp⟩
    exact ⟨∅,by simp [ee],by simp [ee],by simp⟩
  by_cases e : i=n
  · subst i
    exact ⟨univ,by simp [full n le_rfl],by simp,by simp [full (n+1) (by omega)]⟩
  by_cases last : i+1=n
  · obtain ⟨C,D,A,_,es,_,eqb,_⟩ := saturated_prev (n := n) (i := i-1) (by omega) hw width
      (by simpa [show i-1+1=i by omega,show i-1+3=i+2 by omega] using allsat i (by omega))
    have ei : i-1+1=i := by omega
    rw [ei] at es
    refine ⟨C,by simp [es],?_,by simp [last,full n le_rfl]⟩
    apply full_parent (n := n) (i := i-1) (by omega) hw
    rw [allsat _ (by omega),eqb]
  · obtain ⟨C,D,A,_,es,_,_,ea,hm,ac,ad⟩ := saturated_prev (n := n) (i := i) (by omega) hw width
      (allsat (i+1) (by omega))
    refine ⟨A,hm,?_,?_⟩
    · apply full_parent (n := n) (i := i-1) (by omega) hw
      rw [allsat _ (by omega),show i-1+1=i by omega,ea,show i-1+2=i+1 by omega]
    · simpa [es] using And.intro ac ad

end PEqualNP.Outside.L_lib_2991_aux
namespace PEqualNP.Outside.L_lib_2991_aux
open Finset
open scoped Classical
lemma center_word {n : ℕ} (hn : 2 ≤ n) (B : Finset (Fin n → Fin n))
    (perm : ∀ y ∈ B, Function.Bijective y)
    (width : ∀ j ≤ n, (shapes (B.image List.ofFn) j).card ≤ 2)
    (sat : B.card = Nat.fib (n+1)) :
    ∃ x : Fin n → Fin n, Function.Bijective x ∧ ∀ y ∈ B, closeWord x y := by
  let L := B.image List.ofFn
  have hw : ∀ w ∈ L, w.length = n ∧ w.Nodup := by
    intro w hm
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hm
    exact ⟨by simp,List.nodup_ofFn.mpr (perm y hy).1⟩
  have hh := central_layers hn hw width ((card_image_of_injective B List.ofFn_injective).trans sat)
  choose K hm left right using hh
  have nc (i) (hi : i < n) : ¬ K (i+1) hi ⊆ K i hi.le := by
    intro h
    have hle := card_le_card h
    rw [shape_card hi hw (hm _ _),shape_card hi.le hw (hm _ _)] at hle
    omega
  have newv (i : Fin n) : ∃ a ∈ K (i.val+1) i.isLt, a ∉ K i i.isLt.le := not_subset.mp (nc _ i.isLt)
  choose x hin hout using newv
  have mono (i j : ℕ) (hj : j ≤ n) (le : i ≤ j) : K i (le.trans hj) ⊆ K j hj := by
    induction j,le using Nat.le_induction with
    | base => rfl
    | succ j h ih => exact (ih (by omega)).trans (right j (by omega) _ (hm (j+1) hj))
  have inj : Function.Injective x := by
    intro i j eq
    by_contra ne
    rcases lt_or_gt_of_ne ne with h|h
    · exact hout j (eq ▸ mono _ j j.isLt.le h (hin i))
    · exact hout i (eq.symm ▸ mono _ i i.isLt.le h (hin j))
  have bx := Finite.injective_iff_bijective.mp inj
  refine ⟨x,bx,?_⟩
  intro y hy
  let e := Equiv.ofBijective x bx
  let σ := (Equiv.ofBijective y (perm y hy)).trans e.symm
  have ee (i) : x (σ i) = y i := e.apply_symm_apply _
  refine ⟨σ,?_, fun i => (ee i).symm⟩
  have mem (t : ℕ) : ((List.ofFn y).take t).toFinset ∈ shapes L t :=
    mem_image_of_mem _ (mem_image_of_mem _ hy : List.ofFn y ∈ L)
  have occurs (t : ℕ) (i : Fin n) : y i ∈ ((List.ofFn y).take t).toFinset ↔ i.val < t := by
    rw [List.mem_toFinset,List.mem_iff_getElem?]
    constructor
    · rintro ⟨j,ej⟩
      obtain ⟨hj,eq⟩ := List.getElem?_eq_some_iff.mp ej
      simp only [List.length_take,List.length_ofFn,lt_min_iff] at hj
      have eq' : y ⟨j,hj.2⟩ = y i := by simpa using eq
      exact (perm y hy).1 eq' ▸ hj.1
    · intro hi
      exact ⟨i.val, by simp [List.getElem?_take,hi]⟩
  intro i
  have l : (σ i).val ≤ i.val + 1 := by
    by_contra! bad
    have ht : i.val+2 ≤ n := by have := (σ i).isLt; omega
    have h := left (i.val+2) ht _ (by simpa using mem (i.val+1))
    have v := h ((occurs (i.val+1) i).2 (by omega))
    rw [← ee i] at v
    exact hout _ (mono _ _ (σ i).isLt.le bad v)
  have r : i.val ≤ (σ i).val+1 := by
    by_contra! bad
    have ht : (σ i).val+1 ≤ n := (σ i).isLt
    have v := right ((σ i).val+1) ht _ (mem _) (hin i |> fun _ => hin (σ i))
    rw [ee i] at v
    have := (occurs _ i).1 v
    omega
  unfold Nat.dist
  omega
end PEqualNP.Outside.L_lib_2991_aux

namespace PEqualNP.Outside.L_lib_2991_aux
open Finset
open scoped Classical

lemma fib_center {p : ℕ} [NeZero p] (hp : 2 ≤ p) (even : p = 2 ∨ 3 < p)
    (B : Finset (Fin p → Fin p)) (start : Fin 3) (step : ℕ → Fin 3 → Fin p → Fin 3) (reject : Fin 3 → Prop)
    (hr : ∀ x, x ∈ B ↔ reject ((List.range p).foldl (fun q i => step i q (x (Fin.ofNat p i))) start))
    (perm : ∀ x ∈ B, Function.Bijective x) (sat : B.card = Nat.fib (p+1)) : ∃ x, Function.Bijective x ∧ ∀ y, y ∈ B ↔ closeWord x y := by
  classical
  let L := B.image List.ofFn
  have words : ∀ w ∈ L, w.length = p ∧ w.Nodup := by
    intro w hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    exact ⟨List.length_ofFn, List.nodup_ofFn.mpr (perm x hx).1⟩
  have acc (w : List (Fin p)) (hl : w.length = p) :
      w ∈ L ↔ reject (readFrom step 0 start w) := by
    let x : Fin p → Fin p := fun i => w[i.val]'(by rw [hl]; exact i.isLt)
    have eq : List.ofFn x = w := by apply List.ext_getElem <;> simp [hl,x]
    have equiv : w ∈ L ↔ x ∈ B := by
      rw [← eq]
      simp [L, List.ofFn_injective.eq_iff]
    rw [equiv, hr]
    congr 1
    rw [read_indexed step 0 start w (fun i => x (Fin.ofNat p i))]
    · simp [hl, List.range_eq_range']
    · intro j hj
      have h : j < p := hl ▸ hj
      simp [x,Fin.ofNat, Nat.mod_eq_of_lt h]
  have width := reader_width hp even L start step reject acc words
  obtain ⟨x,hx,sub⟩ := center_word hp B perm width sat
  let U := Finset.univ.filter (closeWord x)
  have hU (y) : y ∈ U ↔ closeWord x y := by simp [U]
  have eq : B = U := eq_of_subset_of_card_le (fun y hy => (hU y).2 (sub y hy)) (by rw [near_card U x hx hU,sat])
  exact ⟨x,hx,eq ▸ hU⟩
end PEqualNP.Outside.L_lib_2991_aux
open PEqualNP.Outside.L_lib_2991_aux
theorem PEqualNP.Outside.L_lib_2991 : letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ k : Nat,
  let n := k+1
  let p := 2*n
  let m := p
  let V := Fin m
  let h := 3*n
  let bottom := fun (i : Nat) => 1+i*(h+1)
  let fits := fun (holes : Nat) (names : Nat → Nat) =>
    let Y := bottom holes
    let live := fun (x y : Nat) => ∀ i < holes, ¬ (x=2 ∧ bottom i < y ∧ y < bottom i+h)
    let step := fun (a b : Fin 3) => if (a.val+1) % 3 = b.val then (1 : Int) else -1
    let ok := fun (f : Fin 5 → Fin (Y+1) → Fin 3) (name : Nat → Nat) (t : Nat) =>
      let c := fun (x y : Nat) => f (Fin.ofNat 5 x) (Fin.ofNat (Y+1) y)
      (∀ x ≤ 4, ∀ y ≤ Y,
        (¬ live x y → c x y = 0) ∧
        (live x y → (x < 4 → live (x+1) y → c x y ≠ c (x+1) y) ∧
          (y < Y → live x (y+1) → c x y ≠ c x (y+1)))) ∧
      (∀ x ≤ 4, x ≠ 2 →
        let b : Fin 3 := if x=0 ∨ x=4 then 1 else 0
        let u : Fin 3 := if x=0 ∨ x=4 then 0 else 1
        c x 0 = u ∧ c x Y = b ∧ ∀ i < holes, c x (bottom i) = b ∧ c x (bottom i+h) = u) ∧
      (∀ i < holes,
        let y := bottom i
        let rise :=
          (∑ x ∈ Finset.range 2, (step (c (1+x) y) (c (2+x) y) -
            step (c (1+x) (y+h)) (c (2+x) (y+h)))) +
          (∑ j ∈ Finset.range h, (step (c 3 (y+j)) (c 3 (y+j+1)) -
            step (c 1 (y+j)) (c 1 (y+j+1))))
        rise % (6*(p : Int)) = (6*((n : Int) - (name i : Int) + (t : Int))) % (6*(p : Int)))
    ∃ (f : Fin 5 → Fin (Y+1) → Fin 3) (t : Fin p), ok f names t.val
  let F := fun (x : V → Fin p) => fits m (fun i => (x (Fin.ofNat m i)).val)
  let Word := V → Fin p
  let reader := fun (q : Nat) (out : Word → Prop) =>
    ∃ (start : Fin q) (stepAt : Nat → Fin q → Fin p → Fin q) (reject : Fin q → Prop),
      ∀ x : Word, out x ↔ reject ((List.range p).foldl
        (fun state i => stepAt i state (x (Fin.ofNat p i))) start)
  let near := fun (x y : Word) => ∃ σ : Equiv.Perm V,
    (∀ i : V, Nat.dist (σ i).val i.val ≤ 1) ∧ ∀ i : V, y i = x (σ i)
  let soundFamily := fun (B : Finset Word) =>
    reader 3 (fun x => x ∈ B) ∧ ∀ x ∈ B, ¬ F x
  ∀ B : Finset Word,
    (soundFamily B → B.card ≤ Nat.fib (p+1)) ∧
    ((soundFamily B ∧ B.card = Nat.fib (p+1)) ↔
      ∃ x : Word, ¬ F x ∧ ∀ y : Word, y ∈ B ↔ near x y) := by
  classical
  intro k n p m V h bottom fits F Word reader near soundFamily B
  have geo (x : Word) : F x ↔ ¬ Function.Bijective x := by
    dsimp only [F,fits,n,p,h,bottom,m]
    convert fits_iff_not_bijective k x
  have old := bound_and_construction k B
  refine ⟨old.1,⟨?_,old.2⟩⟩
  rintro ⟨⟨⟨q,step,rej,hr⟩,hs⟩,sz⟩
  obtain ⟨x,hx,hb⟩ := fib_center (p := p) (by dsimp only [p,n]; omega) (by dsimp only [p,n]; omega) B q step rej hr
    (fun x hx => by by_contra h; exact hs x hx ((geo x).2 h)) sz
  exact ⟨x,fun h => (geo x).1 h hx,hb⟩
