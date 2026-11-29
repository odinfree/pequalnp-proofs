import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2537_aux

open scoped Classical
open MeasureTheory

def step3 (a b : Fin 3) : Int :=
  if (a.val + 1) % 3 = b.val then 1 else -1

lemma step3_horiz_zero : ∀ a : Fin 3, a ≠ 0 → step3 0 a + step3 a 0 = 0 := by
  decide

lemma step3_horiz_one : ∀ a : Fin 3, a ≠ 1 → step3 1 a + step3 a 1 = 0 := by
  decide

lemma step3_mod3 : ∀ a b : Fin 3, a ≠ b → ((a.val : Int) + step3 a b) % 3 = (b.val : Int) := by
  decide

lemma step3_val_eq : ∀ a b : Fin 3, a ≠ b → (step3 a b = 1 ∨ step3 a b = -1) := by
  decide

def T : Nat → Int → Nat
  | 0, m => if m = 0 then 1 else 0
  | h + 1, m => T h (m - 1) + T h m + T h (m + 1)

lemma T_symm (h : Nat) : ∀ m : Int, T h (-m) = T h m := by
  induction h with
  | zero =>
    intro m
    simp only [T, neg_eq_zero]
  | succ h ih =>
    intro m
    simp only [T]
    have h1 : -m - 1 = -(m + 1) := by omega
    have h2 : -m + 1 = -(m - 1) := by omega
    rw [h1, h2, ih (m + 1), ih m, ih (m - 1)]
    omega

lemma T_eq_zero_of_lt (h : Nat) : ∀ m : Int, (h : Int) < |m| → T h m = 0 := by
  induction h with
  | zero =>
    intro m hm
    have hne : m ≠ 0 := by
      intro h0; subst h0; simp at hm
    simp [T, hne]
  | succ h ih =>
    intro m hm
    simp only [T]
    have h1 : (h : Int) < |m - 1| := by
      have := abs_sub_abs_le_abs_sub m 1
      simp at hm ⊢
      rcases le_or_gt 0 m with hge | hlt
      · rw [abs_of_nonneg hge] at hm
        rw [abs_of_nonneg (by omega)]; omega
      · rw [abs_of_neg hlt] at hm
        rw [abs_of_neg (by omega)]; omega
    have h2 : (h : Int) < |m| := by
      push_cast at hm; omega
    have h3 : (h : Int) < |m + 1| := by
      rcases le_or_gt 0 m with hge | hlt
      · rw [abs_of_nonneg hge] at hm
        rw [abs_of_nonneg (by omega)]; push_cast at hm; omega
      · rw [abs_of_neg hlt] at hm
        rw [abs_of_neg (by omega)]; push_cast at hm; omega
    rw [ih _ h1, ih _ h2, ih _ h3]

lemma T_pos_iff (h : Nat) : ∀ m : Int, 0 < T h m ↔ |m| ≤ (h : Int) := by
  induction h with
  | zero =>
    intro m
    simp only [T, Nat.cast_zero]
    by_cases hm : m = 0
    · subst hm; simp
    · simp only [hm, ↓reduceIte, lt_self_iff_false, false_iff, not_le]
      exact abs_pos.mpr hm
  | succ h ih =>
    intro m
    constructor
    · intro hpos
      by_contra hgt
      push Not at hgt
      have := T_eq_zero_of_lt (h + 1) m hgt
      omega
    · intro hle
      simp only [T]
      push_cast at hle
      by_cases hm : |m| ≤ (h : Int)
      · have := (ih m).mpr hm; omega
      · by_cases hpos : 0 ≤ m
        · have h1 : |m - 1| ≤ (h : Int) := by
            rw [abs_of_nonneg hpos] at hle hm
            rw [abs_of_nonneg (by omega)]; omega
          have := (ih (m - 1)).mpr h1; omega
        · have h1 : |m + 1| ≤ (h : Int) := by
            rw [abs_of_neg (by omega)] at hle hm
            rw [abs_of_nonpos (by omega)]; omega
          have := (ih (m + 1)).mpr h1; omega

-- Log-concavity / TP2 of T h
lemma T_tp2 (h : Nat) : ∀ i j : Int, i ≤ j →
    T h (i - 1) * T h (j + 1) ≤ T h i * T h j := by
  have hstrong : ∀ h : Nat, ∀ i j : Int, i ≤ j →
      (∀ d : Int, 0 ≤ d → T h (i - d) * T h (j + d) ≤ T h i * T h j) := by
    intro h
    induction h with
    | zero =>
      intro i j hij d hd
      by_cases hi : i - d = 0 ∧ j + d = 0
      · have h1 : i = 0 := by omega
        have h2 : j = 0 := by omega
        have h3 : d = 0 := by omega
        subst h1; subst h2; subst h3; simp [T]
      · have hzero : T 0 (i - d) * T 0 (j + d) = 0 := by
          simp only [T]
          split_ifs with h1 h2
          · exact (hi ⟨h1, h2⟩).elim
          · simp
          · simp
          · simp
        rw [hzero]; exact Nat.zero_le _
    | succ h ih =>
      -- First prove adjacent TP2 for T (h + 1)
      have hadj : ∀ u v : Int, u ≤ v →
          T (h + 1) (u - 1) * T (h + 1) (v + 1) ≤ T (h + 1) u * T (h + 1) v := by
        intro u v huv
        simp only [T]
        have hsub1 : u - 1 + 1 = u := by omega
        have hsub2 : v + 1 - 1 = v := by omega
        rw [hsub1, hsub2]
        have q1 : T h (u - 1 - 1) * T h v ≤ T h (u - 1) * T h (v - 1) := by
          have := ih (u - 1) (v - 1) (by omega) 1 (by omega)
          have e1 : v - 1 + 1 = v := by omega
          rwa [e1] at this
        have q2 : T h (u - 1 - 1) * T h (v + 1) ≤ T h u * T h (v - 1) := by
          by_cases heq : u = v
          · subst heq
            rw [mul_comm (T h u) (T h (u - 1))]
            exact ih (u - 1) u (by omega) 1 (by omega)
          · have := ih u (v - 1) (by omega) 2 (by omega)
            have e1 : u - 2 = u - 1 - 1 := by omega
            have e2 : v - 1 + 2 = v + 1 := by omega
            rwa [e1, e2] at this
        have q3 : T h (u - 1 - 1) * T h (v + 1 + 1) ≤ T h (u + 1) * T h (v - 1) := by
          by_cases h0 : u = v
          · subst h0
            rw [mul_comm (T h (u + 1)) (T h (u - 1))]
            exact ih (u - 1) (u + 1) (by omega) 1 (by omega)
          · by_cases h1 : v = u + 1
            · subst h1
              rw [mul_comm (T h (u + 1)) (T h (u + 1 - 1))]
              have := ih u (u + 1) (by omega) 2 (by omega)
              have e1 : u - 2 = u - 1 - 1 := by omega
              have e2 : u + 1 + 2 = u + 1 + 1 + 1 := by omega
              have e3 : u + 1 - 1 = u := by omega
              rw [e3]; rwa [e1, e2] at this
            · have := ih (u + 1) (v - 1) (by omega) 3 (by omega)
              have e1 : u + 1 - 3 = u - 1 - 1 := by omega
              have e2 : v - 1 + 3 = v + 1 + 1 := by omega
              rwa [e1, e2] at this
        have q4 : T h (u - 1) * T h (v + 1 + 1) ≤ T h (u + 1) * T h v := by
          by_cases h0 : u = v
          · subst h0
            rw [mul_comm (T h (u + 1)) (T h u)]
            exact ih u (u + 1) (by omega) 1 (by omega)
          · have := ih (u + 1) v (by omega) 2 (by omega)
            have e1 : u + 1 - 2 = u - 1 := by omega
            have e2 : v + 2 = v + 1 + 1 := by omega
            rwa [e1, e2] at this
        have q5 : T h u * T h (v + 1 + 1) ≤ T h (u + 1) * T h (v + 1) := by
          have := ih (u + 1) (v + 1) (by omega) 1 (by omega)
          have e1 : u + 1 - 1 = u := by omega
          rwa [e1] at this
        have hmul1 : (T h (u - 1 - 1) + T h (u - 1) + T h u) * (T h v + T h (v + 1) + T h (v + 1 + 1)) =
            T h (u - 1 - 1) * T h v + T h (u - 1 - 1) * T h (v + 1) + T h (u - 1 - 1) * T h (v + 1 + 1) +
            T h (u - 1) * T h v + T h (u - 1) * T h (v + 1) + T h (u - 1) * T h (v + 1 + 1) +
            T h u * T h v + T h u * T h (v + 1) + T h u * T h (v + 1 + 1) := by ring
        have hmul2 : (T h (u - 1) + T h u + T h (u + 1)) * (T h (v - 1) + T h v + T h (v + 1)) =
            T h (u - 1) * T h (v - 1) + T h (u - 1) * T h v + T h (u - 1) * T h (v + 1) +
            T h u * T h (v - 1) + T h u * T h v + T h u * T h (v + 1) +
            T h (u + 1) * T h (v - 1) + T h (u + 1) * T h v + T h (u + 1) * T h (v + 1) := by ring
        rw [hmul1, hmul2]
        omega
      -- Deduce general d >= 0 from adjacent TP2 + no internal zeros of T (h + 1)
      intro i j hij d hd
      lift d to Nat using hd
      induction d generalizing i j with
      | zero => simp
      | succ d ihd =>
        have hstep : T (h + 1) (i - (d + 1 : Nat)) * T (h + 1) (j + (d + 1 : Nat)) ≤
            T (h + 1) (i - d) * T (h + 1) (j + d) := by
          have h1 := hadj (i - d) (j + d) (by omega)
          have e1 : i - d - 1 = i - (d + 1 : Nat) := by push_cast; omega
          have e2 : j + d + 1 = j + (d + 1 : Nat) := by push_cast; omega
          rwa [e1, e2] at h1
        exact le_trans hstep (ihd i j hij)
  intro i j hij
  exact hstrong h i j hij 1 (by omega)

-- Two-column strip counting
abbrev Strip (h : Nat) :=
  {p : (Fin (h + 1) → Fin 3) × (Fin (h + 1) → Fin 3) //
    p.1 0 = 1 ∧ p.2 0 = 0 ∧
    (∀ j : Fin (h + 1), p.1 j ≠ p.2 j) ∧
    (∀ j : Fin h, p.1 j.castSucc ≠ p.1 j.succ ∧ p.2 j.castSucc ≠ p.2 j.succ)}

def stripRise {h : Nat} (p : Strip h) : Int :=
  ∑ j : Fin h, step3 (p.val.2 j.castSucc) (p.val.2 j.succ)

def stripDiff {h : Nat} (p : Strip h) : Int :=
  step3 (p.val.1 (Fin.last h)) (p.val.2 (Fin.last h))

noncomputable def countS (h : Nat) (v : Int) : Nat :=
  (Finset.univ.filter (fun p : Strip h => stripDiff p = -1 ∧ stripRise p = v)).card

noncomputable def countU (h : Nat) (v : Int) : Nat :=
  (Finset.univ.filter (fun p : Strip h => stripDiff p = 1 ∧ stripRise p = v)).card

lemma stripRise_mod3 {h : Nat} (p : Strip h) :
    stripRise p % 3 = ((p.val.2 (Fin.last h)).val : Int) := by
  have hsum : stripRise p =
      ∑ j ∈ Finset.range h,
        step3 (p.val.2 ⟨j % (h + 1), Nat.mod_lt _ (Nat.succ_pos h)⟩)
          (p.val.2 ⟨(j + 1) % (h + 1), Nat.mod_lt _ (Nat.succ_pos h)⟩) := by
    unfold stripRise
    refine Finset.sum_bij (fun j _ => j.val) ?_ ?_ ?_ ?_
    · intro j _; exact Finset.mem_range.mpr j.isLt
    · intro j1 _ j2 _ heq; exact Fin.ext heq
    · intro r hr; exact ⟨⟨r, Finset.mem_range.mp hr⟩, Finset.mem_univ _, rfl⟩
    · intro j _
      have e1 : (⟨j.val % (h + 1), Nat.mod_lt _ (Nat.succ_pos h)⟩ : Fin (h + 1)) = j.castSucc :=
        Fin.ext (Nat.mod_eq_of_lt (by omega))
      have e2 : (⟨(j.val + 1) % (h + 1), Nat.mod_lt _ (Nat.succ_pos h)⟩ : Fin (h + 1)) = j.succ :=
        Fin.ext (Nat.mod_eq_of_lt (by omega))
      rw [e1, e2]
  have haux : ∀ m : Nat, (hm : m ≤ h) →
      (∑ j ∈ Finset.range m,
        step3 (p.val.2 ⟨j % (h + 1), Nat.mod_lt _ (Nat.succ_pos h)⟩)
          (p.val.2 ⟨(j + 1) % (h + 1), Nat.mod_lt _ (Nat.succ_pos h)⟩)) % 3 =
      ((p.val.2 ⟨m, by omega⟩).val : Int) := by
    intro m
    induction m with
    | zero => intro _; simp [p.property.2.1]
    | succ m ih =>
      intro hm
      rw [Finset.sum_range_succ]
      have e1 : (⟨m % (h + 1), Nat.mod_lt _ (Nat.succ_pos h)⟩ : Fin (h + 1)) = (⟨m, by omega⟩ : Fin h).castSucc :=
        Fin.ext (Nat.mod_eq_of_lt (by omega))
      have e2 : (⟨(m + 1) % (h + 1), Nat.mod_lt _ (Nat.succ_pos h)⟩ : Fin (h + 1)) = (⟨m, by omega⟩ : Fin h).succ :=
        Fin.ext (Nat.mod_eq_of_lt (by omega))
      rw [e1, e2, Int.add_emod, ih (by omega)]
      have h3 := step3_mod3 _ _ (p.property.2.2.2 ⟨m, by omega⟩).2
      rw [Int.add_emod] at h3
      have hval : ((p.val.2 ⟨m, by omega⟩).val : Int) % 3 = ((p.val.2 ⟨m, by omega⟩).val : Int) :=
        Int.emod_eq_of_lt (by omega) (by omega)
      change (((p.val.2 ⟨m, by omega⟩).val : Int) % 3 +
          step3 (p.val.2 (⟨m, by omega⟩ : Fin h).castSucc) (p.val.2 (⟨m, by omega⟩ : Fin h).succ) % 3) % 3 =
        ((p.val.2 ⟨m + 1, by omega⟩).val : Int) at h3
      rwa [hval] at h3
  rw [hsum]
  simpa [Fin.last] using haux h le_rfl

lemma strip_end_iff {h : Nat} (p : Strip h) :
    (p.val.1 (Fin.last h) = 0 ∧ p.val.2 (Fin.last h) = 1) ↔
      (stripDiff p = 1 ∧ stripRise p % 3 = 1) := by
  have hne := p.property.2.2.1 (Fin.last h)
  have hm := stripRise_mod3 p
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · simp [stripDiff, h1, h2, step3]
    · rw [hm, h2]; rfl
  · rintro ⟨hd, hr⟩
    have h2val : (p.val.2 (Fin.last h)).val = 1 := by
      have : ((p.val.2 (Fin.last h)).val : Int) = 1 := by rw [← hm, hr]
      omega
    have h2 : p.val.2 (Fin.last h) = 1 := Fin.ext h2val
    have h1 : p.val.1 (Fin.last h) = 0 := by
      have hd' : step3 (p.val.1 (Fin.last h)) 1 = 1 := by
        change step3 (p.val.1 (Fin.last h)) (p.val.2 (Fin.last h)) = 1 at hd
        rwa [h2] at hd
      have hne' : p.val.1 (Fin.last h) ≠ 1 := by rwa [h2] at hne
      generalize p.val.1 (Fin.last h) = a at hd' hne' ⊢
      fin_cases a <;> simp_all [step3]
    exact ⟨h1, h2⟩

def extendStrip {h : Nat} (p : Strip h) (c0 c1 : Fin 3)
    (h01 : c0 ≠ c1) (hc0 : p.val.1 (Fin.last h) ≠ c0) (hc1 : p.val.2 (Fin.last h) ≠ c1) :
    Strip (h + 1) :=
  ⟨(Fin.snoc p.val.1 c0, Fin.snoc p.val.2 c1), by
    refine ⟨by simp [p.property.1], by simp [p.property.2.1], ?_, ?_⟩
    · intro j
      refine Fin.lastCases ?_ ?_ j
      · simpa using h01
      · intro i; simpa using p.property.2.2.1 i
    · intro j
      refine Fin.lastCases ?_ ?_ j
      · simpa using ⟨hc0, hc1⟩
      · intro i
        have hstep := p.property.2.2.2 i
        dsimp only
        rw [Fin.succ_castSucc]
        simpa only [Fin.snoc_castSucc] using hstep⟩

lemma extendStrip_rise {h : Nat} (p : Strip h) (c0 c1 : Fin 3)
    (h01 : c0 ≠ c1) (hc0 : p.val.1 (Fin.last h) ≠ c0) (hc1 : p.val.2 (Fin.last h) ≠ c1) :
    stripRise (extendStrip p c0 c1 h01 hc0 hc1) =
      stripRise p + step3 (p.val.2 (Fin.last h)) c1 := by
  unfold stripRise extendStrip
  rw [Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    dsimp only
    rw [Fin.succ_castSucc]
    simp only [Fin.snoc_castSucc]
  · simp

lemma extendStrip_diff {h : Nat} (p : Strip h) (c0 c1 : Fin 3)
    (h01 : c0 ≠ c1) (hc0 : p.val.1 (Fin.last h) ≠ c0) (hc1 : p.val.2 (Fin.last h) ≠ c1) :
    stripDiff (extendStrip p c0 c1 h01 hc0 hc1) = step3 c0 c1 := by
  simp [stripDiff, extendStrip]

def truncStrip {h : Nat} (q : Strip (h + 1)) : Strip h :=
  ⟨(fun j => q.val.1 j.castSucc, fun j => q.val.2 j.castSucc), by
    refine ⟨q.property.1, q.property.2.1, fun j => q.property.2.2.1 j.castSucc, fun j => ?_⟩
    have hstep := q.property.2.2.2 j.castSucc
    rw [Fin.succ_castSucc] at hstep
    exact hstep⟩

lemma truncStrip_rise {h : Nat} (q : Strip (h + 1)) :
    stripRise q = stripRise (truncStrip q) +
      step3 (q.val.2 (Fin.last h).castSucc) (q.val.2 (Fin.last (h + 1))) := by
  unfold stripRise truncStrip
  rw [Fin.sum_univ_castSucc]
  rfl

-- Helper for transitions of a valid pair (a, b) with a != b
lemma pair_step_cases : ∀ a b c d : Fin 3, a ≠ b → c ≠ d → a ≠ c → b ≠ d →
    (step3 a b = -1 ∧ step3 c d = -1 ∧ (step3 b d = 1 ∨ step3 b d = -1)) ∨
    (step3 a b = -1 ∧ step3 c d = 1 ∧ step3 b d = 1) ∨
    (step3 a b = 1 ∧ step3 c d = 1 ∧ (step3 b d = 1 ∨ step3 b d = -1)) ∨
    (step3 a b = 1 ∧ step3 c d = -1 ∧ step3 b d = -1) := by
  decide

lemma pair_next_unique : ∀ a b : Fin 3, a ≠ b →
    ∀ s1 : Int, (s1 = 1 ∨ s1 = -1) →
    ∀ d2 : Int, (d2 = 1 ∨ d2 = -1) →
    (step3 a b = -1 ∧ d2 = 1 ∧ s1 = -1 →
      ∀ c d : Fin 3, ¬ (c ≠ d ∧ a ≠ c ∧ b ≠ d ∧ step3 b d = s1 ∧ step3 c d = d2)) ∧
    (step3 a b = 1 ∧ d2 = -1 ∧ s1 = 1 →
      ∀ c d : Fin 3, ¬ (c ≠ d ∧ a ≠ c ∧ b ≠ d ∧ step3 b d = s1 ∧ step3 c d = d2)) ∧
    (¬ (step3 a b = -1 ∧ d2 = 1 ∧ s1 = -1) → ¬ (step3 a b = 1 ∧ d2 = -1 ∧ s1 = 1) →
      ∃! cd : Fin 3 × Fin 3, cd.1 ≠ cd.2 ∧ a ≠ cd.1 ∧ b ≠ cd.2 ∧
        step3 b cd.2 = s1 ∧ step3 cd.1 cd.2 = d2) := by
  intro a b hab s1 hs1 d2 hd2
  rcases hs1 with rfl | rfl <;> rcases hd2 with rfl | rfl
  · refine ⟨by intro h; omega, ?_, ?_⟩
    · revert a b hab; decide
    · intro _ h2
      let d : Fin 3 := ⟨(b.val + 1) % 3, by omega⟩
      let c : Fin 3 := ⟨(d.val + 2) % 3, by omega⟩
      refine ⟨(c, d), ?_, ?_⟩
      · revert a b hab h2; decide
      · intro ⟨c', d'⟩ hcd
        revert a b hab h2 c' d' hcd; decide
  · refine ⟨by intro h; omega, ?_, ?_⟩
    · revert a b hab; decide
    · intro _ h2
      let d : Fin 3 := ⟨(b.val + 1) % 3, by omega⟩
      let c : Fin 3 := ⟨(d.val + 1) % 3, by omega⟩
      refine ⟨(c, d), ?_, ?_⟩
      · revert a b hab h2; decide
      · intro ⟨c', d'⟩ hcd
        revert a b hab h2 c' d' hcd; decide
  · refine ⟨?_, by intro h; omega, ?_⟩
    · revert a b hab; decide
    · intro h1 _
      let d : Fin 3 := ⟨(b.val + 2) % 3, by omega⟩
      let c : Fin 3 := ⟨(d.val + 2) % 3, by omega⟩
      refine ⟨(c, d), ?_, ?_⟩
      · revert a b hab h1; decide
      · intro ⟨c', d'⟩ hcd
        revert a b hab h1 c' d' hcd; decide
  · refine ⟨by intro h; omega, by intro h; omega, ?_⟩
    · intro _ _
      let d : Fin 3 := ⟨(b.val + 2) % 3, by omega⟩
      let c : Fin 3 := ⟨(d.val + 1) % 3, by omega⟩
      refine ⟨(c, d), ?_, ?_⟩
      · revert a b hab; decide
      · intro ⟨c', d'⟩ hcd
        revert a b hab c' d' hcd; decide

lemma countS_succ (h : Nat) (v : Int) :
    countS (h + 1) v = countS h (v - 1) + countS h (v + 1) + countU h (v + 1) := by
  let L := Finset.univ.filter (fun q : Strip (h + 1) => stripDiff q = -1 ∧ stripRise q = v)
  let L1 := L.filter (fun q => stripDiff (truncStrip q) = -1 ∧
    step3 (q.val.2 (Fin.last h).castSucc) (q.val.2 (Fin.last (h + 1))) = 1)
  let L2 := L.filter (fun q => stripDiff (truncStrip q) = -1 ∧
    step3 (q.val.2 (Fin.last h).castSucc) (q.val.2 (Fin.last (h + 1))) = -1)
  let L3 := L.filter (fun q => stripDiff (truncStrip q) = 1 ∧
    step3 (q.val.2 (Fin.last h).castSucc) (q.val.2 (Fin.last (h + 1))) = -1)
  have hpart : L = L1 ∪ L2 ∪ L3 := by
    ext q
    simp only [L1, L2, L3, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hq
      have hq' := (Finset.mem_filter.mp hq).2
      have hne1 := q.property.2.2.1 (Fin.last h).castSucc
      have hne2 := q.property.2.2.1 (Fin.last (h + 1))
      have hadj := q.property.2.2.2 (Fin.last h)
      have hcases := pair_step_cases _ _ _ _ hne1 hne2 hadj.1 hadj.2
      have hdq : step3 (q.val.1 (Fin.last (h + 1))) (q.val.2 (Fin.last (h + 1))) = -1 := hq'.1
      rcases hcases with ⟨ha, _, hb | hb⟩ | ⟨_, hc, _⟩ | ⟨_, hc, _⟩ | ⟨ha, _, hb⟩
      · exact Or.inl (Or.inl ⟨hq, ha, hb⟩)
      · exact Or.inl (Or.inr ⟨hq, ha, hb⟩)
      · omega
      · omega
      · exact Or.inr ⟨hq, ha, hb⟩
    · rintro ((⟨hq, _⟩ | ⟨hq, _⟩) | ⟨hq, _⟩) <;> exact hq
  have hd12 : Disjoint L1 L2 := by
    rw [Finset.disjoint_left]; intro q h1 h2
    have a := (Finset.mem_filter.mp h1).2.2
    have b := (Finset.mem_filter.mp h2).2.2
    omega
  have hd13 : Disjoint L1 L3 := by
    rw [Finset.disjoint_left]; intro q h1 h2
    have a := (Finset.mem_filter.mp h1).2.1
    have b := (Finset.mem_filter.mp h2).2.1
    omega
  have hd23 : Disjoint L2 L3 := by
    rw [Finset.disjoint_left]; intro q h1 h2
    have a := (Finset.mem_filter.mp h1).2.1
    have b := (Finset.mem_filter.mp h2).2.1
    omega
  have hbij : ∀ (d0 s1 : Int), (d0 = -1 ∨ d0 = 1) → (s1 = 1 ∨ s1 = -1) →
      ¬ (d0 = 1 ∧ s1 = 1) →
      (L.filter (fun q => stripDiff (truncStrip q) = d0 ∧
        step3 (q.val.2 (Fin.last h).castSucc) (q.val.2 (Fin.last (h + 1))) = s1)).card =
      (Finset.univ.filter (fun p : Strip h => stripDiff p = d0 ∧ stripRise p = v - s1)).card := by
    intro d0 s1 hd0 hs1 hnot
    refine Finset.card_bij (fun q _ => truncStrip q) ?_ ?_ ?_
    · intro q hq
      obtain ⟨hqL, hdt, hst⟩ := Finset.mem_filter.mp hq
      have hq' := (Finset.mem_filter.mp hqL).2
      have htr := truncStrip_rise q
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdt, ?_⟩
      omega
    · intro q1 hq1 q2 hq2 htr
      obtain ⟨hq1L, hd1, hs1'⟩ := Finset.mem_filter.mp hq1
      obtain ⟨hq2L, hd2, hs2'⟩ := Finset.mem_filter.mp hq2
      have heq_prefix : ∀ j : Fin (h + 1), q1.val.1 j.castSucc = q2.val.1 j.castSucc ∧
          q1.val.2 j.castSucc = q2.val.2 j.castSucc := by
        intro j
        have h1 := congrArg (fun p : Strip h => p.val.1 j) htr
        have h2 := congrArg (fun p : Strip h => p.val.2 j) htr
        exact ⟨h1, h2⟩
      have hlast_eq : (q1.val.1 (Fin.last (h + 1)), q1.val.2 (Fin.last (h + 1))) =
          (q2.val.1 (Fin.last (h + 1)), q2.val.2 (Fin.last (h + 1))) := by
        have hne := q1.property.2.2.1 (Fin.last h).castSucc
        have huniq := (pair_next_unique _ _ hne s1 hs1 (-1) (Or.inr rfl)).2.2
          (by intro hc; omega)
          (by intro hc; apply hnot; exact ⟨by rw [← hd1]; exact hc.1, hc.2.2⟩)
        obtain ⟨cd, _, hcd_u⟩ := huniq
        have h1 : (q1.val.1 (Fin.last (h + 1)), q1.val.2 (Fin.last (h + 1))) = cd :=
          hcd_u _ ⟨q1.property.2.2.1 (Fin.last (h + 1)), (q1.property.2.2.2 (Fin.last h)).1,
            (q1.property.2.2.2 (Fin.last h)).2, hs1', (Finset.mem_filter.mp hq1L).2.1⟩
        have h2 : (q2.val.1 (Fin.last (h + 1)), q2.val.2 (Fin.last (h + 1))) = cd := by
          apply hcd_u
          have hp := heq_prefix (Fin.last h)
          rw [hp.1, hp.2]
          exact ⟨q2.property.2.2.1 (Fin.last (h + 1)), (q2.property.2.2.2 (Fin.last h)).1,
            (q2.property.2.2.2 (Fin.last h)).2, hs2', (Finset.mem_filter.mp hq2L).2.1⟩
        exact h1.trans h2.symm
      apply Subtype.ext
      apply Prod.ext <;> funext j <;> refine Fin.lastCases ?_ ?_ j
      · exact congrArg Prod.fst hlast_eq
      · intro i; exact (heq_prefix i).1
      · exact congrArg Prod.snd hlast_eq
      · intro i; exact (heq_prefix i).2
    · intro p hp
      obtain ⟨_, hdp, hrp⟩ := Finset.mem_filter.mp hp
      have hne := p.property.2.2.1 (Fin.last h)
      have huniq := (pair_next_unique _ _ hne s1 hs1 (-1) (Or.inr rfl)).2.2
        (by intro hc; omega)
        (by intro hc; apply hnot; exact ⟨by rw [← hdp]; exact hc.1, hc.2.2⟩)
      obtain ⟨⟨c0, c1⟩, ⟨h01, hc0, hc1, hst, hdc⟩, _⟩ := huniq
      let q := extendStrip p c0 c1 h01 hc0 hc1
      have htr : truncStrip q = p := by
        apply Subtype.ext; apply Prod.ext <;> funext i <;> simp [truncStrip, q, extendStrip]
      refine ⟨q, ?_, htr⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_, ?_⟩
      · exact (extendStrip_diff p c0 c1 h01 hc0 hc1).trans hdc
      · rw [extendStrip_rise, hrp, hst]; omega
      · rw [htr]; exact hdp
      · simpa [q, extendStrip] using hst
  show L.card = countS h (v - 1) + countS h (v + 1) + countU h (v + 1)
  rw [hpart, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
    Finset.card_union_of_disjoint hd12]
  have e1 := hbij (-1) 1 (Or.inl rfl) (Or.inl rfl) (by omega)
  have e2 := hbij (-1) (-1) (Or.inl rfl) (Or.inr rfl) (by omega)
  have e3 := hbij 1 (-1) (Or.inr rfl) (Or.inr rfl) (by omega)
  have hv1 : v - (-1 : Int) = v + 1 := by omega
  rw [hv1] at e2 e3
  rw [e1, e2, e3]
  rfl

lemma countU_succ (h : Nat) (v : Int) :
    countU (h + 1) v = countU h (v - 1) + countU h (v + 1) + countS h (v - 1) := by
  let L := Finset.univ.filter (fun q : Strip (h + 1) => stripDiff q = 1 ∧ stripRise q = v)
  let L1 := L.filter (fun q => stripDiff (truncStrip q) = 1 ∧
    step3 (q.val.2 (Fin.last h).castSucc) (q.val.2 (Fin.last (h + 1))) = 1)
  let L2 := L.filter (fun q => stripDiff (truncStrip q) = 1 ∧
    step3 (q.val.2 (Fin.last h).castSucc) (q.val.2 (Fin.last (h + 1))) = -1)
  let L3 := L.filter (fun q => stripDiff (truncStrip q) = -1 ∧
    step3 (q.val.2 (Fin.last h).castSucc) (q.val.2 (Fin.last (h + 1))) = 1)
  have hpart : L = L1 ∪ L2 ∪ L3 := by
    ext q
    simp only [L1, L2, L3, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hq
      have hq' := (Finset.mem_filter.mp hq).2
      have hne1 := q.property.2.2.1 (Fin.last h).castSucc
      have hne2 := q.property.2.2.1 (Fin.last (h + 1))
      have hadj := q.property.2.2.2 (Fin.last h)
      have hcases := pair_step_cases _ _ _ _ hne1 hne2 hadj.1 hadj.2
      have hdq : step3 (q.val.1 (Fin.last (h + 1))) (q.val.2 (Fin.last (h + 1))) = 1 := hq'.1
      rcases hcases with ⟨_, hc, _⟩ | ⟨ha, _, hb⟩ | ⟨ha, _, hb | hb⟩ | ⟨_, hc, _⟩
      · omega
      · exact Or.inr ⟨hq, ha, hb⟩
      · exact Or.inl (Or.inl ⟨hq, ha, hb⟩)
      · exact Or.inl (Or.inr ⟨hq, ha, hb⟩)
      · omega
    · rintro ((⟨hq, _⟩ | ⟨hq, _⟩) | ⟨hq, _⟩) <;> exact hq
  have hd12 : Disjoint L1 L2 := by
    rw [Finset.disjoint_left]; intro q h1 h2
    have a := (Finset.mem_filter.mp h1).2.2
    have b := (Finset.mem_filter.mp h2).2.2
    omega
  have hd13 : Disjoint L1 L3 := by
    rw [Finset.disjoint_left]; intro q h1 h2
    have a := (Finset.mem_filter.mp h1).2.1
    have b := (Finset.mem_filter.mp h2).2.1
    omega
  have hd23 : Disjoint L2 L3 := by
    rw [Finset.disjoint_left]; intro q h1 h2
    have a := (Finset.mem_filter.mp h1).2.1
    have b := (Finset.mem_filter.mp h2).2.1
    omega
  have hbij : ∀ (d0 s1 : Int), (d0 = -1 ∨ d0 = 1) → (s1 = 1 ∨ s1 = -1) →
      ¬ (d0 = -1 ∧ s1 = -1) →
      (L.filter (fun q => stripDiff (truncStrip q) = d0 ∧
        step3 (q.val.2 (Fin.last h).castSucc) (q.val.2 (Fin.last (h + 1))) = s1)).card =
      (Finset.univ.filter (fun p : Strip h => stripDiff p = d0 ∧ stripRise p = v - s1)).card := by
    intro d0 s1 hd0 hs1 hnot
    refine Finset.card_bij (fun q _ => truncStrip q) ?_ ?_ ?_
    · intro q hq
      obtain ⟨hqL, hdt, hst⟩ := Finset.mem_filter.mp hq
      have hq' := (Finset.mem_filter.mp hqL).2
      have htr := truncStrip_rise q
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdt, ?_⟩
      omega
    · intro q1 hq1 q2 hq2 htr
      obtain ⟨hq1L, hd1, hs1'⟩ := Finset.mem_filter.mp hq1
      obtain ⟨hq2L, hd2, hs2'⟩ := Finset.mem_filter.mp hq2
      have heq_prefix : ∀ j : Fin (h + 1), q1.val.1 j.castSucc = q2.val.1 j.castSucc ∧
          q1.val.2 j.castSucc = q2.val.2 j.castSucc := by
        intro j
        exact ⟨congrArg (fun p : Strip h => p.val.1 j) htr,
          congrArg (fun p : Strip h => p.val.2 j) htr⟩
      have hlast_eq : (q1.val.1 (Fin.last (h + 1)), q1.val.2 (Fin.last (h + 1))) =
          (q2.val.1 (Fin.last (h + 1)), q2.val.2 (Fin.last (h + 1))) := by
        have hne := q1.property.2.2.1 (Fin.last h).castSucc
        have huniq := (pair_next_unique _ _ hne s1 hs1 1 (Or.inl rfl)).2.2
          (by intro hc; apply hnot; exact ⟨by rw [← hd1]; exact hc.1, hc.2.2⟩)
          (by intro hc; omega)
        obtain ⟨cd, _, hcd_u⟩ := huniq
        have h1 : (q1.val.1 (Fin.last (h + 1)), q1.val.2 (Fin.last (h + 1))) = cd :=
          hcd_u _ ⟨q1.property.2.2.1 (Fin.last (h + 1)), (q1.property.2.2.2 (Fin.last h)).1,
            (q1.property.2.2.2 (Fin.last h)).2, hs1', (Finset.mem_filter.mp hq1L).2.1⟩
        have h2 : (q2.val.1 (Fin.last (h + 1)), q2.val.2 (Fin.last (h + 1))) = cd := by
          apply hcd_u
          have hp := heq_prefix (Fin.last h)
          rw [hp.1, hp.2]
          exact ⟨q2.property.2.2.1 (Fin.last (h + 1)), (q2.property.2.2.2 (Fin.last h)).1,
            (q2.property.2.2.2 (Fin.last h)).2, hs2', (Finset.mem_filter.mp hq2L).2.1⟩
        exact h1.trans h2.symm
      apply Subtype.ext
      apply Prod.ext <;> funext j <;> refine Fin.lastCases ?_ ?_ j
      · exact congrArg Prod.fst hlast_eq
      · intro i; exact (heq_prefix i).1
      · exact congrArg Prod.snd hlast_eq
      · intro i; exact (heq_prefix i).2
    · intro p hp
      obtain ⟨_, hdp, hrp⟩ := Finset.mem_filter.mp hp
      have hne := p.property.2.2.1 (Fin.last h)
      have huniq := (pair_next_unique _ _ hne s1 hs1 1 (Or.inl rfl)).2.2
        (by intro hc; apply hnot; exact ⟨by rw [← hdp]; exact hc.1, hc.2.2⟩)
        (by intro hc; omega)
      obtain ⟨⟨c0, c1⟩, ⟨h01, hc0, hc1, hst, hdc⟩, _⟩ := huniq
      let q := extendStrip p c0 c1 h01 hc0 hc1
      have htr : truncStrip q = p := by
        apply Subtype.ext; apply Prod.ext <;> funext i <;> simp [truncStrip, q, extendStrip]
      refine ⟨q, ?_, htr⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_, ?_⟩
      · exact (extendStrip_diff p c0 c1 h01 hc0 hc1).trans hdc
      · rw [extendStrip_rise, hrp, hst]; omega
      · rw [htr]; exact hdp
      · simpa [q, extendStrip] using hst
  show L.card = countU h (v - 1) + countU h (v + 1) + countS h (v - 1)
  rw [hpart, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
    Finset.card_union_of_disjoint hd12]
  have e1 := hbij 1 1 (Or.inr rfl) (Or.inl rfl) (by omega)
  have e2 := hbij 1 (-1) (Or.inr rfl) (Or.inr rfl) (by omega)
  have e3 := hbij (-1) 1 (Or.inl rfl) (Or.inl rfl) (by omega)
  have hv1 : v - (-1 : Int) = v + 1 := by omega
  rw [hv1] at e2
  rw [e1, e2, e3]
  rfl

lemma countS_countU_eq_T (h : Nat) :
    ∀ v : Int,
      countS h v = (if v % 2 = (h : Int) % 2 then T h v else 0) ∧
      countU h v = (if v % 2 = (h : Int) % 2 then T h (v - 1) else 0) := by
  induction h with
  | zero =>
    intro v
    have huniq : ∀ p : Strip 0, p = ⟨(fun _ => 1, fun _ => 0), by
        refine ⟨rfl, rfl, fun j => by fin_cases j; decide, fun j => Fin.elim0 j⟩⟩ := by
      intro p
      apply Subtype.ext; apply Prod.ext <;> funext j <;> fin_cases j
      · exact p.property.1
      · exact p.property.2.1
    let p0 : Strip 0 := ⟨(fun _ => 1, fun _ => 0), by
      refine ⟨rfl, rfl, fun j => by fin_cases j; decide, fun j => Fin.elim0 j⟩⟩
    have hd0 : stripDiff p0 = -1 := by decide
    have hr0 : stripRise p0 = 0 := by simp [stripRise]
    constructor
    · unfold countS
      by_cases hv : v = 0
      · subst hv
        have hfilt : Finset.univ.filter (fun p : Strip 0 => stripDiff p = -1 ∧ stripRise p = 0) = {p0} := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro _; exact huniq p
          · rintro rfl; exact ⟨hd0, hr0⟩
        rw [hfilt]; simp [T]
      · have hfilt : Finset.univ.filter (fun p : Strip 0 => stripDiff p = -1 ∧ stripRise p = v) = ∅ := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨_, hr⟩
          rw [huniq p, hr0] at hr
          exact hv hr.symm
        rw [hfilt]; simp [T, hv]
    · unfold countU
      have hfilt : Finset.univ.filter (fun p : Strip 0 => stripDiff p = 1 ∧ stripRise p = v) = ∅ := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨hd, _⟩
        rw [huniq p, hd0] at hd
        omega
      rw [hfilt, Finset.card_empty]
      split_ifs with hmod
      · have hne : v - 1 ≠ 0 := by omega
        simp [T, hne]
      · rfl
  | succ h ih =>
    intro v
    rw [countS_succ, countU_succ]
    have h1 := ih (v - 1)
    have h2 := ih (v + 1)
    rw [h1.1, h1.2, h2.1, h2.2]
    by_cases hmod : v % 2 = ((h + 1 : Nat) : Int) % 2
    · have hm1 : (v - 1) % 2 = (h : Int) % 2 := by push_cast at hmod; omega
      have hm2 : (v + 1) % 2 = (h : Int) % 2 := by push_cast at hmod; omega
      simp only [hmod, hm1, hm2, ↓reduceIte, T]
      have e1 : v + 1 - 1 = v := by omega
      have e2 : v - 1 - 1 = v - 1 - 1 := rfl
      have e3 : v - 1 + 1 = v := by omega
      rw [e1, e3]
      constructor <;> omega
    · have hm1 : (v - 1) % 2 ≠ (h : Int) % 2 := by push_cast at hmod; omega
      have hm2 : (v + 1) % 2 ≠ (h : Int) % 2 := by push_cast at hmod; omega
      simp only [hm1, hm2, ↓reduceIte, add_zero]
      rw [if_neg hmod, if_neg hmod]
      exact ⟨rfl, rfl⟩

def off (n : Nat) : Int := if n % 2 = 1 then 0 else 3

def aSeq (n : Nat) (r : Int) : Nat := T (3 * n) (6 * r + off n)

def conv (n : Nat) (q : Int) : Nat :=
  ∑ r ∈ Finset.Icc (-(n : Int)) (n : Int), aSeq n r * aSeq n (r + q)

lemma aSeq_eq_zero_of_gt {n : Nat} {r : Int} (hr : (n : Int) < |r|) : aSeq n r = 0 := by
  unfold aSeq
  apply T_eq_zero_of_lt
  unfold off
  split_ifs <;> rcases le_or_gt 0 r with h | h
  · rw [abs_of_nonneg h] at hr; rw [abs_of_nonneg (by omega)]; omega
  · rw [abs_of_neg h] at hr; rw [abs_of_neg (by omega)]; omega
  · rw [abs_of_nonneg h] at hr; rw [abs_of_nonneg (by omega)]; omega
  · rw [abs_of_neg h] at hr; rw [abs_of_neg (by omega)]; omega

lemma conv_eq_sum_large {n : Nat} {M : Nat} (hM : n ≤ M) (q : Int) :
    conv n q = ∑ r ∈ Finset.Icc (-(M : Int)) (M : Int), aSeq n r * aSeq n (r + q) := by
  unfold conv
  apply Finset.sum_subset
  · intro r hr
    rw [Finset.mem_Icc] at hr ⊢
    omega
  · intro r _ hrnot
    rw [Finset.mem_Icc] at hrnot
    have hgt : (n : Int) < |r| := by
      rcases le_or_gt 0 r with h | h
      · rw [abs_of_nonneg h]; omega
      · rw [abs_of_neg h]; omega
    rw [aSeq_eq_zero_of_gt hgt, zero_mul]

lemma conv_pos_zero {n : Nat} (hn : 1 ≤ n) : 0 < conv n 0 := by
  unfold conv
  have h0mem : (0 : Int) ∈ Finset.Icc (-(n : Int)) (n : Int) := by
    rw [Finset.mem_Icc]; omega
  have hterm : 0 < aSeq n 0 * aSeq n (0 + 0) := by
    have ha : 0 < aSeq n 0 := by
      unfold aSeq off
      rw [T_pos_iff]
      split_ifs <;> simp <;> omega
    exact Nat.mul_pos ha ha
  exact lt_of_lt_of_le hterm (Finset.single_le_sum (f := fun r => aSeq n r * aSeq n (r + 0)) (fun _ _ => Nat.zero_le _) h0mem)

lemma aSeq_tp2 (n : Nat) (i j : Int) (hij : i ≤ j) :
    aSeq n (i - 1) * aSeq n (j + 1) ≤ aSeq n i * aSeq n j := by
  unfold aSeq
  have hstep : ∀ d : Nat, ∀ u v : Int, u ≤ v →
      T (3 * n) (u - d) * T (3 * n) (v + d) ≤ T (3 * n) u * T (3 * n) v := by
    intro d
    induction d with
    | zero => intro u v _; simp
    | succ d ih =>
      intro u v huv
      have h1 := T_tp2 (3 * n) (u - d) (v + d) (by omega)
      have e1 : u - d - 1 = u - (d + 1 : Nat) := by push_cast; omega
      have e2 : v + d + 1 = v + (d + 1 : Nat) := by push_cast; omega
      rw [e1, e2] at h1
      exact le_trans h1 (ih u v huv)
  have h6 := hstep 6 (6 * i + off n) (6 * j + off n) (by omega)
  have e1 : 6 * i + off n - (6 : Nat) = 6 * (i - 1) + off n := by push_cast; omega
  have e2 : 6 * j + off n + (6 : Nat) = 6 * (j + 1) + off n := by push_cast; omega
  rwa [e1, e2] at h6

lemma conv_log_concave (n : Nat) (d : Int) :
    conv n (d - 1) * conv n (d + 1) ≤ conv n d * conv n d := by
  let M : Nat := n + d.natAbs + 4
  have hM : n ≤ M := by omega
  have hsum_nonneg : (0 : Int) ≤ ∑ r ∈ Finset.Icc (-(M : Int)) (M : Int),
      ∑ s ∈ Finset.Icc (-(M : Int)) (M : Int),
        ((aSeq n r : Int) * aSeq n s - aSeq n (r - 1) * aSeq n (s + 1)) *
        ((aSeq n (r + d) : Int) * aSeq n (s + d) - aSeq n (r + d - 1) * aSeq n (s + d + 1)) := by
    refine Finset.sum_nonneg (fun r _ => Finset.sum_nonneg (fun s _ => ?_))
    rcases le_or_gt r s with hrs | hsr
    · have h1 : (aSeq n (r - 1) : Int) * aSeq n (s + 1) ≤ aSeq n r * aSeq n s := by
        exact_mod_cast aSeq_tp2 n r s hrs
      have h2 : (aSeq n (r + d - 1) : Int) * aSeq n (s + d + 1) ≤ aSeq n (r + d) * aSeq n (s + d) := by
        exact_mod_cast aSeq_tp2 n (r + d) (s + d) (by omega)
      exact mul_nonneg (by linarith) (by linarith)
    · by_cases heq : r = s + 1
      · subst heq
        have hzero : (aSeq n (s + 1) : Int) * aSeq n s - aSeq n (s + 1 - 1) * aSeq n (s + 1) = 0 := by
          have e0 : s + 1 - 1 = s := by omega
          rw [e0]; ring
        rw [hzero, zero_mul]
      · have h1 : (aSeq n r : Int) * aSeq n s ≤ aSeq n (r - 1) * aSeq n (s + 1) := by
          have := aSeq_tp2 n (s + 1) (r - 1) (by omega)
          have e1 : s + 1 - 1 = s := by omega
          have e2 : r - 1 + 1 = r := by omega
          rw [e1, e2, mul_comm (aSeq n s) (aSeq n r), mul_comm (aSeq n (s + 1)) (aSeq n (r - 1))] at this
          exact_mod_cast this
        have h2 : (aSeq n (r + d) : Int) * aSeq n (s + d) ≤ aSeq n (r + d - 1) * aSeq n (s + d + 1) := by
          have := aSeq_tp2 n (s + d + 1) (r + d - 1) (by omega)
          have e1 : s + d + 1 - 1 = s + d := by omega
          have e2 : r + d - 1 + 1 = r + d := by omega
          rw [e1, e2, mul_comm (aSeq n (s + d)) (aSeq n (r + d)),
            mul_comm (aSeq n (s + d + 1)) (aSeq n (r + d - 1))] at this
          exact_mod_cast this
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  have hshift : ∀ shift : Int, shift.natAbs ≤ 2 → ∀ q : Int,
      (∑ r ∈ Finset.Icc (-(M : Int)) (M : Int), (aSeq n (r + shift) : Int) * aSeq n (r + shift + q)) =
        (conv n q : Int) := by
    intro shift hsh q
    have hbij : (∑ r ∈ Finset.Icc (-(M : Int)) (M : Int), (aSeq n (r + shift) : Int) * aSeq n (r + shift + q)) =
        ∑ u ∈ Finset.Icc (-(M : Int) + shift) ((M : Int) + shift), (aSeq n u : Int) * aSeq n (u + q) := by
      refine Finset.sum_bij (fun r _ => r + shift) ?_ ?_ ?_ ?_
      · intro r hr; rw [Finset.mem_Icc] at hr ⊢; omega
      · intro r1 _ r2 _ h; omega
      · intro u hu; rw [Finset.mem_Icc] at hu
        exact ⟨u - shift, Finset.mem_Icc.mpr (by omega), by omega⟩
      · intro r _; rfl
    rw [hbij]
    have hsub : Finset.Icc (-(n : Int)) (n : Int) ⊆ Finset.Icc (-(M : Int) + shift) ((M : Int) + shift) := by
      intro u hu; rw [Finset.mem_Icc] at hu ⊢; omega
    rw [← Finset.sum_subset hsub]
    · push_cast [conv]; rfl
    · intro u _ hunot
      rw [Finset.mem_Icc] at hunot
      have hgt : (n : Int) < |u| := by
        rcases le_or_gt 0 u with h | h
        · rw [abs_of_nonneg h]; omega
        · rw [abs_of_neg h]; omega
      rw [aSeq_eq_zero_of_gt hgt]; simp
  have hexp : (∑ r ∈ Finset.Icc (-(M : Int)) (M : Int),
      ∑ s ∈ Finset.Icc (-(M : Int)) (M : Int),
        ((aSeq n r : Int) * aSeq n s - aSeq n (r - 1) * aSeq n (s + 1)) *
        ((aSeq n (r + d) : Int) * aSeq n (s + d) - aSeq n (r + d - 1) * aSeq n (s + d + 1))) =
      2 * ((conv n d : Int) * conv n d - (conv n (d - 1) : Int) * conv n (d + 1)) := by
    have hterm : ∀ r s : Int,
        ((aSeq n r : Int) * aSeq n s - aSeq n (r - 1) * aSeq n (s + 1)) *
        ((aSeq n (r + d) : Int) * aSeq n (s + d) - aSeq n (r + d - 1) * aSeq n (s + d + 1)) =
        ((aSeq n r : Int) * aSeq n (r + d)) * ((aSeq n s : Int) * aSeq n (s + d)) +
        ((aSeq n (r + (-1)) : Int) * aSeq n (r + (-1) + d)) *
          ((aSeq n (s + 1) : Int) * aSeq n (s + 1 + d)) -
        ((aSeq n r : Int) * aSeq n (r + (d - 1))) * ((aSeq n s : Int) * aSeq n (s + (d + 1))) -
        ((aSeq n (r + (-1)) : Int) * aSeq n (r + (-1) + (d + 1))) *
          ((aSeq n (s + 1) : Int) * aSeq n (s + 1 + (d - 1))) := by
      intro r s
      have e1 : r + (-1) = r - 1 := by omega
      have e2 : r + (-1) + d = r + d - 1 := by omega
      have e3 : s + 1 + d = s + d + 1 := by omega
      have e4 : r + (d - 1) = r + d - 1 := by omega
      have e5 : s + (d + 1) = s + d + 1 := by omega
      have e6 : r + (-1) + (d + 1) = r + d := by omega
      have e7 : s + 1 + (d - 1) = s + d := by omega
      rw [e2, e6, e1, e3, e4, e5, e7]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    have h0 := hshift 0 (by decide)
    have hm1 := hshift (-1) (by decide)
    have hp1 := hshift 1 (by decide)
    simp only [add_zero] at h0
    rw [h0 d, hm1 d, hp1 d, h0 (d - 1), h0 (d + 1), hm1 (d + 1), hp1 (d - 1)]
    ring
  rw [hexp] at hsum_nonneg
  exact_mod_cast (show (conv n (d - 1) : Int) * conv n (d + 1) ≤ conv n d * conv n d by linarith)

lemma conv_zero_tail (n : Nat) (q : Nat) (h0 : conv n q = 0) : conv n (q + 1) = 0 := by
  by_cases hq : q = 0
  · subst hq
    by_cases hn : n = 0
    · subst hn; simp [conv, aSeq, off, T]
    · have := conv_pos_zero (by omega : 1 ≤ n)
      simp only [Nat.cast_zero] at h0
      omega
  · have hstep : ∀ r : Int, aSeq n r * aSeq n (r + (q + 1 : Nat)) = 0 := by
      intro r
      by_contra hnz
      have hp1 : 0 < aSeq n r := Nat.pos_of_ne_zero (left_ne_zero_of_mul hnz)
      have hp2 : 0 < aSeq n (r + (q + 1 : Nat)) := Nat.pos_of_ne_zero (right_ne_zero_of_mul hnz)
      have h1 := (T_pos_iff (3 * n) _).mp hp1
      have h2 := (T_pos_iff (3 * n) _).mp hp2
      have hmid : |6 * (r + (q : Int)) + off n| ≤ (3 * n : Int) := by
        have : 6 * (r + (q : Int)) + off n = 6 * r + off n + 6 * q := by ring
        have : 6 * (r + (q + 1 : Nat)) + off n = 6 * r + off n + 6 * q + 6 := by push_cast; ring
        rcases le_or_gt 0 (6 * (r + (q : Int)) + off n) with hm | hm
        · rw [abs_of_nonneg hm]
          rw [abs_of_nonneg (by omega)] at h2; omega
        · rw [abs_of_neg hm]
          rw [abs_of_neg (by omega)] at h1; omega
      have hpm : 0 < aSeq n (r + (q : Int)) := (T_pos_iff (3 * n) _).mpr hmid
      have hrle : -(n : Int) ≤ r ∧ r ≤ (n : Int) := by
        unfold off at h1
        split_ifs at h1 <;> rcases le_or_gt 0 r with hr | hr
        · rw [abs_of_nonneg (by omega)] at h1; omega
        · rw [abs_of_neg (by omega)] at h1; omega
        · rw [abs_of_nonneg (by omega)] at h1; omega
        · rw [abs_of_neg (by omega)] at h1; omega
      have hle := Finset.single_le_sum (f := fun r => aSeq n r * aSeq n (r + (q : Int)))
        (fun _ _ => Nat.zero_le _) (Finset.mem_Icc.mpr hrle)
      have hpos_term : 0 < aSeq n r * aSeq n (r + (q : Int)) := Nat.mul_pos hp1 hpm
      change conv n q = 0 at h0
      unfold conv at h0
      omega
    unfold conv
    exact Finset.sum_eq_zero (fun r _ => hstep r)

lemma conv_ratio_le (n : Nat) (hn : 1 ≤ n) :
    ∀ j : Nat, conv n (j + 1 : Nat) * conv n 0 ≤ conv n j * conv n 1 := by
  intro j
  induction j with
  | zero => simp [mul_comm]
  | succ j ih =>
    by_cases hj : conv n (j + 1 : Nat) = 0
    · have hz := conv_zero_tail n (j + 1) hj
      have hcast : ((j + 1 + 1 : Nat) : Int) = ((j + 1 : Nat) : Int) + 1 := by push_cast; omega
      rw [hcast, hz]; simp
    · have hposj1 : 0 < conv n (j + 1 : Nat) := Nat.pos_of_ne_zero hj
      have hposj : 0 < conv n j := by
        by_contra h0
        have hz : conv n j = 0 := by omega
        have h1 := conv_zero_tail n j hz
        have hcast : ((j + 1 : Nat) : Int) = (j : Int) + 1 := by push_cast; omega
        rw [hcast] at hposj1
        omega
      have hlc := conv_log_concave n (j + 1 : Nat)
      have e1 : ((j + 1 : Nat) : Int) - 1 = (j : Int) := by push_cast; omega
      have e2 : ((j + 1 : Nat) : Int) + 1 = ((j + 2 : Nat) : Int) := by push_cast; omega
      rw [e1, e2] at hlc
      have hmul : (conv n (j + 2 : Nat) * conv n 0) * conv n j ≤
          (conv n (j + 1 : Nat) * conv n 1) * conv n j := by
        calc (conv n (j + 2 : Nat) * conv n 0) * conv n j
            = (conv n j * conv n (j + 2 : Nat)) * conv n 0 := by ring
          _ ≤ (conv n (j + 1 : Nat) * conv n (j + 1 : Nat)) * conv n 0 :=
              Nat.mul_le_mul_right _ hlc
          _ = conv n (j + 1 : Nat) * (conv n (j + 1 : Nat) * conv n 0) := by ring
          _ ≤ conv n (j + 1 : Nat) * (conv n j * conv n 1) :=
              Nat.mul_le_mul_left _ ih
          _ = (conv n (j + 1 : Nat) * conv n 1) * conv n j := by ring
      exact Nat.le_of_mul_le_mul_right hmul hposj

lemma conv_tail_bound (n : Nat) (hn : 1 ≤ n) (d : Nat) :
    conv n d * conv n 0 ^ d ≤ conv n 0 * conv n 1 ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    calc conv n (d + 1 : Nat) * conv n 0 ^ (d + 1)
        = (conv n (d + 1 : Nat) * conv n 0) * conv n 0 ^ d := by rw [pow_succ]; ring
      _ ≤ (conv n d * conv n 1) * conv n 0 ^ d := Nat.mul_le_mul_right _ (conv_ratio_le n hn d)
      _ = (conv n d * conv n 0 ^ d) * conv n 1 := by ring
      _ ≤ (conv n 0 * conv n 1 ^ d) * conv n 1 := Nat.mul_le_mul_right _ ih
      _ = conv n 0 * conv n 1 ^ (d + 1) := by rw [pow_succ]; ring

-- Exact bijection between J k q and 9 * conv (k + 1) q
abbrev gridH (k : Nat) : Nat := 3 * (k + 1)
abbrev gridY (k : Nat) : Nat := 1 + 1 * (gridH k + 1)

def gridOk (k q : Nat) (f : Fin 5 → Fin (gridY k + 1) → Fin 3) : Prop :=
  let h := gridH k
  let bottom := fun (i : Nat) => 1 + i * (h + 1)
  let Y := gridY k
  let live := fun (x y : Nat) => ∀ i < 1, ¬ (x = 2 ∧ bottom i < y ∧ y < bottom i + h)
  let c := fun (x y : Nat) => f (Fin.ofNat 5 x) (Fin.ofNat (Y + 1) y)
  (∀ x ≤ 4, ∀ y ≤ Y,
    (¬ live x y → c x y = 0) ∧
    (live x y → (x < 4 → live (x + 1) y → c x y ≠ c (x + 1) y) ∧
      (y < Y → live x (y + 1) → c x y ≠ c x (y + 1)))) ∧
  (∀ x ≤ 4, x ≠ 2 →
    let b : Fin 3 := if x = 0 ∨ x = 4 then 1 else 0
    let u : Fin 3 := if x = 0 ∨ x = 4 then 0 else 1
    c x 0 = u ∧ c x Y = b ∧ ∀ i < 1, c x (bottom i) = b ∧ c x (bottom i + h) = u) ∧
  (∀ i < 1,
    let y := bottom i
    let rise :=
      (∑ x ∈ Finset.range 2, (step3 (c (1 + x) y) (c (2 + x) y) -
        step3 (c (1 + x) (y + h)) (c (2 + x) (y + h)))) +
      (∑ j ∈ Finset.range h, (step3 (c 3 (y + j)) (c 3 (y + j + 1)) -
        step3 (c 1 (y + j)) (c 1 (y + j + 1))))
    rise = 6 * (q : Int))

noncomputable def Jaux (k q : Nat) : Nat :=
  (Finset.univ.filter (gridOk k q)).card

def midPair : Fin 3 → Fin 3 × Fin 3
  | ⟨0, _⟩ => (0, 1)
  | ⟨1, _⟩ => (0, 2)
  | ⟨2, _⟩ => (2, 1)

lemma midPair_spec (a b : Fin 3) :
    (a ≠ 1 ∧ b ≠ 0 ∧ a ≠ b) ↔ ∃ t : Fin 3, midPair t = (a, b) := by
  revert a b
  decide

lemma midPair_inj : Function.Injective midPair := by
  intro t1 t2 h
  fin_cases t1 <;> fin_cases t2 <;> simp [midPair] at h ⊢

abbrev GridGoodR (k : Nat) (r : Int) :=
  {p : Strip (gridH k) // stripDiff p = 1 ∧ stripRise p = 1 + off (k + 1) + 6 * r}

abbrev GridParam (k q : Nat) :=
  Fin 3 × Fin 3 × (r : {r : Int // r ∈ Finset.Icc (-((k + 1 : Nat) : Int)) ((k + 1 : Nat) : Int)}) ×
    (GridGoodR k r.val × GridGoodR k (r.val + q))

def gridToF (k q : Nat) : GridParam k q → (Fin 5 → Fin (gridY k + 1) → Fin 3) :=
  fun ⟨t1, t2, ⟨_, _⟩, ⟨pL, _⟩, ⟨pR, _⟩⟩ x y =>
    if x.val = 0 then
      if h0 : y.val = 0 then 0 else if hY' : y.val = gridY k then 1 else pL.val.1 ⟨y.val - 1, by have := y.isLt; dsimp only [gridY] at *; omega⟩
    else if x.val = 1 then
      if h0 : y.val = 0 then 1 else if hY' : y.val = gridY k then 0 else pL.val.2 ⟨y.val - 1, by have := y.isLt; dsimp only [gridY] at *; omega⟩
    else if x.val = 2 then
      if y.val = 0 then (midPair t1).1
      else if y.val = 1 then (midPair t1).2
      else if y.val = gridH k + 1 then (midPair t2).1
      else if y.val = gridY k then (midPair t2).2
      else 0
    else if x.val = 3 then
      if h0 : y.val = 0 then 1 else if hY' : y.val = gridY k then 0 else pR.val.2 ⟨y.val - 1, by have := y.isLt; dsimp only [gridY] at *; omega⟩
    else
      if h0 : y.val = 0 then 0 else if hY' : y.val = gridY k then 1 else pR.val.1 ⟨y.val - 1, by have := y.isLt; dsimp only [gridY] at *; omega⟩

lemma gridToF_mem (k q : Nat) (z : GridParam k q) : gridOk k q (gridToF k q z) := by
  unfold gridOk
  dsimp only
  let n : Nat := k + 1
  set h : Nat := gridH k
  set Y : Nat := gridY k
  have hh : h = 3 * n := rfl
  have hY : Y = h + 2 := by dsimp only [Y, gridY]; omega
  let toF : GridParam k q → (Fin 5 → Fin (Y + 1) → Fin 3) := gridToF k q
  have hh_eq : gridH k = h := rfl
  have hY_eq : gridY k = Y := rfl
  rcases z with ⟨t1, t2, ⟨r, hr⟩, ⟨pL, hpLd, hpLr⟩, ⟨pR, hpRd, hpRr⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · have hEndL : pL.val.1 (Fin.last h) = 0 ∧ pL.val.2 (Fin.last h) = 1 :=
      (strip_end_iff pL).mpr ⟨hpLd, by rw [hpLr]; unfold off; split_ifs <;> omega⟩
    have hEndR : pR.val.1 (Fin.last h) = 0 ∧ pR.val.2 (Fin.last h) = 1 :=
      (strip_end_iff pR).mpr ⟨hpRd, by rw [hpRr]; unfold off; split_ifs <;> omega⟩
    have hm1 : (midPair t1).1 ≠ 1 ∧ (midPair t1).2 ≠ 0 ∧ (midPair t1).1 ≠ (midPair t1).2 :=
      (midPair_spec _ _).mpr ⟨t1, rfl⟩
    have hm2 : (midPair t2).1 ≠ 1 ∧ (midPair t2).2 ≠ 0 ∧ (midPair t2).1 ≠ (midPair t2).2 :=
      (midPair_spec _ _).mpr ⟨t2, rfl⟩
    have hof5 : ∀ x ≤ 4, (Fin.ofNat 5 x).val = x := fun x hx => Nat.mod_eq_of_lt (by omega)
    have hofY : ∀ y ≤ Y, (Fin.ofNat (gridY k + 1) y).val = y := fun y hy => Nat.mod_eq_of_lt (by omega)
    have hlive_iff : ∀ x y, (∀ i < 1, ¬ (x = 2 ∧ 1 + i * (h + 1) < y ∧ y < 1 + i * (h + 1) + h)) ↔
        ¬ (x = 2 ∧ 1 < y ∧ y < h + 1) := by
      intro x y
      constructor
      · intro hl
        have h0 := hl 0 (by omega)
        simp only [Nat.zero_mul, Nat.add_zero] at h0
        rintro ⟨hx2, hy1, hy2⟩
        exact h0 ⟨hx2, hy1, by omega⟩
      · intro hl i hi
        have : i = 0 := by omega
        subst this
        simp only [Nat.zero_mul, Nat.add_zero]
        rintro ⟨hx2, hy1, hy2⟩
        exact hl ⟨hx2, hy1, by omega⟩
    intro x hx y hy
    constructor
    · intro hnl
      rw [hlive_iff x y, not_not] at hnl
      rcases hnl with ⟨rfl, hy1, hy2⟩
      dsimp only [toF, gridToF]; simp only [hh_eq, hY_eq]
      have hne0 : y ≠ 0 := by omega
      have hne1 : y ≠ 1 := by omega
      have hneh : y ≠ h + 1 := by omega
      have hneY : y ≠ Y := by omega
      simp only [hof5 2 (by omega), hofY y hy, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide,
        hne0, hne1, hneh, hneY, ↓reduceIte, ↓reduceDIte]
    · intro hl
      rw [hlive_iff x y] at hl
      constructor
      · intro hx4 hlx
        rw [hlive_iff (x + 1) y] at hlx
        have hfx := hof5 x hx
        have hfx1 := hof5 (x + 1) (by omega)
        have hfy := hofY y hy
        dsimp only [toF, gridToF]; simp only [hh_eq, hY_eq]
        simp only [hfx, hfx1, hfy]
        interval_cases x
        · -- x = 0 vs 1
          simp only [Nat.zero_add, Nat.one_ne_zero, ↓reduceIte]
          by_cases hy0 : y = 0
          · subst hy0; simp
          · by_cases hyY : y = Y
            · subst hyY; simp [show Y ≠ 0 by omega]
            · simp only [hy0, hyY, ↓reduceIte, ↓reduceDIte]
              exact pL.property.2.2.1 ⟨y - 1, by omega⟩
        · -- x = 1 vs 2
          simp only [show (1 + 1 : Nat) = 2 by rfl, Nat.one_ne_zero, show (2 : Nat) ≠ 0 by decide,
            show (2 : Nat) ≠ 1 by decide, ↓reduceIte]
          by_cases hy0 : y = 0
          · subst hy0; simp [hm1.1.symm]
          · by_cases hy1 : y = 1
            · subst hy1
              have hyY : (1 : Nat) ≠ Y := by omega
              simp only [Nat.one_ne_zero, hyY, ↓reduceIte, ↓reduceDIte]
              have : (⟨1 - 1, by omega⟩ : Fin (h + 1)) = 0 := by ext; rfl
              rw [this, pL.property.2.1]
              exact hm1.2.1.symm
            · by_cases hyh : y = h + 1
              · subst hyh
                have hy0' : h + 1 ≠ 0 := by omega
                have hyY' : h + 1 ≠ Y := by omega
                simp only [hy0', hy1, hyY', ↓reduceIte, ↓reduceDIte]
                have : (⟨h + 1 - 1, by omega⟩ : Fin (h + 1)) = Fin.last h := by ext; simp
                rw [this, hEndL.2]
                exact hm2.1.symm
              · by_cases hyY : y = Y
                · subst hyY
                  have h1 : Y ≠ 0 := by omega
                  have h2 : Y ≠ 1 := by omega
                  have h3 : Y ≠ h + 1 := by omega
                  simp [h1, h2, h3, hm2.2.1.symm]
                · exfalso; apply hlx; omega
        · -- x = 2 vs 3
          simp only [show (2 + 1 : Nat) = 3 by rfl, show (2 : Nat) ≠ 0 by decide,
            show (2 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide,
            show (3 : Nat) ≠ 2 by decide, ↓reduceIte]
          by_cases hy0 : y = 0
          · subst hy0; simp [hm1.1]
          · by_cases hy1 : y = 1
            · subst hy1
              have hyY : (1 : Nat) ≠ Y := by omega
              simp only [Nat.one_ne_zero, hyY, ↓reduceIte, ↓reduceDIte]
              have : (⟨1 - 1, by omega⟩ : Fin (h + 1)) = 0 := by ext; rfl
              rw [this, pR.property.2.1]
              exact hm1.2.1
            · by_cases hyh : y = h + 1
              · subst hyh
                have hy0' : h + 1 ≠ 0 := by omega
                have hyY' : h + 1 ≠ Y := by omega
                simp only [hy0', hy1, hyY', ↓reduceIte, ↓reduceDIte]
                have : (⟨h + 1 - 1, by omega⟩ : Fin (h + 1)) = Fin.last h := by ext; simp
                rw [this, hEndR.2]
                exact hm2.1
              · by_cases hyY : y = Y
                · subst hyY
                  have h1 : Y ≠ 0 := by omega
                  have h2 : Y ≠ 1 := by omega
                  have h3 : Y ≠ h + 1 := by omega
                  simp [h1, h2, h3, hm2.2.1]
                · exfalso; apply hl; omega
        · -- x = 3 vs 4
          simp only [show (3 + 1 : Nat) = 4 by rfl, show (3 : Nat) ≠ 0 by decide,
            show (3 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 2 by decide,
            show (4 : Nat) ≠ 0 by decide, show (4 : Nat) ≠ 1 by decide,
            show (4 : Nat) ≠ 2 by decide, show (4 : Nat) ≠ 3 by decide, ↓reduceIte]
          by_cases hy0 : y = 0
          · subst hy0; simp
          · by_cases hyY : y = Y
            · subst hyY; simp [show Y ≠ 0 by omega]
            · simp only [hy0, hyY, ↓reduceIte, ↓reduceDIte]
              exact (pR.property.2.2.1 ⟨y - 1, by omega⟩).symm
      · intro hyY hly
        rw [hlive_iff x (y + 1)] at hly
        have hfx := hof5 x hx
        have hfy := hofY y hy
        have hfy1 := hofY (y + 1) (by omega)
        dsimp only [toF, gridToF]; simp only [hh_eq, hY_eq]
        simp only [hfx, hfy, hfy1]
        interval_cases x
        · -- x = 0
          simp only [↓reduceIte]
          by_cases hy0 : y = 0
          · subst hy0
            have h1 : (1 : Nat) ≠ Y := by omega
            simp only [Nat.zero_add, ↓reduceIte, ↓reduceDIte, Nat.one_ne_zero, h1]
            have : (⟨1 - 1, by omega⟩ : Fin (h + 1)) = 0 := by ext; rfl
            rw [this, pL.property.1]; decide
          · by_cases hyh : y = h + 1
            · subst hyh
              have h1 : h + 1 ≠ 0 := by omega
              have h2 : h + 1 ≠ Y := by omega
              have h3 : h + 1 + 1 = Y := by omega
              simp only [h1, h2, h3, ↓reduceIte, ↓reduceDIte, show Y ≠ 0 by omega]
              have : (⟨h + 1 - 1, by omega⟩ : Fin (h + 1)) = Fin.last h := by ext; simp
              rw [this, hEndL.1]; decide
            · have h1 : y + 1 ≠ 0 := by omega
              have h2 : y + 1 ≠ Y := by omega
              have h3 : y ≠ Y := by omega
              simp only [hy0, h1, h2, h3, ↓reduceIte, ↓reduceDIte]
              have := (pL.property.2.2.2 ⟨y - 1, by omega⟩).1
              have e1 : (⟨y - 1, by omega⟩ : Fin h).castSucc = ⟨y - 1, by omega⟩ := rfl
              have e2 : (⟨y - 1, by omega⟩ : Fin h).succ = ⟨y + 1 - 1, by omega⟩ := by ext; simp; omega
              rwa [e1, e2] at this
        · -- x = 1
          simp only [Nat.one_ne_zero, ↓reduceIte]
          by_cases hy0 : y = 0
          · subst hy0
            have h1 : (1 : Nat) ≠ Y := by omega
            simp only [Nat.zero_add, ↓reduceIte, ↓reduceDIte, Nat.one_ne_zero, h1]
            have : (⟨1 - 1, by omega⟩ : Fin (h + 1)) = 0 := by ext; rfl
            rw [this, pL.property.2.1]; decide
          · by_cases hyh : y = h + 1
            · subst hyh
              have h1 : h + 1 ≠ 0 := by omega
              have h2 : h + 1 ≠ Y := by omega
              have h3 : h + 1 + 1 = Y := by omega
              simp only [h1, h2, h3, ↓reduceIte, ↓reduceDIte, show Y ≠ 0 by omega]
              have : (⟨h + 1 - 1, by omega⟩ : Fin (h + 1)) = Fin.last h := by ext; simp
              rw [this, hEndL.2]; decide
            · have h1 : y + 1 ≠ 0 := by omega
              have h2 : y + 1 ≠ Y := by omega
              have h3 : y ≠ Y := by omega
              simp only [hy0, h1, h2, h3, ↓reduceIte, ↓reduceDIte]
              have := (pL.property.2.2.2 ⟨y - 1, by omega⟩).2
              have e1 : (⟨y - 1, by omega⟩ : Fin h).castSucc = ⟨y - 1, by omega⟩ := rfl
              have e2 : (⟨y - 1, by omega⟩ : Fin h).succ = ⟨y + 1 - 1, by omega⟩ := by ext; simp; omega
              rwa [e1, e2] at this
        · -- x = 2
          simp only [show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte]
          by_cases hy0 : y = 0
          · subst hy0
            simp only [Nat.zero_add, Nat.one_ne_zero, ↓reduceIte, ↓reduceDIte]
            exact hm1.2.2
          · by_cases hyh : y = h + 1
            · subst hyh
              have h1 : h + 1 ≠ 0 := by omega
              have h2 : h + 1 ≠ 1 := by omega
              have h3 : h + 1 + 1 = Y := by omega
              have h4 : Y ≠ 0 := by omega
              have h5 : Y ≠ 1 := by omega
              have h6 : Y ≠ h + 1 := by omega
              simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte, ↓reduceDIte]
              exact hm2.2.2
            · exfalso
              by_cases hy1 : y = 1
              · subst hy1; apply hly; omega
              · apply hl; omega
        · -- x = 3
          simp only [show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide,
            show (3 : Nat) ≠ 2 by decide, ↓reduceIte]
          by_cases hy0 : y = 0
          · subst hy0
            have h1 : (1 : Nat) ≠ Y := by omega
            simp only [Nat.zero_add, ↓reduceIte, ↓reduceDIte, Nat.one_ne_zero, h1]
            have : (⟨1 - 1, by omega⟩ : Fin (h + 1)) = 0 := by ext; rfl
            rw [this, pR.property.2.1]; decide
          · by_cases hyh : y = h + 1
            · subst hyh
              have h1 : h + 1 ≠ 0 := by omega
              have h2 : h + 1 ≠ Y := by omega
              have h3 : h + 1 + 1 = Y := by omega
              simp only [h1, h2, h3, ↓reduceIte, ↓reduceDIte, show Y ≠ 0 by omega]
              have : (⟨h + 1 - 1, by omega⟩ : Fin (h + 1)) = Fin.last h := by ext; simp
              rw [this, hEndR.2]; decide
            · have h1 : y + 1 ≠ 0 := by omega
              have h2 : y + 1 ≠ Y := by omega
              have h3 : y ≠ Y := by omega
              simp only [hy0, h1, h2, h3, ↓reduceIte, ↓reduceDIte]
              have := (pR.property.2.2.2 ⟨y - 1, by omega⟩).2
              have e1 : (⟨y - 1, by omega⟩ : Fin h).castSucc = ⟨y - 1, by omega⟩ := rfl
              have e2 : (⟨y - 1, by omega⟩ : Fin h).succ = ⟨y + 1 - 1, by omega⟩ := by ext; simp; omega
              rwa [e1, e2] at this
        · -- x = 4
          simp only [show (4 : Nat) ≠ 0 by decide, show (4 : Nat) ≠ 1 by decide,
            show (4 : Nat) ≠ 2 by decide, show (4 : Nat) ≠ 3 by decide, ↓reduceIte]
          by_cases hy0 : y = 0
          · subst hy0
            have h1 : (1 : Nat) ≠ Y := by omega
            simp only [Nat.zero_add, ↓reduceIte, ↓reduceDIte, Nat.one_ne_zero, h1]
            have : (⟨1 - 1, by omega⟩ : Fin (h + 1)) = 0 := by ext; rfl
            rw [this, pR.property.1]; decide
          · by_cases hyh : y = h + 1
            · subst hyh
              have h1 : h + 1 ≠ 0 := by omega
              have h2 : h + 1 ≠ Y := by omega
              have h3 : h + 1 + 1 = Y := by omega
              simp only [h1, h2, h3, ↓reduceIte, ↓reduceDIte, show Y ≠ 0 by omega]
              have : (⟨h + 1 - 1, by omega⟩ : Fin (h + 1)) = Fin.last h := by ext; simp
              rw [this, hEndR.1]; decide
            · have h1 : y + 1 ≠ 0 := by omega
              have h2 : y + 1 ≠ Y := by omega
              have h3 : y ≠ Y := by omega
              simp only [hy0, h1, h2, h3, ↓reduceIte, ↓reduceDIte]
              have := (pR.property.2.2.2 ⟨y - 1, by omega⟩).1
              have e1 : (⟨y - 1, by omega⟩ : Fin h).castSucc = ⟨y - 1, by omega⟩ := rfl
              have e2 : (⟨y - 1, by omega⟩ : Fin h).succ = ⟨y + 1 - 1, by omega⟩ := by ext; simp; omega
              rwa [e1, e2] at this
  · have hEndL : pL.val.1 (Fin.last h) = 0 ∧ pL.val.2 (Fin.last h) = 1 :=
      (strip_end_iff pL).mpr ⟨hpLd, by rw [hpLr]; unfold off; split_ifs <;> omega⟩
    have hEndR : pR.val.1 (Fin.last h) = 0 ∧ pR.val.2 (Fin.last h) = 1 :=
      (strip_end_iff pR).mpr ⟨hpRd, by rw [hpRr]; unfold off; split_ifs <;> omega⟩
    have hof5 : ∀ x ≤ 4, (Fin.ofNat 5 x).val = x := fun x hx => Nat.mod_eq_of_lt (by omega)
    have hofY : ∀ y ≤ Y, (Fin.ofNat (gridY k + 1) y).val = y := fun y hy => Nat.mod_eq_of_lt (by omega)
    intro x hx hx2
    have hneY0 : Y ≠ 0 := by omega
    have hne1Y : (1 : Nat) ≠ Y := by omega
    have hneh0 : 1 + h ≠ 0 := by omega
    have hnehY : 1 + h ≠ Y := by omega
    have hlast : (⟨1 + h - 1, by omega⟩ : Fin (h + 1)) = Fin.last h := by ext; simp
    have hzero : (⟨1 - 1, by omega⟩ : Fin (h + 1)) = 0 := by ext; rfl
    have hofY_end : (Fin.ofNat (gridY k + 1) Y).val = Y := hofY Y le_rfl
    interval_cases x
    · refine ⟨by dsimp only [toF, gridToF]; simp only [hh_eq, hY_eq]; simp only [hof5 0 (by omega), hofY 0 (by omega), true_or, ↓reduceIte, ↓reduceDIte],
        by dsimp only [toF, gridToF]; simp only [hh_eq, hY_eq]; simp only [hof5 0 (by omega), hofY_end, hneY0, true_or, ↓reduceIte, ↓reduceDIte], fun i hi => ?_⟩
      have hi0 : i = 0 := by omega
      subst hi0
      dsimp only [toF, gridToF]; simp only [hh_eq, hY_eq]
      simp only [Nat.zero_mul, Nat.add_zero, hof5 0 (by omega), hofY 1 (by omega),
        hofY (1 + h) (by omega), Nat.one_ne_zero, hne1Y, hneh0, hnehY, true_or, ↓reduceIte, ↓reduceDIte, hzero, hlast,
        pL.property.1, hEndL.1, and_self]
    · refine ⟨by dsimp only [toF, gridToF]; simp only [hh_eq, hY_eq]; simp only [hof5 1 (by omega), hofY 0 (by omega), Nat.one_ne_zero,
          false_or, show (1 : Nat) ≠ 4 by decide, ↓reduceIte, ↓reduceDIte],
        by dsimp only [toF, gridToF]; simp only [hh_eq, hY_eq]; simp only [hof5 1 (by omega), hofY_end, Nat.one_ne_zero, hneY0,
          false_or, show (1 : Nat) ≠ 4 by decide, ↓reduceIte, ↓reduceDIte], fun i hi => ?_⟩
      have hi0 : i = 0 := by omega
      subst hi0
      dsimp only [toF, gridToF]; simp only [hh_eq, hY_eq]
      simp only [Nat.zero_mul, Nat.add_zero, hof5 1 (by omega), hofY 1 (by omega),
        hofY (1 + h) (by omega), Nat.one_ne_zero, hne1Y, hneh0, hnehY,
        false_or, show (1 : Nat) ≠ 4 by decide, ↓reduceIte, ↓reduceDIte, hzero, hlast,
        pL.property.2.1, hEndL.2, and_self]
    · exact (hx2 rfl).elim
    · refine ⟨by dsimp only [toF, gridToF]; simp only [hh_eq, hY_eq]; simp only [hof5 3 (by omega), hofY 0 (by omega),
          show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 2 by decide,
          false_or, show (3 : Nat) ≠ 4 by decide, ↓reduceIte, ↓reduceDIte],
        by dsimp only [toF, gridToF]; simp only [hh_eq, hY_eq]; simp only [hof5 3 (by omega), hofY_end,
          show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 2 by decide,
          hneY0, false_or, show (3 : Nat) ≠ 4 by decide, ↓reduceIte, ↓reduceDIte], fun i hi => ?_⟩
      have hi0 : i = 0 := by omega
      subst hi0
      dsimp only [toF, gridToF]; simp only [hh_eq, hY_eq]
      simp only [Nat.zero_mul, Nat.add_zero, hof5 3 (by omega), hofY 1 (by omega),
        hofY (1 + h) (by omega), show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide,
        show (3 : Nat) ≠ 2 by decide, Nat.one_ne_zero, hne1Y, hneh0, hnehY,
        false_or, show (3 : Nat) ≠ 4 by decide, ↓reduceIte, ↓reduceDIte, hzero, hlast,
        pR.property.2.1, hEndR.2, and_self]
    · refine ⟨by dsimp only [toF, gridToF]; simp only [hh_eq, hY_eq]; simp only [hof5 4 (by omega), hofY 0 (by omega),
          show (4 : Nat) ≠ 0 by decide, show (4 : Nat) ≠ 1 by decide,
          show (4 : Nat) ≠ 2 by decide, show (4 : Nat) ≠ 3 by decide, or_true, ↓reduceIte, ↓reduceDIte],
        by dsimp only [toF, gridToF]; simp only [hh_eq, hY_eq]; simp only [hof5 4 (by omega), hofY_end,
          show (4 : Nat) ≠ 0 by decide, show (4 : Nat) ≠ 1 by decide,
          show (4 : Nat) ≠ 2 by decide, show (4 : Nat) ≠ 3 by decide, hneY0, or_true, ↓reduceIte, ↓reduceDIte], fun i hi => ?_⟩
      have hi0 : i = 0 := by omega
      subst hi0
      dsimp only [toF, gridToF]; simp only [hh_eq, hY_eq]
      simp only [Nat.zero_mul, Nat.add_zero, hof5 4 (by omega), hofY 1 (by omega),
        hofY (1 + h) (by omega), show (4 : Nat) ≠ 0 by decide, show (4 : Nat) ≠ 1 by decide,
        show (4 : Nat) ≠ 2 by decide, show (4 : Nat) ≠ 3 by decide, Nat.one_ne_zero, hne1Y, hneh0, hnehY,
        or_true, ↓reduceIte, ↓reduceDIte, hzero, hlast,
        pR.property.1, hEndR.1, and_self]
  · intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    have hEndL : pL.val.1 (Fin.last h) = 0 ∧ pL.val.2 (Fin.last h) = 1 :=
      (strip_end_iff pL).mpr ⟨hpLd, by rw [hpLr]; unfold off; split_ifs <;> omega⟩
    have hEndR : pR.val.1 (Fin.last h) = 0 ∧ pR.val.2 (Fin.last h) = 1 :=
      (strip_end_iff pR).mpr ⟨hpRd, by rw [hpRr]; unfold off; split_ifs <;> omega⟩
    have hm1 : (midPair t1).1 ≠ 1 ∧ (midPair t1).2 ≠ 0 ∧ (midPair t1).1 ≠ (midPair t1).2 :=
      (midPair_spec _ _).mpr ⟨t1, rfl⟩
    have hm2 : (midPair t2).1 ≠ 1 ∧ (midPair t2).2 ≠ 0 ∧ (midPair t2).1 ≠ (midPair t2).2 :=
      (midPair_spec _ _).mpr ⟨t2, rfl⟩
    have hof5 : ∀ x ≤ 4, (Fin.ofNat 5 x).val = x := fun x hx => Nat.mod_eq_of_lt (by omega)
    have hofY : ∀ y ≤ Y, (Fin.ofNat (gridY k + 1) y).val = y := fun y hy => Nat.mod_eq_of_lt (by omega)
    have hzero : (⟨1 - 1, by omega⟩ : Fin (h + 1)) = 0 := by ext; rfl
    have hlast : (⟨1 + h - 1, by omega⟩ : Fin (h + 1)) = Fin.last h := by ext; simp
    have hhor : (∑ x ∈ Finset.range 2,
        (step3 (gridToF k q ⟨t1, t2, ⟨r, hr⟩, ⟨pL, hpLd, hpLr⟩, ⟨pR, hpRd, hpRr⟩⟩ (Fin.ofNat 5 (1 + x)) (Fin.ofNat (gridY k + 1) 1))
          (gridToF k q ⟨t1, t2, ⟨r, hr⟩, ⟨pL, hpLd, hpLr⟩, ⟨pR, hpRd, hpRr⟩⟩ (Fin.ofNat 5 (2 + x)) (Fin.ofNat (gridY k + 1) 1)) -
        step3 (gridToF k q ⟨t1, t2, ⟨r, hr⟩, ⟨pL, hpLd, hpLr⟩, ⟨pR, hpRd, hpRr⟩⟩ (Fin.ofNat 5 (1 + x)) (Fin.ofNat (gridY k + 1) (1 + h)))
          (gridToF k q ⟨t1, t2, ⟨r, hr⟩, ⟨pL, hpLd, hpLr⟩, ⟨pR, hpRd, hpRr⟩⟩ (Fin.ofNat 5 (2 + x)) (Fin.ofNat (gridY k + 1) (1 + h))))) = 0 := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      dsimp only [toF, gridToF]; simp only [hh_eq, hY_eq]
      simp only [Nat.add_zero, show (1 + 1 : Nat) = 2 by rfl, show (2 + 1 : Nat) = 3 by rfl,
        show 1 + h = h + 1 by omega,
        hof5 1 (by omega), hof5 2 (by omega), hof5 3 (by omega),
        show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide,
        show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 2 by decide,
        hofY 1 (by omega), hofY (h + 1) (by omega), Nat.one_ne_zero, show (1 : Nat) ≠ Y by omega,
        show h + 1 ≠ 0 by omega, show h + 1 ≠ 1 by omega, show h + 1 ≠ Y by omega,
        ↓reduceIte, ↓reduceDIte, hzero,
        show (⟨h + 1 - 1, by omega⟩ : Fin (h + 1)) = Fin.last h by ext; simp,
        pL.property.2.1, pR.property.2.1, hEndL.2, hEndR.2]
      have s1 := step3_horiz_zero (midPair t1).2 hm1.2.1
      have s2 := step3_horiz_one (midPair t2).1 hm2.1
      linarith
    have hvert : (∑ j ∈ Finset.range h,
        (step3 (gridToF k q ⟨t1, t2, ⟨r, hr⟩, ⟨pL, hpLd, hpLr⟩, ⟨pR, hpRd, hpRr⟩⟩ (Fin.ofNat 5 3) (Fin.ofNat (gridY k + 1) (1 + j)))
          (gridToF k q ⟨t1, t2, ⟨r, hr⟩, ⟨pL, hpLd, hpLr⟩, ⟨pR, hpRd, hpRr⟩⟩ (Fin.ofNat 5 3) (Fin.ofNat (gridY k + 1) (1 + j + 1))) -
        step3 (gridToF k q ⟨t1, t2, ⟨r, hr⟩, ⟨pL, hpLd, hpLr⟩, ⟨pR, hpRd, hpRr⟩⟩ (Fin.ofNat 5 1) (Fin.ofNat (gridY k + 1) (1 + j)))
          (gridToF k q ⟨t1, t2, ⟨r, hr⟩, ⟨pL, hpLd, hpLr⟩, ⟨pR, hpRd, hpRr⟩⟩ (Fin.ofNat 5 1) (Fin.ofNat (gridY k + 1) (1 + j + 1))))) =
        stripRise pR - stripRise pL := by
      rw [Finset.sum_sub_distrib]
      have hsum_col : ∀ (p : Strip h),
          (∑ j ∈ Finset.range h,
            step3 (if h0 : (Fin.ofNat (gridY k + 1) (1 + j)).val = 0 then 1
              else if hY' : (Fin.ofNat (gridY k + 1) (1 + j)).val = Y then 0
              else p.val.2 ⟨(Fin.ofNat (gridY k + 1) (1 + j)).val - 1, by have := (Fin.ofNat (gridY k + 1) (1 + j)).isLt; omega⟩)
              (if h0 : (Fin.ofNat (gridY k + 1) (1 + j + 1)).val = 0 then 1
              else if hY' : (Fin.ofNat (gridY k + 1) (1 + j + 1)).val = Y then 0
              else p.val.2 ⟨(Fin.ofNat (gridY k + 1) (1 + j + 1)).val - 1, by have := (Fin.ofNat (gridY k + 1) (1 + j + 1)).isLt; omega⟩)) =
          stripRise p := by
        intro p
        unfold stripRise
        symm
        refine Finset.sum_bij (fun j _ => j.val) ?_ ?_ ?_ ?_
        · intro j _; exact Finset.mem_range.mpr j.isLt
        · intro j1 _ j2 _ h; exact Fin.ext h
        · intro r hr; exact ⟨⟨r, Finset.mem_range.mp hr⟩, Finset.mem_univ _, rfl⟩
        · intro j _
          have hj := j.isLt
          simp only [hofY (1 + j.val) (by omega), hofY (1 + j.val + 1) (by omega),
            show 1 + j.val ≠ 0 by omega, show 1 + j.val ≠ Y by omega,
            show 1 + j.val + 1 ≠ 0 by omega, show 1 + j.val + 1 ≠ Y by omega, ↓reduceIte, ↓reduceDIte]
          congr 1 <;> apply congrArg p.val.2 <;> ext <;> simp <;> omega
      dsimp only [toF, gridToF]; simp only [hh_eq, hY_eq]
      simp only [hof5 3 (by omega), hof5 1 (by omega), Nat.one_ne_zero,
        show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 2 by decide,
        ↓reduceIte, ↓reduceDIte]
      rw [hsum_col pR, hsum_col pL]
    dsimp only
    simp only [Nat.zero_mul, Nat.add_zero]
    rw [hhor, zero_add, hvert, hpRr, hpLr]
    ring

lemma Jaux_eq_nine_mul_conv (k q : Nat) : Jaux k q = 9 * conv (k + 1) q := by
  unfold Jaux
  let n : Nat := k + 1
  set h : Nat := gridH k
  set Y : Nat := gridY k
  have hh : h = 3 * n := rfl
  have hY : Y = h + 2 := by dsimp only [Y, gridY]; omega
  have hh_eq : gridH k = h := rfl
  have hY_eq : gridY k = Y := rfl
  have hcard_GoodR : ∀ r : Int, Fintype.card (GridGoodR k r) = aSeq n r := by
    intro r
    rw [Fintype.card_subtype]
    have hEq := (countS_countU_eq_T h (1 + off n + 6 * r)).2
    have hmod : (1 + off n + 6 * r) % 2 = (h : Int) % 2 := by
      unfold off; split_ifs with hodd <;> omega
    rw [if_pos hmod] at hEq
    have hsub : 1 + off n + 6 * r - 1 = 6 * r + off n := by omega
    rw [hsub] at hEq
    exact hEq
  have hcard_Param : Fintype.card (GridParam k q) = 9 * conv n q := by
    dsimp only [GridParam]
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_sigma]
    simp only [Fintype.card_prod, hcard_GoodR]
    rw [Finset.sum_coe_sort (s := Finset.Icc (-(n : Int)) (n : Int)) (fun r => aSeq n r * aSeq n (r + q))]
    unfold conv
    ring
  rw [← hcard_Param]
  symm
  rw [← Finset.card_univ]
  refine Finset.card_bij (fun z _ => gridToF k q z) ?_ ?_ ?_
  · intro z _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, gridToF_mem k q z⟩
  · rintro ⟨t1, t2, ⟨r, hr⟩, ⟨pL, hpLd, hpLr⟩, ⟨pR, hpRd, hpRr⟩⟩ _
      ⟨t1', t2', ⟨r', hr'⟩, ⟨pL', hpLd', hpLr'⟩, ⟨pR', hpRd', hpRr'⟩⟩ _ heq
    have ht1 : t1 = t1' := by
      apply midPair_inj
      have h0 := congrFun (congrFun heq ⟨2, by omega⟩) ⟨0, by omega⟩
      have h1 := congrFun (congrFun heq ⟨2, by omega⟩) ⟨1, by omega⟩
      simp [gridToF] at h0 h1
      exact Prod.ext h0 h1
    have ht2 : t2 = t2' := by
      apply midPair_inj
      have h0 := congrFun (congrFun heq ⟨2, by omega⟩) ⟨h + 1, by omega⟩
      have h1 := congrFun (congrFun heq ⟨2, by omega⟩) ⟨Y, by omega⟩
      simp [gridToF, hh_eq, hY_eq, show h + 1 ≠ 0 by omega, show h + 1 ≠ 1 by omega, show Y ≠ 0 by omega,
        show Y ≠ 1 by omega, show Y ≠ h + 1 by omega] at h0 h1
      exact Prod.ext h0 h1
    have hpL_eq : pL = pL' := by
      apply Subtype.ext; apply Prod.ext <;> funext j
      · have hj := congrFun (congrFun heq ⟨0, by omega⟩) ⟨j.val + 1, by omega⟩
        simp only [gridToF, hh_eq, hY_eq, show j.val + 1 ≠ 0 by omega, show j.val + 1 ≠ Y by omega, ↓reduceIte, ↓reduceDIte] at hj
        have : (⟨j.val + 1 - 1, by omega⟩ : Fin (h + 1)) = j := by ext; simp
        rwa [this] at hj
      · have hj := congrFun (congrFun heq ⟨1, by omega⟩) ⟨j.val + 1, by omega⟩
        simp only [gridToF, hh_eq, hY_eq, show j.val + 1 ≠ 0 by omega, show j.val + 1 ≠ Y by omega, ↓reduceIte, ↓reduceDIte] at hj
        have : (⟨j.val + 1 - 1, by omega⟩ : Fin (h + 1)) = j := by ext; simp
        rwa [this] at hj
    have hpR_eq : pR = pR' := by
      apply Subtype.ext; apply Prod.ext <;> funext j
      · have hj := congrFun (congrFun heq ⟨4, by omega⟩) ⟨j.val + 1, by omega⟩
        simp only [gridToF, hh_eq, hY_eq, show j.val + 1 ≠ 0 by omega, show j.val + 1 ≠ Y by omega, ↓reduceIte, ↓reduceDIte] at hj
        have : (⟨j.val + 1 - 1, by omega⟩ : Fin (h + 1)) = j := by ext; simp
        rwa [this] at hj
      · have hj := congrFun (congrFun heq ⟨3, by omega⟩) ⟨j.val + 1, by omega⟩
        simp only [gridToF, hh_eq, hY_eq, show j.val + 1 ≠ 0 by omega, show j.val + 1 ≠ Y by omega, ↓reduceIte, ↓reduceDIte] at hj
        have : (⟨j.val + 1 - 1, by omega⟩ : Fin (h + 1)) = j := by ext; simp
        rwa [this] at hj
    have hr_eq : r = r' := by
      rw [hpL_eq] at hpLr
      have heq_r : 1 + off n + 6 * r = 1 + off n + 6 * r' := hpLr.symm.trans hpLr'
      omega
    subst ht1; subst ht2; subst hr_eq
    congr 1; congr 1
    exact Sigma.ext rfl (heq_of_eq (Prod.ext (Subtype.ext hpL_eq) (Subtype.ext hpR_eq)))
  · intro f hf
    obtain ⟨h1, h2, h3⟩ := (Finset.mem_filter.mp hf).2
    dsimp only [gridOk] at h1 h2 h3; simp only [hh_eq] at h1 h2 h3
    have hof5 : ∀ x ≤ 4, (Fin.ofNat 5 x).val = x := fun x hx => Nat.mod_eq_of_lt (by omega)
    have hofY : ∀ y ≤ Y, (Fin.ofNat (gridY k + 1) y).val = y := fun y hy => Nat.mod_eq_of_lt (by omega)
    have hlive : ∀ x y, (∀ i < 1, ¬ (x = 2 ∧ 1 + i * (h + 1) < y ∧ y < 1 + i * (h + 1) + h)) ↔
        ¬ (x = 2 ∧ 1 < y ∧ y < h + 1) := by
      intro x y
      constructor
      · intro hl
        have h0 := hl 0 (by omega)
        simp only [Nat.zero_mul, Nat.add_zero] at h0
        rintro ⟨hx2, hy1, hy2⟩
        exact h0 ⟨hx2, hy1, by omega⟩
      · intro hl i hi
        have : i = 0 := by omega
        subst this
        simp only [Nat.zero_mul, Nat.add_zero]
        rintro ⟨hx2, hy1, hy2⟩
        exact hl ⟨hx2, hy1, by omega⟩
    have hbd : ∀ (x : Nat) (hx : x ≤ 4), x ≠ 2 →
        let b : Fin 3 := if x = 0 ∨ x = 4 then 1 else 0
        let u : Fin 3 := if x = 0 ∨ x = 4 then 0 else 1
        f ⟨x, by omega⟩ ⟨0, by omega⟩ = u ∧
        f ⟨x, by omega⟩ ⟨Y, by omega⟩ = b ∧
        f ⟨x, by omega⟩ ⟨1, by omega⟩ = b ∧
        f ⟨x, by omega⟩ ⟨h + 1, by omega⟩ = u := by
      intro x hx hx2
      have hb := h2 x hx hx2
      have hb0 := hb.2.2 0 (by omega)
      have ex : Fin.ofNat 5 x = ⟨x, by omega⟩ := Fin.ext (hof5 x hx)
      have e0 : Fin.ofNat (gridY k + 1) 0 = ⟨0, by omega⟩ := Fin.ext (hofY 0 (by omega))
      have eY : Fin.ofNat (gridY k + 1) Y = ⟨Y, by omega⟩ := Fin.ext (hofY Y le_rfl)
      have e1 : Fin.ofNat (gridY k + 1) 1 = ⟨1, by omega⟩ := Fin.ext (hofY 1 (by omega))
      have eh : Fin.ofNat (gridY k + 1) (1 + h) = ⟨h + 1, by omega⟩ :=
        Fin.ext (by rw [hofY (1 + h) (by omega)]; exact Nat.add_comm 1 h)
      rw [ex, e0, eY] at hb
      simp only [Nat.zero_mul, Nat.add_zero, ex, e1, eh] at hb0
      exact ⟨hb.1, hb.2.1, hb0.1, hb0.2⟩
    have hm1_ex : ∃ t1 : Fin 3, midPair t1 = (f ⟨2, by omega⟩ ⟨0, by omega⟩, f ⟨2, by omega⟩ ⟨1, by omega⟩) := by
      rw [← midPair_spec]
      have b1 := hbd 1 (by omega) (by omega)
      have h10 := (h1 1 (by omega) 0 (by omega)).2 ((hlive 1 0).mpr (by omega))
      have h11 := (h1 1 (by omega) 1 (by omega)).2 ((hlive 1 1).mpr (by omega))
      have h20 := (h1 2 (by omega) 0 (by omega)).2 ((hlive 2 0).mpr (by omega))
      have e1 : Fin.ofNat 5 1 = ⟨1, by omega⟩ := Fin.ext (hof5 1 (by omega))
      have e2 : Fin.ofNat 5 2 = ⟨2, by omega⟩ := Fin.ext (hof5 2 (by omega))
      have ey0 : Fin.ofNat (gridY k + 1) 0 = ⟨0, by omega⟩ := Fin.ext (hofY 0 (by omega))
      have ey1 : Fin.ofNat (gridY k + 1) 1 = ⟨1, by omega⟩ := Fin.ext (hofY 1 (by omega))
      have a1 : f ⟨1, by omega⟩ ⟨0, by omega⟩ ≠ f ⟨2, by omega⟩ ⟨0, by omega⟩ := by
        have := h10.1 (by omega) ((hlive 2 0).mpr (by omega))
        simpa only [show (1 + 1 : Nat) = 2 by rfl, e1, e2, ey0] using this
      have a2 : f ⟨1, by omega⟩ ⟨1, by omega⟩ ≠ f ⟨2, by omega⟩ ⟨1, by omega⟩ := by
        have := h11.1 (by omega) ((hlive 2 1).mpr (by omega))
        simpa only [show (1 + 1 : Nat) = 2 by rfl, e1, e2, ey1] using this
      have a3 : f ⟨2, by omega⟩ ⟨0, by omega⟩ ≠ f ⟨2, by omega⟩ ⟨1, by omega⟩ := by
        have := h20.2 (by omega) ((hlive 2 1).mpr (by omega))
        simpa only [Nat.zero_add, e2, ey0, ey1] using this
      dsimp only at b1
      rw [b1.1] at a1; rw [b1.2.2.1] at a2
      exact ⟨a1.symm, a2.symm, a3⟩
    have hm2_ex : ∃ t2 : Fin 3, midPair t2 = (f ⟨2, by omega⟩ ⟨h + 1, by omega⟩, f ⟨2, by omega⟩ ⟨Y, by omega⟩) := by
      rw [← midPair_spec]
      have b1 := hbd 1 (by omega) (by omega)
      have h1h := (h1 1 (by omega) (h + 1) (by omega)).2 ((hlive 1 (h + 1)).mpr (by omega))
      have h1Y := (h1 1 (by omega) Y (by omega)).2 ((hlive 1 Y).mpr (by omega))
      have h2h := (h1 2 (by omega) (h + 1) (by omega)).2 ((hlive 2 (h + 1)).mpr (by omega))
      have e1 : Fin.ofNat 5 1 = ⟨1, by omega⟩ := Fin.ext (hof5 1 (by omega))
      have e2 : Fin.ofNat 5 2 = ⟨2, by omega⟩ := Fin.ext (hof5 2 (by omega))
      have eyh : Fin.ofNat (gridY k + 1) (h + 1) = ⟨h + 1, by omega⟩ := Fin.ext (hofY (h + 1) (by omega))
      have eyY : Fin.ofNat (gridY k + 1) Y = ⟨Y, by omega⟩ := Fin.ext (hofY Y le_rfl)
      have a1 : f ⟨1, by omega⟩ ⟨h + 1, by omega⟩ ≠ f ⟨2, by omega⟩ ⟨h + 1, by omega⟩ := by
        have := h1h.1 (by omega) ((hlive 2 (h + 1)).mpr (by omega))
        simpa only [show (1 + 1 : Nat) = 2 by rfl, e1, e2, eyh] using this
      have a2 : f ⟨1, by omega⟩ ⟨Y, by omega⟩ ≠ f ⟨2, by omega⟩ ⟨Y, by omega⟩ := by
        have := h1Y.1 (by omega) ((hlive 2 Y).mpr (by omega))
        simpa only [show (1 + 1 : Nat) = 2 by rfl, e1, e2, eyY] using this
      have a3 : f ⟨2, by omega⟩ ⟨h + 1, by omega⟩ ≠ f ⟨2, by omega⟩ ⟨Y, by omega⟩ := by
        have := h2h.2 (by omega) ((hlive 2 (h + 1 + 1)).mpr (by omega))
        have h2' : Fin.ofNat (gridY k + 1) (h + 1 + 1) = ⟨Y, by omega⟩ :=
          Fin.ext (by rw [hofY (h + 1 + 1) (by omega)]; exact hY.symm)
        rwa [e2, eyh, h2'] at this
      dsimp only at b1
      rw [b1.2.2.2] at a1; rw [b1.2.1] at a2
      exact ⟨a1.symm, a2.symm, a3⟩
    obtain ⟨t1, ht1⟩ := hm1_ex
    obtain ⟨t2, ht2⟩ := hm2_ex
    let pL : Strip h := ⟨(fun j => f ⟨0, by omega⟩ ⟨j.val + 1, by have := j.isLt; omega⟩,
        fun j => f ⟨1, by omega⟩ ⟨j.val + 1, by have := j.isLt; omega⟩), by
      have b0 := hbd 0 (by omega) (by omega)
      have b1 := hbd 1 (by omega) (by omega)
      refine ⟨b0.2.2.1, b1.2.2.1, ?_, ?_⟩
      · intro j
        have hj := j.isLt
        have := (h1 0 (by omega) (j.val + 1) (by omega)).2 ((hlive 0 _).mpr (by omega))
        have hne := this.1 (by omega) ((hlive 1 _).mpr (by omega))
        have e0 : Fin.ofNat 5 0 = ⟨0, by omega⟩ := Fin.ext (hof5 0 (by omega))
        have e1 : Fin.ofNat 5 1 = ⟨1, by omega⟩ := Fin.ext (hof5 1 (by omega))
        have ey : Fin.ofNat (gridY k + 1) (j.val + 1) = ⟨j.val + 1, by omega⟩ := Fin.ext (hofY _ (by omega))
        simpa only [Nat.zero_add, e0, e1, ey] using hne
      · intro j
        have hj := j.isLt
        have ha0 := ((h1 0 (by omega) (j.val + 1) (by omega)).2 ((hlive 0 _).mpr (by omega))).2 (by omega)
          ((hlive 0 _).mpr (by omega))
        have ha1 := ((h1 1 (by omega) (j.val + 1) (by omega)).2 ((hlive 1 _).mpr (by omega))).2 (by omega)
          ((hlive 1 _).mpr (by omega))
        have e0 : Fin.ofNat 5 0 = ⟨0, by omega⟩ := Fin.ext (hof5 0 (by omega))
        have e1 : Fin.ofNat 5 1 = ⟨1, by omega⟩ := Fin.ext (hof5 1 (by omega))
        have ey1 : Fin.ofNat (gridY k + 1) (j.val + 1) = ⟨j.castSucc.val + 1, by omega⟩ := Fin.ext (hofY _ (by omega))
        have ey2 : Fin.ofNat (gridY k + 1) (j.val + 1 + 1) = ⟨j.succ.val + 1, by omega⟩ := Fin.ext (by rw [hofY _ (by omega)]; simp)
        rw [e0, ey1, ey2] at ha0; rw [e1, ey1, ey2] at ha1
        exact ⟨ha0, ha1⟩⟩
    let pR : Strip h := ⟨(fun j => f ⟨4, by omega⟩ ⟨j.val + 1, by have := j.isLt; omega⟩,
        fun j => f ⟨3, by omega⟩ ⟨j.val + 1, by have := j.isLt; omega⟩), by
      have b4 := hbd 4 (by omega) (by omega)
      have b3 := hbd 3 (by omega) (by omega)
      refine ⟨b4.2.2.1, b3.2.2.1, ?_, ?_⟩
      · intro j
        have hj := j.isLt
        have := (h1 3 (by omega) (j.val + 1) (by omega)).2 ((hlive 3 _).mpr (by omega))
        have hne := this.1 (by omega) ((hlive 4 _).mpr (by omega))
        have e3 : Fin.ofNat 5 3 = ⟨3, by omega⟩ := Fin.ext (hof5 3 (by omega))
        have e4 : Fin.ofNat 5 4 = ⟨4, by omega⟩ := Fin.ext (hof5 4 (by omega))
        have ey : Fin.ofNat (gridY k + 1) (j.val + 1) = ⟨j.val + 1, by omega⟩ := Fin.ext (hofY _ (by omega))
        have hne' : f ⟨3, by omega⟩ ⟨j.val + 1, by omega⟩ ≠ f ⟨4, by omega⟩ ⟨j.val + 1, by omega⟩ := by
          simpa only [show (3 + 1 : Nat) = 4 by rfl, e3, e4, ey] using hne
        exact hne'.symm
      · intro j
        have hj := j.isLt
        have ha4 := ((h1 4 (by omega) (j.val + 1) (by omega)).2 ((hlive 4 _).mpr (by omega))).2 (by omega)
          ((hlive 4 _).mpr (by omega))
        have ha3 := ((h1 3 (by omega) (j.val + 1) (by omega)).2 ((hlive 3 _).mpr (by omega))).2 (by omega)
          ((hlive 3 _).mpr (by omega))
        have e4 : Fin.ofNat 5 4 = ⟨4, by omega⟩ := Fin.ext (hof5 4 (by omega))
        have e3 : Fin.ofNat 5 3 = ⟨3, by omega⟩ := Fin.ext (hof5 3 (by omega))
        have ey1 : Fin.ofNat (gridY k + 1) (j.val + 1) = ⟨j.castSucc.val + 1, by omega⟩ := Fin.ext (hofY _ (by omega))
        have ey2 : Fin.ofNat (gridY k + 1) (j.val + 1 + 1) = ⟨j.succ.val + 1, by omega⟩ := Fin.ext (by rw [hofY _ (by omega)]; simp)
        rw [e4, ey1, ey2] at ha4; rw [e3, ey1, ey2] at ha3
        exact ⟨ha4, ha3⟩⟩
    have hEndL : stripDiff pL = 1 ∧ stripRise pL % 3 = 1 :=
      (strip_end_iff pL).mp ⟨(hbd 0 (by omega) (by omega)).2.2.2, (hbd 1 (by omega) (by omega)).2.2.2⟩
    have hEndR : stripDiff pR = 1 ∧ stripRise pR % 3 = 1 :=
      (strip_end_iff pR).mp ⟨(hbd 4 (by omega) (by omega)).2.2.2, (hbd 3 (by omega) (by omega)).2.2.2⟩
    have hparL : stripRise pL % 2 = (h : Int) % 2 := by
      have hpos : 0 < countU h (stripRise pL) := by
        unfold countU
        exact Finset.card_pos.mpr ⟨pL, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEndL.1, rfl⟩⟩
      rw [(countS_countU_eq_T h (stripRise pL)).2] at hpos
      split_ifs at hpos with hm
      · exact hm
      · omega
    have hrise_eq : stripRise pR - stripRise pL = 6 * (q : Int) := by
      have h30 := h3 0 (by omega)
      simp only [Nat.zero_mul, Nat.add_zero] at h30
      have hhor : (∑ x ∈ Finset.range 2,
          (step3 (f (Fin.ofNat 5 (1 + x)) (Fin.ofNat (gridY k + 1) 1))
            (f (Fin.ofNat 5 (2 + x)) (Fin.ofNat (gridY k + 1) 1)) -
          step3 (f (Fin.ofNat 5 (1 + x)) (Fin.ofNat (gridY k + 1) (1 + h)))
            (f (Fin.ofNat 5 (2 + x)) (Fin.ofNat (gridY k + 1) (1 + h))))) = 0 := by
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        have e1 : Fin.ofNat 5 1 = ⟨1, by omega⟩ := Fin.ext (hof5 1 (by omega))
        have e2 : Fin.ofNat 5 2 = ⟨2, by omega⟩ := Fin.ext (hof5 2 (by omega))
        have e3 : Fin.ofNat 5 3 = ⟨3, by omega⟩ := Fin.ext (hof5 3 (by omega))
        have ey1 : Fin.ofNat (gridY k + 1) 1 = ⟨1, by omega⟩ := Fin.ext (hofY 1 (by omega))
        have eyh : Fin.ofNat (gridY k + 1) (1 + h) = ⟨h + 1, by omega⟩ :=
          Fin.ext (by rw [hofY (1 + h) (by omega)]; exact Nat.add_comm 1 h)
        simp only [Nat.add_zero, show (1 + 1 : Nat) = 2 by rfl, show (2 + 1 : Nat) = 3 by rfl,
          e1, e2, e3, ey1, eyh]
        have b1 := hbd 1 (by omega) (by omega)
        have b3 := hbd 3 (by omega) (by omega)
        dsimp only at b1 b3
        simp only [show ¬(1 = 0 ∨ 1 = 4) by decide, show ¬(3 = 0 ∨ 3 = 4) by decide, ↓reduceIte] at b1 b3
        rw [b1.2.2.1, b3.2.2.1, b1.2.2.2, b3.2.2.2]
        have hm1 := (midPair_spec _ _).mpr ⟨t1, ht1⟩
        have hm2 := (midPair_spec _ _).mpr ⟨t2, ht2⟩
        have s1 := step3_horiz_zero _ hm1.2.1
        have s2 := step3_horiz_one _ hm2.1
        linarith
      have hvert : (∑ j ∈ Finset.range h,
          (step3 (f (Fin.ofNat 5 3) (Fin.ofNat (gridY k + 1) (1 + j)))
            (f (Fin.ofNat 5 3) (Fin.ofNat (gridY k + 1) (1 + j + 1))) -
          step3 (f (Fin.ofNat 5 1) (Fin.ofNat (gridY k + 1) (1 + j)))
            (f (Fin.ofNat 5 1) (Fin.ofNat (gridY k + 1) (1 + j + 1))))) =
          stripRise pR - stripRise pL := by
        rw [Finset.sum_sub_distrib]
        have hcol : ∀ (x : Nat) (hx : x ≤ 4) (p : Strip h)
            (hp : ∀ j : Fin (h + 1), p.val.2 j = f ⟨x, by omega⟩ ⟨j.val + 1, by have := j.isLt; omega⟩),
            (∑ j ∈ Finset.range h,
              step3 (f (Fin.ofNat 5 x) (Fin.ofNat (gridY k + 1) (1 + j)))
                (f (Fin.ofNat 5 x) (Fin.ofNat (gridY k + 1) (1 + j + 1)))) = stripRise p := by
          intro x hx p hp
          unfold stripRise
          symm
          refine Finset.sum_bij (fun j _ => j.val) ?_ ?_ ?_ ?_
          · intro j _; exact Finset.mem_range.mpr j.isLt
          · intro j1 _ j2 _ h; exact Fin.ext h
          · intro r hr; exact ⟨⟨r, Finset.mem_range.mp hr⟩, Finset.mem_univ _, rfl⟩
          · intro j _
            have hj := j.isLt
            rw [hp j.castSucc, hp j.succ]
            have ex : Fin.ofNat 5 x = ⟨x, by omega⟩ := Fin.ext (hof5 x hx)
            have ey1 : Fin.ofNat (gridY k + 1) (1 + j.val) = ⟨j.castSucc.val + 1, by omega⟩ :=
              Fin.ext (by rw [hofY _ (by omega)]; simp; omega)
            have ey2 : Fin.ofNat (gridY k + 1) (1 + j.val + 1) = ⟨j.succ.val + 1, by omega⟩ :=
              Fin.ext (by rw [hofY _ (by omega)]; simp; omega)
            rw [ex, ey1, ey2]
        rw [hcol 3 (by omega) pR (fun _ => rfl), hcol 1 (by omega) pL (fun _ => rfl)]
      rw [hhor, zero_add, hvert] at h30
      exact h30
    let r : Int := (stripRise pL - 1 - off n) / 6
    have hr_eq : stripRise pL = 1 + off n + 6 * r := by
      have hdiv : (stripRise pL - 1 - off n) % 6 = 0 := by
        unfold off; split_ifs with hodd <;> omega
      dsimp only [r]; omega
    have hr_bound : r ∈ Finset.Icc (-(n : Int)) (n : Int) := by
      have hpos : 0 < countU h (stripRise pL) :=
        Finset.card_pos.mpr ⟨pL, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEndL.1, rfl⟩⟩
      rw [(countS_countU_eq_T h (stripRise pL)).2, if_pos hparL, hr_eq] at hpos
      have hsub : 1 + off n + 6 * r - 1 = 6 * r + off n := by omega
      rw [hsub] at hpos
      have hle := (T_pos_iff h _).mp hpos
      rw [Finset.mem_Icc]
      unfold off at hle
      split_ifs at hle <;> rcases le_or_gt 0 r with h0 | h0
      · rw [abs_of_nonneg (by omega)] at hle; omega
      · rw [abs_of_neg (by omega)] at hle; omega
      · rw [abs_of_nonneg (by omega)] at hle; omega
      · rw [abs_of_neg (by omega)] at hle; omega
    have hrR_eq : stripRise pR = 1 + off n + 6 * (r + q) := by omega
    refine ⟨⟨t1, t2, ⟨r, hr_bound⟩, ⟨pL, hEndL.1, hr_eq⟩, ⟨pR, hEndR.1, hrR_eq⟩⟩, Finset.mem_univ _, ?_⟩
    funext x y
    dsimp only [gridToF]; simp only [hh_eq, hY_eq]
    have hy_lt : y.val < Y + 1 := y.isLt
    have hY0 : Y ≠ 0 := by omega
    have hY1 : Y ≠ 1 := by omega
    have hYh : Y ≠ h + 1 := by omega
    have hh0 : h + 1 ≠ 0 := by omega
    have hh1 : h + 1 ≠ 1 := by omega
    have h1lt : 1 < Y + 1 := by omega
    have hhlt : h + 1 < Y + 1 := by omega
    have hb00 := (hbd 0 (by decide) (by decide)).1
    have hb0Y := (hbd 0 (by decide) (by decide)).2.1
    have hb10 := (hbd 1 (by decide) (by decide)).1
    have hb1Y := (hbd 1 (by decide) (by decide)).2.1
    have hb30 := (hbd 3 (by decide) (by decide)).1
    have hb3Y := (hbd 3 (by decide) (by decide)).2.1
    have hb40 := (hbd 4 (by decide) (by decide)).1
    have hb4Y := (hbd 4 (by decide) (by decide)).2.1
    simp only [true_or, or_true, show ¬(1 = 0 ∨ 1 = 4) by decide, show ¬(3 = 0 ∨ 3 = 4) by decide, ↓reduceIte]
      at hb00 hb0Y hb10 hb1Y hb30 hb3Y hb40 hb4Y
    fin_cases x
    · by_cases hy0 : y.val = 0
      · have hy' : y = ⟨0, Nat.zero_lt_succ Y⟩ := Fin.ext hy0
        rw [hy']
        simp only [Fin.val_zero, ↓reduceIte, ↓reduceDIte]
        exact hb00.symm
      · by_cases hyY : y.val = Y
        · have hy' : y = ⟨Y, Nat.lt_succ_self Y⟩ := Fin.ext hyY
          rw [hy']
          simp only [Fin.val_zero, ↓reduceIte, hY0, ↓reduceDIte]
          exact hb0Y.symm
        · simp only [Fin.val_zero, ↓reduceIte, hy0, hyY, ↓reduceDIte, pL]
          exact congrArg (f ⟨0, by decide⟩) (Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero hy0)))
    · by_cases hy0 : y.val = 0
      · have hy' : y = ⟨0, Nat.zero_lt_succ Y⟩ := Fin.ext hy0
        rw [hy']
        simp only [Fin.val_one, Nat.one_ne_zero, ↓reduceIte, ↓reduceDIte]
        exact hb10.symm
      · by_cases hyY : y.val = Y
        · have hy' : y = ⟨Y, Nat.lt_succ_self Y⟩ := Fin.ext hyY
          rw [hy']
          simp only [Fin.val_one, Nat.one_ne_zero, ↓reduceIte, hY0, ↓reduceDIte]
          exact hb1Y.symm
        · simp only [Fin.val_one, Nat.one_ne_zero, ↓reduceIte, hy0, hyY, ↓reduceDIte, pL]
          exact congrArg (f ⟨1, by decide⟩) (Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero hy0)))
    · by_cases hy0 : y.val = 0
      · have hy' : y = ⟨0, Nat.zero_lt_succ Y⟩ := Fin.ext hy0
        rw [hy']
        simp only [show (2 : Fin 5).val = 2 from rfl, show (2 : Nat) ≠ 0 by decide,
          show (2 : Nat) ≠ 1 by decide, ↓reduceIte, ht1]
      · by_cases hy1 : y.val = 1
        · have hy' : y = ⟨1, h1lt⟩ := Fin.ext hy1
          rw [hy']
          simp only [show (2 : Fin 5).val = 2 from rfl, show (2 : Nat) ≠ 0 by decide,
            show (2 : Nat) ≠ 1 by decide, Nat.one_ne_zero, ↓reduceIte, ht1]
        · by_cases hyh : y.val = h + 1
          · have hy' : y = ⟨h + 1, hhlt⟩ := Fin.ext hyh
            rw [hy']
            simp only [show (2 : Fin 5).val = 2 from rfl, show (2 : Nat) ≠ 0 by decide,
              show (2 : Nat) ≠ 1 by decide, hh0, hh1, ↓reduceIte, ht2]
          · by_cases hyY : y.val = Y
            · have hy' : y = ⟨Y, Nat.lt_succ_self Y⟩ := Fin.ext hyY
              rw [hy']
              simp only [show (2 : Fin 5).val = 2 from rfl, show (2 : Nat) ≠ 0 by decide,
                show (2 : Nat) ≠ 1 by decide, hY0, hY1, hYh, ↓reduceIte, ht2]
            · simp only [show (2 : Fin 5).val = 2 from rfl, show (2 : Nat) ≠ 0 by decide,
                show (2 : Nat) ≠ 1 by decide, hy0, hy1, hyh, hyY, ↓reduceIte]
              have hnl : ¬ (∀ i < 1, ¬ (2 = 2 ∧ 1 + i * (h + 1) < y.val ∧ y.val < 1 + i * (h + 1) + h)) := by
                rw [hlive 2 y.val, not_not]; omega
              have h0 := (h1 2 (by decide) y.val (by omega)).1 hnl
              have ex : Fin.ofNat 5 2 = ⟨2, by decide⟩ := Fin.ext (hof5 2 (by decide))
              have ey : Fin.ofNat (gridY k + 1) y.val = y := Fin.ext (hofY y.val (by omega))
              rw [ex, ey] at h0
              exact h0.symm
    · by_cases hy0 : y.val = 0
      · have hy' : y = ⟨0, Nat.zero_lt_succ Y⟩ := Fin.ext hy0
        rw [hy']
        simp only [show (3 : Fin 5).val = 3 from rfl, show (3 : Nat) ≠ 0 by decide,
          show (3 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 2 by decide, ↓reduceIte, ↓reduceDIte]
        exact hb30.symm
      · by_cases hyY : y.val = Y
        · have hy' : y = ⟨Y, Nat.lt_succ_self Y⟩ := Fin.ext hyY
          rw [hy']
          simp only [show (3 : Fin 5).val = 3 from rfl, show (3 : Nat) ≠ 0 by decide,
            show (3 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 2 by decide, ↓reduceIte, hY0, ↓reduceDIte]
          exact hb3Y.symm
        · simp only [show (3 : Fin 5).val = 3 from rfl, show (3 : Nat) ≠ 0 by decide,
            show (3 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 2 by decide,
            ↓reduceIte, hy0, hyY, ↓reduceDIte, pR]
          exact congrArg (f ⟨3, by decide⟩) (Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero hy0)))
    · by_cases hy0 : y.val = 0
      · have hy' : y = ⟨0, Nat.zero_lt_succ Y⟩ := Fin.ext hy0
        rw [hy']
        simp only [show (4 : Fin 5).val = 4 from rfl, show (4 : Nat) ≠ 0 by decide,
          show (4 : Nat) ≠ 1 by decide, show (4 : Nat) ≠ 2 by decide, show (4 : Nat) ≠ 3 by decide,
          ↓reduceIte, ↓reduceDIte]
        exact hb40.symm
      · by_cases hyY : y.val = Y
        · have hy' : y = ⟨Y, Nat.lt_succ_self Y⟩ := Fin.ext hyY
          rw [hy']
          simp only [show (4 : Fin 5).val = 4 from rfl, show (4 : Nat) ≠ 0 by decide,
            show (4 : Nat) ≠ 1 by decide, show (4 : Nat) ≠ 2 by decide, show (4 : Nat) ≠ 3 by decide,
            ↓reduceIte, hY0, ↓reduceDIte]
          exact hb4Y.symm
        · simp only [show (4 : Fin 5).val = 4 from rfl, show (4 : Nat) ≠ 0 by decide,
            show (4 : Nat) ≠ 1 by decide, show (4 : Nat) ≠ 2 by decide, show (4 : Nat) ≠ 3 by decide,
            ↓reduceIte, hy0, hyY, ↓reduceDIte, pR]
          exact congrArg (f ⟨4, by decide⟩) (Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero hy0)))

-- Part 3: Fourier representation and Laplace integration-by-parts limit

noncomputable def Phi (h : Nat) (θ : ℝ) : ℝ := (1 + 2 * Real.cos θ) ^ h

lemma integral_cos_int_mul (m : Int) :
    ∫ θ in (-Real.pi)..Real.pi, Real.cos ((m : ℝ) * θ) =
      if m = 0 then 2 * Real.pi else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp [sub_neg_eq_add, two_mul]
  · simp only [hm, ↓reduceIte]
    have hmR : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
    have hderiv : ∀ x ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun θ => Real.sin ((m : ℝ) * θ) / (m : ℝ)) (Real.cos ((m : ℝ) * x)) x := by
      intro x _
      have h1 : HasDerivAt (fun θ => (m : ℝ) * θ) (m : ℝ) x := by
        simpa using (hasDerivAt_id x).const_mul (m : ℝ)
      have h2 := h1.sin.div_const (m : ℝ)
      convert h2 using 1
      field_simp [hmR]
    have hint : IntervalIntegrable (fun θ => Real.cos ((m : ℝ) * θ)) volume (-Real.pi) Real.pi :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hsin1 : Real.sin ((m : ℝ) * Real.pi) = 0 := by
      simpa [mul_comm] using Real.sin_int_mul_pi m
    have hsin2 : Real.sin ((m : ℝ) * (-Real.pi)) = 0 := by
      rw [mul_neg, Real.sin_neg, hsin1, neg_zero]
    rw [hsin1, hsin2]
    simp

lemma Phi_eq_sum_cos (h : Nat) (θ : ℝ) :
    Phi h θ = ∑ m ∈ Finset.Icc (-(h : Int)) (h : Int), (T h m : ℝ) * Real.cos ((m : ℝ) * θ) := by
  induction h with
  | zero =>
    simp [Phi, T]
  | succ h ih =>
    have hstep : Phi (h + 1) θ = (1 + 2 * Real.cos θ) * Phi h θ := by
      simp [Phi, pow_succ, mul_comm]
    rw [hstep, ih, Finset.mul_sum]
    have hcos_mul : ∀ m : Int,
        (1 + 2 * Real.cos θ) * ((T h m : ℝ) * Real.cos ((m : ℝ) * θ)) =
          (T h m : ℝ) * Real.cos (((m - 1 : Int) : ℝ) * θ) +
          (T h m : ℝ) * Real.cos ((m : ℝ) * θ) +
          (T h m : ℝ) * Real.cos (((m + 1 : Int) : ℝ) * θ) := by
      intro m
      have h1 : Real.cos (((m + 1 : Int) : ℝ) * θ) + Real.cos (((m - 1 : Int) : ℝ) * θ) =
          2 * Real.cos ((m : ℝ) * θ) * Real.cos θ := by
        have e1 : ((m + 1 : Int) : ℝ) * θ = (m : ℝ) * θ + θ := by push_cast; ring
        have e2 : ((m - 1 : Int) : ℝ) * θ = (m : ℝ) * θ - θ := by push_cast; ring
        rw [e1, e2, Real.cos_add, Real.cos_sub]
        ring
      linear_combination -(T h m : ℝ) * h1
    simp_rw [hcos_mul, Finset.sum_add_distrib]
    have hshift : ∀ s : Int, s.natAbs ≤ 1 →
        (∑ m ∈ Finset.Icc (-(h : Int)) (h : Int), (T h m : ℝ) * Real.cos (((m + s : Int) : ℝ) * θ)) =
        ∑ k ∈ Finset.Icc (-((h + 1 : Nat) : Int)) ((h + 1 : Nat) : Int),
          (T h (k - s) : ℝ) * Real.cos ((k : ℝ) * θ) := by
      intro s hs
      have hbij : (∑ m ∈ Finset.Icc (-(h : Int)) (h : Int), (T h m : ℝ) * Real.cos (((m + s : Int) : ℝ) * θ)) =
          ∑ k ∈ Finset.Icc (-(h : Int) + s) ((h : Int) + s),
            (T h (k - s) : ℝ) * Real.cos ((k : ℝ) * θ) := by
        refine Finset.sum_bij (fun m _ => m + s) ?_ ?_ ?_ ?_
        · intro m hm; rw [Finset.mem_Icc] at hm ⊢; omega
        · intro m1 _ m2 _ h; omega
        · intro k hk; rw [Finset.mem_Icc] at hk
          exact ⟨k - s, Finset.mem_Icc.mpr (by omega), by omega⟩
        · intro m _; simp
      rw [hbij]
      apply Finset.sum_subset
      · intro k hk; rw [Finset.mem_Icc] at hk ⊢; push_cast; omega
      · intro k _ hknot
        rw [Finset.mem_Icc] at hknot
        have hgt : (h : Int) < |k - s| := by
          rcases le_or_gt 0 (k - s) with h0 | h0
          · rw [abs_of_nonneg h0]; omega
          · rw [abs_of_neg h0]; omega
        rw [T_eq_zero_of_lt h (k - s) hgt]; simp
    have s_neg := hshift (-1) (by decide)
    have s_zero := hshift 0 (by decide)
    have s_pos := hshift 1 (by decide)
    simp only [sub_zero, add_zero] at s_zero
    have e_m1 : ∀ m : Int, m + (-1) = m - 1 := fun m => by omega
    have e_sm1 : ∀ k : Int, k - (-1) = k + 1 := fun k => by omega
    simp_rw [e_m1, e_sm1] at s_neg
    rw [s_neg, s_zero, s_pos, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp only [T, Nat.cast_add]
    ring

noncomputable def Pn (n : Nat) (θ : ℝ) : ℝ :=
  (1 / 6 : ℝ) * ∑ j ∈ Finset.range 6,
    (if n % 2 = 1 then (1 : ℝ) else (-1 : ℝ) ^ j) *
      Phi (3 * n) (θ + (j : ℝ) * (Real.pi / 3))

lemma cos_six_filter (n : Nat) (m : Int) :
    (1 / 6 : ℝ) * ∑ j ∈ Finset.range 6,
      (if n % 2 = 1 then (1 : ℝ) else (-1 : ℝ) ^ j) * Real.cos ((m : ℝ) * ((j : ℝ) * (Real.pi / 3))) =
    if m % 6 = off n then 1 else 0 := by
  have hcos_red : ∀ (j : Nat),
      Real.cos ((m : ℝ) * ((j : ℝ) * (Real.pi / 3))) =
        Real.cos ((((m % 6 : Int) : ℝ) * (j : ℝ)) * (Real.pi / 3)) := by
    intro j
    have hm : (m : ℝ) = 6 * ((m / 6 : Int) : ℝ) + ((m % 6 : Int) : ℝ) := by
      have : 6 * (m / 6) + m % 6 = m := by omega
      exact_mod_cast this.symm
    have harg : (m : ℝ) * ((j : ℝ) * (Real.pi / 3)) =
        (((m % 6 : Int) : ℝ) * (j : ℝ)) * (Real.pi / 3) + (((m / 6 : Int) * (j : Int) : Int) : ℝ) * (2 * Real.pi) := by
      rw [hm]; push_cast; ring
    rw [harg, Real.cos_add_int_mul_two_pi]
  simp_rw [hcos_red]
  have hc0 : Real.cos 0 = 1 := Real.cos_zero
  have hc1 : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
  have hc2 : Real.cos (2 * (Real.pi / 3)) = -(1 / 2) := by
    have : 2 * (Real.pi / 3) = Real.pi - Real.pi / 3 := by ring
    rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]
  have hc3 : Real.cos (3 * (Real.pi / 3)) = -1 := by
    have : 3 * (Real.pi / 3) = Real.pi := by ring
    rw [this, Real.cos_pi]
  have hc4 : Real.cos (4 * (Real.pi / 3)) = -(1 / 2) := by
    have : 4 * (Real.pi / 3) = Real.pi / 3 + Real.pi := by ring
    rw [this, Real.cos_add_pi, Real.cos_pi_div_three]
  have hc5 : Real.cos (5 * (Real.pi / 3)) = 1 / 2 := by
    have : 5 * (Real.pi / 3) = 2 * Real.pi - Real.pi / 3 := by ring
    rw [this, Real.cos_two_pi_sub, Real.cos_pi_div_three]
  have hcos_mod : ∀ (r : Nat), Real.cos ((r : ℝ) * (Real.pi / 3)) =
      Real.cos (((r % 6 : Nat) : ℝ) * (Real.pi / 3)) := by
    intro r
    have hr : (r : ℝ) = ((r % 6 : Nat) : ℝ) + 6 * ((r / 6 : Nat) : ℝ) := by
      have := Nat.mod_add_div r 6
      exact_mod_cast this.symm
    have harg : (r : ℝ) * (Real.pi / 3) = ((r % 6 : Nat) : ℝ) * (Real.pi / 3) + ((r / 6 : Nat) : ℝ) * (2 * Real.pi) := by
      rw [hr]; ring
    rw [harg, Real.cos_add_nat_mul_two_pi]
  have hm_nat : ∃ a : Nat, a < 6 ∧ m % 6 = (a : Int) := ⟨(m % 6).toNat, by omega, by omega⟩
  obtain ⟨a, ha6, ha⟩ := hm_nat
  rw [ha]
  have hsimp_cos : ∀ j : Nat,
      Real.cos ((((a : Int) : ℝ) * (j : ℝ)) * (Real.pi / 3)) =
        Real.cos ((((a * j) % 6 : Nat) : ℝ) * (Real.pi / 3)) := by
    intro j
    rw [Int.cast_natCast, ← Nat.cast_mul, hcos_mod]
  simp_rw [hsimp_cos]
  unfold off
  by_cases hodd : n % 2 = 1
  · simp only [hodd, ↓reduceIte]
    interval_cases a <;>
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
        Nat.cast_ofNat, zero_add, one_mul, zero_mul, mul_zero, mul_one] <;>
      norm_num [hc0, hc1, hc2, hc3, hc4, hc5]
  · simp only [hodd, ↓reduceIte]
    interval_cases a <;>
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
        Nat.cast_ofNat, zero_add, one_mul, zero_mul, mul_zero, mul_one] <;>
      norm_num [hc0, hc1, hc2, hc3, hc4, hc5]

lemma sin_six_filter (n : Nat) (m : Int) :
    (1 / 6 : ℝ) * ∑ j ∈ Finset.range 6,
      (if n % 2 = 1 then (1 : ℝ) else (-1 : ℝ) ^ j) * Real.sin ((m : ℝ) * ((j : ℝ) * (Real.pi / 3))) = 0 := by
  have hsin_red : ∀ (j : Nat),
      Real.sin ((m : ℝ) * ((j : ℝ) * (Real.pi / 3))) =
        Real.sin ((((m % 6 : Int) : ℝ) * (j : ℝ)) * (Real.pi / 3)) := by
    intro j
    have hm : (m : ℝ) = 6 * ((m / 6 : Int) : ℝ) + ((m % 6 : Int) : ℝ) := by
      have : 6 * (m / 6) + m % 6 = m := by omega
      exact_mod_cast this.symm
    have harg : (m : ℝ) * ((j : ℝ) * (Real.pi / 3)) =
        (((m % 6 : Int) : ℝ) * (j : ℝ)) * (Real.pi / 3) + (((m / 6 : Int) * (j : Int) : Int) : ℝ) * (2 * Real.pi) := by
      rw [hm]; push_cast; ring
    rw [harg, Real.sin_add_int_mul_two_pi]
  simp_rw [hsin_red]
  have hs0 : Real.sin 0 = 0 := Real.sin_zero
  have hs1 : Real.sin (Real.pi / 3) = Real.sqrt 3 / 2 := Real.sin_pi_div_three
  have hs2 : Real.sin (2 * (Real.pi / 3)) = Real.sqrt 3 / 2 := by
    have : 2 * (Real.pi / 3) = Real.pi - Real.pi / 3 := by ring
    rw [this, Real.sin_pi_sub, Real.sin_pi_div_three]
  have hs3 : Real.sin (3 * (Real.pi / 3)) = 0 := by
    have : 3 * (Real.pi / 3) = Real.pi := by ring
    rw [this, Real.sin_pi]
  have hs4 : Real.sin (4 * (Real.pi / 3)) = -(Real.sqrt 3 / 2) := by
    have : 4 * (Real.pi / 3) = Real.pi / 3 + Real.pi := by ring
    rw [this, Real.sin_add_pi, Real.sin_pi_div_three]
  have hs5 : Real.sin (5 * (Real.pi / 3)) = -(Real.sqrt 3 / 2) := by
    have : 5 * (Real.pi / 3) = 2 * Real.pi - Real.pi / 3 := by ring
    rw [this, Real.sin_two_pi_sub, Real.sin_pi_div_three]
  have hsin_mod : ∀ (r : Nat), Real.sin ((r : ℝ) * (Real.pi / 3)) =
      Real.sin (((r % 6 : Nat) : ℝ) * (Real.pi / 3)) := by
    intro r
    have hr : (r : ℝ) = ((r % 6 : Nat) : ℝ) + 6 * ((r / 6 : Nat) : ℝ) := by
      have := Nat.mod_add_div r 6
      exact_mod_cast this.symm
    have harg : (r : ℝ) * (Real.pi / 3) = ((r % 6 : Nat) : ℝ) * (Real.pi / 3) + ((r / 6 : Nat) : ℝ) * (2 * Real.pi) := by
      rw [hr]; ring
    rw [harg, Real.sin_add_nat_mul_two_pi]
  have hm_nat : ∃ a : Nat, a < 6 ∧ m % 6 = (a : Int) := ⟨(m % 6).toNat, by omega, by omega⟩
  obtain ⟨a, ha6, ha⟩ := hm_nat
  rw [ha]
  have hsimp_sin : ∀ j : Nat,
      Real.sin ((((a : Int) : ℝ) * (j : ℝ)) * (Real.pi / 3)) =
        Real.sin ((((a * j) % 6 : Nat) : ℝ) * (Real.pi / 3)) := by
    intro j
    rw [Int.cast_natCast, ← Nat.cast_mul, hsin_mod]
  simp_rw [hsimp_sin]
  by_cases hodd : n % 2 = 1
  · simp only [hodd, ↓reduceIte]
    interval_cases a <;>
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
        Nat.cast_ofNat, zero_add, one_mul, zero_mul, mul_zero, mul_one] <;>
      norm_num [hs0, hs1, hs2, hs3, hs4, hs5] <;> ring
  · simp only [hodd, ↓reduceIte]
    interval_cases a <;>
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
        Nat.cast_ofNat, zero_add, one_mul, zero_mul, mul_zero, mul_one] <;>
      norm_num [hs0, hs1, hs2, hs3, hs4, hs5] <;> ring

lemma Pn_eq_sum (n : Nat) (θ : ℝ) :
    Pn n θ = ∑ r ∈ Finset.Icc (-(n : Int)) (n : Int),
      (aSeq n r : ℝ) * Real.cos (((6 * r + off n : Int) : ℝ) * θ) := by
  unfold Pn
  simp_rw [Phi_eq_sum_cos (3 * n)]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ m ∈ Finset.Icc (-((3 * n : Nat) : Int)) ((3 * n : Nat) : Int),
      (1 / 6 : ℝ) * ∑ j ∈ Finset.range 6,
        (if n % 2 = 1 then (1 : ℝ) else (-1 : ℝ) ^ j) *
          ((T (3 * n) m : ℝ) * Real.cos ((m : ℝ) * (θ + (j : ℝ) * (Real.pi / 3)))) =
      (if m % 6 = off n then (T (3 * n) m : ℝ) * Real.cos ((m : ℝ) * θ) else 0) := by
    intro m _
    have hcos : ∀ j : Nat,
        Real.cos ((m : ℝ) * (θ + (j : ℝ) * (Real.pi / 3))) =
          Real.cos ((m : ℝ) * θ) * Real.cos ((m : ℝ) * ((j : ℝ) * (Real.pi / 3))) -
          Real.sin ((m : ℝ) * θ) * Real.sin ((m : ℝ) * ((j : ℝ) * (Real.pi / 3))) := by
      intro j; rw [mul_add, Real.cos_add]
    simp_rw [hcos]
    have hsplit : (1 / 6 : ℝ) * ∑ j ∈ Finset.range 6,
        (if n % 2 = 1 then (1 : ℝ) else (-1 : ℝ) ^ j) *
          ((T (3 * n) m : ℝ) * (Real.cos ((m : ℝ) * θ) * Real.cos ((m : ℝ) * ((j : ℝ) * (Real.pi / 3))) -
            Real.sin ((m : ℝ) * θ) * Real.sin ((m : ℝ) * ((j : ℝ) * (Real.pi / 3))))) =
        (T (3 * n) m : ℝ) * Real.cos ((m : ℝ) * θ) *
          ((1 / 6 : ℝ) * ∑ j ∈ Finset.range 6,
            (if n % 2 = 1 then (1 : ℝ) else (-1 : ℝ) ^ j) * Real.cos ((m : ℝ) * ((j : ℝ) * (Real.pi / 3)))) -
        (T (3 * n) m : ℝ) * Real.sin ((m : ℝ) * θ) *
          ((1 / 6 : ℝ) * ∑ j ∈ Finset.range 6,
            (if n % 2 = 1 then (1 : ℝ) else (-1 : ℝ) ^ j) * Real.sin ((m : ℝ) * ((j : ℝ) * (Real.pi / 3)))) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun j _ => by ring)
    rw [hsplit, cos_six_filter n m, sin_six_filter n m]
    split_ifs <;> ring
  have hrewrite : (∑ m ∈ Finset.Icc (-((3 * n : Nat) : Int)) ((3 * n : Nat) : Int),
      (1 / 6 : ℝ) * ∑ j ∈ Finset.range 6,
        (if n % 2 = 1 then (1 : ℝ) else (-1 : ℝ) ^ j) *
          ((T (3 * n) m : ℝ) * Real.cos ((m : ℝ) * (θ + (j : ℝ) * (Real.pi / 3))))) =
      ∑ m ∈ Finset.Icc (-((3 * n : Nat) : Int)) ((3 * n : Nat) : Int),
        if m % 6 = off n then (T (3 * n) m : ℝ) * Real.cos ((m : ℝ) * θ) else 0 :=
    Finset.sum_congr rfl hinner
  rw [show (∑ m ∈ Finset.Icc (-((3 * n : Nat) : Int)) ((3 * n : Nat) : Int),
      ∑ j ∈ Finset.range 6, (1 / 6 : ℝ) * ((if n % 2 = 1 then (1 : ℝ) else (-1 : ℝ) ^ j) *
        ((T (3 * n) m : ℝ) * Real.cos ((m : ℝ) * (θ + (j : ℝ) * (Real.pi / 3)))))) =
      ∑ m ∈ Finset.Icc (-((3 * n : Nat) : Int)) ((3 * n : Nat) : Int),
        (1 / 6 : ℝ) * ∑ j ∈ Finset.range 6,
          (if n % 2 = 1 then (1 : ℝ) else (-1 : ℝ) ^ j) *
            ((T (3 * n) m : ℝ) * Real.cos ((m : ℝ) * (θ + (j : ℝ) * (Real.pi / 3)))) from by
    refine Finset.sum_congr rfl (fun m _ => (Finset.mul_sum _ _ _).symm)]
  rw [hrewrite, ← Finset.sum_filter]
  symm
  let S1 := Finset.Icc (-(n : Int)) (n : Int)
  let S2 := (Finset.Icc (-((3 * n : Nat) : Int)) ((3 * n : Nat) : Int)).filter (fun m => m % 6 = off n)
  have hsub : S1.filter (fun r => 6 * r + off n ∈ S2) ⊆ S1 := Finset.filter_subset _ _
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_bij (fun r _ => 6 * r + off n) ?_ ?_ ?_ ?_
    · intro r hr; exact (Finset.mem_filter.mp hr).2
    · intro r1 _ r2 _ h; omega
    · intro m hm
      obtain ⟨hIcc, hmod⟩ := Finset.mem_filter.mp hm
      rw [Finset.mem_Icc] at hIcc
      let r : Int := (m - off n) / 6
      have hm_eq : 6 * r + off n = m := by
        dsimp only [r]; unfold off at hmod ⊢; split_ifs at hmod ⊢ <;> omega
      have hrS1 : r ∈ S1 := by
        rw [Finset.mem_Icc]
        unfold off at hm_eq; split_ifs at hm_eq <;> omega
      exact ⟨r, Finset.mem_filter.mpr ⟨hrS1, hm_eq.symm ▸ hm⟩, hm_eq⟩
    · intro r _; rfl
  · intro r hr hnot
    have hgt : ((3 * n : Nat) : Int) < |6 * r + off n| := by
      by_contra hle
      push Not at hle
      apply hnot
      refine Finset.mem_filter.mpr ⟨hr, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ?_, ?_⟩⟩
      · constructor <;> [linarith [neg_abs_le (6 * r + off n)]; linarith [le_abs_self (6 * r + off n)]]
      · unfold off; split_ifs <;> omega
    simp [aSeq, T_eq_zero_of_lt (3 * n) (6 * r + off n) hgt]

lemma intervalIntegrable_sum_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b := by
  induction s using Finset.induction_on with
  | empty => simp [intervalIntegrable_const]
  | @insert k t hk ih =>
    simp_rw [Finset.sum_insert hk]
    exact (hf k (Finset.mem_insert_self k t)).add (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma intervalIntegral_sum_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k t hk ih =>
    simp_rw [Finset.sum_insert hk]
    have ht : IntervalIntegrable (fun x => ∑ i ∈ t, f i x) volume a b := by
      have h1 := IntervalIntegrable.sum t (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      convert h1 using 1
      funext x; simp
    rw [intervalIntegral.integral_add (hf k (Finset.mem_insert_self k t)) ht,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

lemma conv_eq_integral_full (n d : Nat) :
    (conv n d : ℝ) = (1 / (2 * Real.pi)) *
      ∫ θ in (-Real.pi)..Real.pi, (Pn n θ) ^ 2 * Real.cos ((6 * d : ℝ) * θ) := by
  have hsq : ∀ θ : ℝ, (Pn n θ) ^ 2 * Real.cos ((6 * d : ℝ) * θ) =
      ∑ r ∈ Finset.Icc (-(n : Int)) (n : Int),
        ∑ s ∈ Finset.Icc (-(n : Int)) (n : Int),
          (aSeq n r : ℝ) * (aSeq n s : ℝ) *
            ((1 / 4 : ℝ) * (
              Real.cos ((((6 * r + off n) + (6 * s + off n) + 6 * (d : Int) : Int) : ℝ) * θ) +
              Real.cos ((((6 * r + off n) + (6 * s + off n) - 6 * (d : Int) : Int) : ℝ) * θ) +
              Real.cos ((((6 * r + off n) - (6 * s + off n) + 6 * (d : Int) : Int) : ℝ) * θ) +
              Real.cos ((((6 * r + off n) - (6 * s + off n) - 6 * (d : Int) : Int) : ℝ) * θ))) := by
    intro θ
    rw [Pn_eq_sum n θ, sq, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    have htrig : ∀ A B C : ℝ, Real.cos A * Real.cos B * Real.cos C =
        (1 / 4 : ℝ) * (Real.cos (A + B + C) + Real.cos (A + B - C) +
          Real.cos (A - B + C) + Real.cos (A - B - C)) := by
      intro A B C
      rw [Real.cos_add, Real.cos_sub, Real.cos_add, Real.cos_sub,
        Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub]
      ring
    have h4 := htrig (((6 * r + off n : Int) : ℝ) * θ) (((6 * s + off n : Int) : ℝ) * θ) ((6 * d : ℝ) * θ)
    have e1 : (((6 * r + off n) + (6 * s + off n) + 6 * (d : Int) : Int) : ℝ) * θ =
        ((6 * r + off n : Int) : ℝ) * θ + ((6 * s + off n : Int) : ℝ) * θ + (6 * d : ℝ) * θ := by push_cast; ring
    have e2 : (((6 * r + off n) + (6 * s + off n) - 6 * (d : Int) : Int) : ℝ) * θ =
        ((6 * r + off n : Int) : ℝ) * θ + ((6 * s + off n : Int) : ℝ) * θ - (6 * d : ℝ) * θ := by push_cast; ring
    have e3 : (((6 * r + off n) - (6 * s + off n) + 6 * (d : Int) : Int) : ℝ) * θ =
        ((6 * r + off n : Int) : ℝ) * θ - ((6 * s + off n : Int) : ℝ) * θ + (6 * d : ℝ) * θ := by push_cast; ring
    have e4 : (((6 * r + off n) - (6 * s + off n) - 6 * (d : Int) : Int) : ℝ) * θ =
        ((6 * r + off n : Int) : ℝ) * θ - ((6 * s + off n : Int) : ℝ) * θ - (6 * d : ℝ) * θ := by push_cast; ring
    rw [e1, e2, e3, e4]
    linear_combination (aSeq n r : ℝ) * (aSeq n s : ℝ) * h4
  simp_rw [hsq]
  have hint_cos : ∀ m : Int, IntervalIntegrable (fun θ => Real.cos ((m : ℝ) * θ)) volume (-Real.pi) Real.pi :=
    fun m => (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [intervalIntegral_sum_aux]
  · simp_rw [intervalIntegral_sum_aux _ _ _ _ (fun s _ =>
      (((hint_cos _).add (hint_cos _)).add (hint_cos _)).add (hint_cos _)
        |>.const_mul _ |>.const_mul _)]
    have hterm : ∀ r s : Int,
        (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi,
          (aSeq n r : ℝ) * (aSeq n s : ℝ) *
            ((1 / 4 : ℝ) * (
              Real.cos ((((6 * r + off n) + (6 * s + off n) + 6 * (d : Int) : Int) : ℝ) * θ) +
              Real.cos ((((6 * r + off n) + (6 * s + off n) - 6 * (d : Int) : Int) : ℝ) * θ) +
              Real.cos ((((6 * r + off n) - (6 * s + off n) + 6 * (d : Int) : Int) : ℝ) * θ) +
              Real.cos ((((6 * r + off n) - (6 * s + off n) - 6 * (d : Int) : Int) : ℝ) * θ))) =
        (1 / 4 : ℝ) * ((aSeq n r : ℝ) * (aSeq n s : ℝ)) *
          ((if (6 * r + off n) + (6 * s + off n) + 6 * (d : Int) = 0 then (1 : ℝ) else 0) +
           (if (6 * r + off n) + (6 * s + off n) - 6 * (d : Int) = 0 then (1 : ℝ) else 0) +
           (if (6 * r + off n) - (6 * s + off n) + 6 * (d : Int) = 0 then (1 : ℝ) else 0) +
           (if (6 * r + off n) - (6 * s + off n) - 6 * (d : Int) = 0 then (1 : ℝ) else 0)) := by
      intro r s
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (((hint_cos _).add (hint_cos _)).add (hint_cos _)) (hint_cos _),
        intervalIntegral.integral_add ((hint_cos _).add (hint_cos _)) (hint_cos _),
        intervalIntegral.integral_add (hint_cos _) (hint_cos _),
        integral_cos_int_mul, integral_cos_int_mul, integral_cos_int_mul, integral_cos_int_mul]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      split_ifs <;> field_simp [hpi] <;> ring
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum, hterm]
    have ha_symm : ∀ s : Int, aSeq n s = T (3 * n) (-(6 * s + off n)) := by
      intro s; unfold aSeq; rw [T_symm]
    -- Compute each of the 4 indicator double sums = conv n d!
    let I := Finset.Icc (-(n : Int)) (n : Int)
    have hsplit4 : (∑ r ∈ I, ∑ s ∈ I,
        (1 / 4 : ℝ) * ((aSeq n r : ℝ) * (aSeq n s : ℝ)) *
          ((if (6 * r + off n) + (6 * s + off n) + 6 * (d : Int) = 0 then (1 : ℝ) else 0) +
           (if (6 * r + off n) + (6 * s + off n) - 6 * (d : Int) = 0 then (1 : ℝ) else 0) +
           (if (6 * r + off n) - (6 * s + off n) + 6 * (d : Int) = 0 then (1 : ℝ) else 0) +
           (if (6 * r + off n) - (6 * s + off n) - 6 * (d : Int) = 0 then (1 : ℝ) else 0))) =
        (1 / 4 : ℝ) * (
          (∑ r ∈ I, ∑ s ∈ I, if 6 * s + off n = -(6 * (r + d) + off n) then (aSeq n r : ℝ) * aSeq n s else 0) +
          (∑ r ∈ I, ∑ s ∈ I, if 6 * s + off n = -(6 * (r - d) + off n) then (aSeq n r : ℝ) * aSeq n s else 0) +
          (∑ r ∈ I, ∑ s ∈ I, if s = r + d then (aSeq n r : ℝ) * aSeq n s else 0) +
          (∑ r ∈ I, ∑ s ∈ I, if s = r - d then (aSeq n r : ℝ) * aSeq n s else 0)) := by
      rw [mul_add, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      have c1 : ((6 * r + off n) + (6 * s + off n) + 6 * (d : Int) = 0) ↔
          (6 * s + off n = -(6 * (r + d) + off n)) := by omega
      have c2 : ((6 * r + off n) + (6 * s + off n) - 6 * (d : Int) = 0) ↔
          (6 * s + off n = -(6 * (r - d) + off n)) := by omega
      have c3 : ((6 * r + off n) - (6 * s + off n) + 6 * (d : Int) = 0) ↔ (s = r + d) := by omega
      have c4 : ((6 * r + off n) - (6 * s + off n) - 6 * (d : Int) = 0) ↔ (s = r - d) := by omega
      simp only [c1, c2, c3, c4]
      split_ifs <;> ring
    rw [hsplit4]
    have hsum_plus : (∑ r ∈ I, ∑ s ∈ I, if s = r + (d : Int) then (aSeq n r : ℝ) * aSeq n s else 0) =
        (conv n d : ℝ) := by
      unfold conv; push_cast
      refine Finset.sum_congr rfl (fun r _ => ?_)
      by_cases hm : r + (d : Int) ∈ I
      · rw [Finset.sum_ite_eq' I (r + (d : Int)), if_pos hm]
      · rw [Finset.sum_ite_eq' I (r + (d : Int)), if_neg hm]
        rw [Finset.mem_Icc] at hm
        have hgt : (n : Int) < |r + d| := by
          rcases le_or_gt 0 (r + d) with h0 | h0
          · rw [abs_of_nonneg h0]; omega
          · rw [abs_of_neg h0]; omega
        rw [aSeq_eq_zero_of_gt hgt]; simp
    have hsum_minus : (∑ r ∈ I, ∑ s ∈ I, if s = r - (d : Int) then (aSeq n r : ℝ) * aSeq n s else 0) =
        (conv n d : ℝ) := by
      rw [Finset.sum_comm, ← hsum_plus]
      refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun r _ => ?_))
      have : (s = r - (d : Int)) ↔ (r = s + (d : Int)) := by omega
      simp only [this]
      split_ifs <;> ring
    have ha_refl : ∀ r : Int, aSeq n (-r - (if n % 2 = 1 then 0 else 1)) = aSeq n r := by
      intro r
      unfold aSeq off
      split_ifs <;> rw [← T_symm] <;> congr 1 <;> omega
    have hsum_neg1 : (∑ r ∈ I, ∑ s ∈ I, if 6 * s + off n = -(6 * (r + d) + off n) then (aSeq n r : ℝ) * aSeq n s else 0) =
        (conv n d : ℝ) := by
      unfold conv; push_cast
      refine Finset.sum_congr rfl (fun r _ => ?_)
      let t : Int := -(r + d) - (if n % 2 = 1 then 0 else 1)
      have hcond : ∀ s : Int, (6 * s + off n = -(6 * (r + d) + off n)) ↔ s = t := by
        intro s; dsimp only [t]; unfold off; split_ifs <;> omega
      simp_rw [hcond]
      by_cases hm : t ∈ I
      · rw [Finset.sum_ite_eq' I t, if_pos hm, ha_refl (r + d)]
      · rw [Finset.sum_ite_eq' I t, if_neg hm]
        rw [← ha_refl (r + d)]
        have hgt : (n : Int) < |t| := by
          rw [Finset.mem_Icc] at hm
          rcases le_or_gt 0 t with h0 | h0
          · rw [abs_of_nonneg h0]; omega
          · rw [abs_of_neg h0]; omega
        rw [aSeq_eq_zero_of_gt hgt]; simp
    have hsum_neg2 : (∑ r ∈ I, ∑ s ∈ I, if 6 * s + off n = -(6 * (r - d) + off n) then (aSeq n r : ℝ) * aSeq n s else 0) =
        (conv n d : ℝ) := by
      have hmid : (∑ r ∈ I, ∑ s ∈ I, if 6 * s + off n = -(6 * (r - d) + off n) then (aSeq n r : ℝ) * aSeq n s else 0) =
          ∑ r ∈ I, (aSeq n r : ℝ) * aSeq n (r - d) := by
        refine Finset.sum_congr rfl (fun r _ => ?_)
        let t : Int := -(r - d) - (if n % 2 = 1 then 0 else 1)
        have hcond : ∀ s : Int, (6 * s + off n = -(6 * (r - d) + off n)) ↔ s = t := by
          intro s; dsimp only [t]; unfold off; split_ifs <;> omega
        simp_rw [hcond]
        by_cases hm : t ∈ I
        · rw [Finset.sum_ite_eq' I t, if_pos hm, ha_refl (r - d)]
        · rw [Finset.sum_ite_eq' I t, if_neg hm]
          rw [← ha_refl (r - d)]
          have hgt : (n : Int) < |t| := by
            rw [Finset.mem_Icc] at hm
            rcases le_or_gt 0 t with h0 | h0
            · rw [abs_of_nonneg h0]; omega
            · rw [abs_of_neg h0]; omega
          rw [aSeq_eq_zero_of_gt hgt]; simp
      rw [hmid, ← hsum_minus]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      by_cases hm : r - (d : Int) ∈ I
      · rw [Finset.sum_ite_eq' I (r - (d : Int)), if_pos hm]
      · rw [Finset.sum_ite_eq' I (r - (d : Int)), if_neg hm]
        rw [Finset.mem_Icc] at hm
        have hgt : (n : Int) < |r - d| := by
          rcases le_or_gt 0 (r - d) with h0 | h0
          · rw [abs_of_nonneg h0]; omega
          · rw [abs_of_neg h0]; omega
        rw [aSeq_eq_zero_of_gt hgt]; simp
    rw [hsum_neg1, hsum_neg2, hsum_plus, hsum_minus]
    ring
  · intro r _
    exact intervalIntegrable_sum_aux _ _ _ _
      (fun s _ => ((((hint_cos _).add (hint_cos _)).add (hint_cos _)).add (hint_cos _)).const_mul _ |>.const_mul _)

lemma Pn_shift_pi_div_three (n : Nat) (θ : ℝ) :
    Pn n (θ + Real.pi / 3) = (if n % 2 = 1 then (1 : ℝ) else -1) * Pn n θ := by
  unfold Pn
  have hterm : ∀ j : Nat,
      (if n % 2 = 1 then (1 : ℝ) else (-1 : ℝ) ^ j) *
        Phi (3 * n) (θ + Real.pi / 3 + (j : ℝ) * (Real.pi / 3)) =
      (if n % 2 = 1 then (1 : ℝ) else -1) *
        ((if n % 2 = 1 then (1 : ℝ) else (-1 : ℝ) ^ (j + 1)) *
          Phi (3 * n) (θ + ((j + 1 : Nat) : ℝ) * (Real.pi / 3))) := by
    intro j
    have harg : θ + Real.pi / 3 + (j : ℝ) * (Real.pi / 3) = θ + ((j + 1 : Nat) : ℝ) * (Real.pi / 3) := by
      push_cast; ring
    rw [harg]
    split_ifs <;> [ring; (rw [pow_succ]; ring)]
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  have hcyc : (∑ j ∈ Finset.range 6,
      (if n % 2 = 1 then (1 : ℝ) else (-1 : ℝ) ^ (j + 1)) *
        Phi (3 * n) (θ + ((j + 1 : Nat) : ℝ) * (Real.pi / 3))) =
      ∑ j ∈ Finset.range 6,
        (if n % 2 = 1 then (1 : ℝ) else (-1 : ℝ) ^ j) *
          Phi (3 * n) (θ + (j : ℝ) * (Real.pi / 3)) := by
    have h6 : (if n % 2 = 1 then (1 : ℝ) else (-1 : ℝ) ^ 6) *
        Phi (3 * n) (θ + (6 : ℝ) * (Real.pi / 3)) =
        (if n % 2 = 1 then (1 : ℝ) else (-1 : ℝ) ^ 0) *
          Phi (3 * n) (θ + (0 : ℝ) * (Real.pi / 3)) := by
      have harg : θ + (6 : ℝ) * (Real.pi / 3) = θ + 2 * Real.pi := by ring
      have hphi : Phi (3 * n) (θ + 2 * Real.pi) = Phi (3 * n) θ := by
        simp [Phi, Real.cos_add_two_pi]
      rw [harg, hphi]
      split_ifs <;> norm_num
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat, zero_add] at h6 ⊢
    linarith
  rw [hcyc]
  ring

lemma Pn_sq_cos_periodic (n d : Nat) (θ : ℝ) :
    (Pn n (θ + Real.pi / 3)) ^ 2 * Real.cos ((6 * d : ℝ) * (θ + Real.pi / 3)) =
      (Pn n θ) ^ 2 * Real.cos ((6 * d : ℝ) * θ) := by
  rw [Pn_shift_pi_div_three]
  have h1 : (if n % 2 = 1 then (1 : ℝ) else -1) ^ 2 = 1 := by split_ifs <;> norm_num
  have harg : (6 * d : ℝ) * (θ + Real.pi / 3) = (6 * d : ℝ) * θ + (d : ℝ) * (2 * Real.pi) := by ring
  rw [mul_pow, h1, one_mul, harg, Real.cos_add_nat_mul_two_pi]

lemma conv_eq_integral_arc (n d : Nat) :
    (conv n d : ℝ) = (3 / Real.pi) *
      ∫ θ in (-Real.pi / 6)..(Real.pi / 6), (Pn n θ) ^ 2 * Real.cos ((6 * d : ℝ) * θ) := by
  rw [conv_eq_integral_full]
  let g : ℝ → ℝ := fun θ => (Pn n θ) ^ 2 * Real.cos ((6 * d : ℝ) * θ)
  have hcont : Continuous g := by
    dsimp only [g, Pn, Phi]
    fun_prop
  have hint : ∀ a b : ℝ, IntervalIntegrable g volume a b :=
    fun a b => hcont.intervalIntegrable a b
  have hper : ∀ θ, g (θ + Real.pi / 3) = g θ := Pn_sq_cos_periodic n d
  have hper_k : ∀ k : Nat, ∀ θ, g (θ + (k : ℝ) * (Real.pi / 3)) = g θ := by
    intro k
    induction k with
    | zero => intro θ; simp
    | succ k ih =>
      intro θ
      have : θ + ((k + 1 : Nat) : ℝ) * (Real.pi / 3) = (θ + (k : ℝ) * (Real.pi / 3)) + Real.pi / 3 := by
        push_cast; ring
      rw [this, hper, ih]
  have hper_2pi : ∀ θ, g (θ + -(2 * Real.pi)) = g θ := by
    intro θ
    have h6 := hper_k 6 (θ + -(2 * Real.pi))
    have heq : θ + -(2 * Real.pi) + ((6 : Nat) : ℝ) * (Real.pi / 3) = θ := by push_cast; ring
    rw [heq] at h6
    exact h6.symm
  have hshift_full : ∫ θ in (-Real.pi)..Real.pi, g θ =
      ∫ θ in (-Real.pi / 6)..(-Real.pi / 6 + 2 * Real.pi), g θ := by
    have h1 := (intervalIntegral.integral_add_adjacent_intervals
      (hint (-Real.pi) (-Real.pi / 6)) (hint (-Real.pi / 6) Real.pi)).symm
    have h2 := (intervalIntegral.integral_add_adjacent_intervals
      (hint (-Real.pi / 6) Real.pi) (hint Real.pi (-Real.pi / 6 + 2 * Real.pi))).symm
    have htail : ∫ θ in (-Real.pi)..(-Real.pi / 6), g θ =
        ∫ θ in Real.pi..(-Real.pi / 6 + 2 * Real.pi), g θ := by
      have hcomp := intervalIntegral.integral_comp_add_right g (-(2 * Real.pi))
        (a := Real.pi) (b := -Real.pi / 6 + 2 * Real.pi)
      have ha : Real.pi + -(2 * Real.pi) = -Real.pi := by ring
      have hb : -Real.pi / 6 + 2 * Real.pi + -(2 * Real.pi) = -Real.pi / 6 := by ring
      rw [ha, hb] at hcomp
      rw [← hcomp]
      exact intervalIntegral.integral_congr (fun θ _ => hper_2pi θ)
    linarith
  have hblocks : ∀ k : Nat,
      ∫ θ in (-Real.pi / 6)..(-Real.pi / 6 + (k : ℝ) * (Real.pi / 3)), g θ =
        (k : ℝ) * ∫ θ in (-Real.pi / 6)..(Real.pi / 6), g θ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hsplit := (intervalIntegral.integral_add_adjacent_intervals
        (hint (-Real.pi / 6) (-Real.pi / 6 + (k : ℝ) * (Real.pi / 3)))
        (hint (-Real.pi / 6 + (k : ℝ) * (Real.pi / 3))
          (-Real.pi / 6 + ((k + 1 : Nat) : ℝ) * (Real.pi / 3)))).symm
      have hpiece : ∫ θ in (-Real.pi / 6 + (k : ℝ) * (Real.pi / 3))..
          (-Real.pi / 6 + ((k + 1 : Nat) : ℝ) * (Real.pi / 3)), g θ =
          ∫ θ in (-Real.pi / 6)..(Real.pi / 6), g θ := by
        have hcomp := intervalIntegral.integral_comp_add_right g ((k : ℝ) * (Real.pi / 3))
          (a := -Real.pi / 6) (b := Real.pi / 6)
        have hb : Real.pi / 6 + (k : ℝ) * (Real.pi / 3) =
            -Real.pi / 6 + ((k + 1 : Nat) : ℝ) * (Real.pi / 3) := by push_cast; ring
        rw [hb] at hcomp
        rw [← hcomp]
        exact intervalIntegral.integral_congr (fun θ _ => hper_k k θ)
      rw [hsplit, ih, hpiece]
      push_cast; ring
  have h6 := hblocks 6
  have h6eq : -Real.pi / 6 + ((6 : Nat) : ℝ) * (Real.pi / 3) = -Real.pi / 6 + 2 * Real.pi := by push_cast; ring
  rw [h6eq] at h6
  show (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, g θ =
    (3 / Real.pi) * ∫ θ in (-Real.pi / 6)..(Real.pi / 6), g θ
  rw [hshift_full, h6]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  ring

-- Elementary trig bounds via MonotoneOn
lemma one_sub_sq_div_two_le_cos (x : ℝ) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  have hnonneg : ∀ y : ℝ, 0 ≤ y → 1 - y ^ 2 / 2 ≤ Real.cos y := by
    intro y hy
    let F : ℝ → ℝ := fun t => Real.cos t - (1 - t ^ 2 / 2)
    have hmono : MonotoneOn F (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (Real.continuous_cos.sub (continuous_const.sub ((continuous_pow 2).div_const 2))).continuousOn
      · exact ((Real.differentiable_cos.sub
          (differentiable_const _ |>.sub ((differentiable_pow 2).div_const 2))).differentiableOn)
      · intro t ht
        have hdt : HasDerivAt F (-Real.sin t + t) t := by
          have h1 := Real.hasDerivAt_cos t
          have h2 : HasDerivAt (fun s : ℝ => 1 - s ^ 2 / 2) (-t) t := by
            have := ((hasDerivAt_pow 2 t).div_const 2).const_sub 1
            convert this using 1; ring
          convert h1.sub h2 using 1; ring
        rw [hdt.deriv]
        have htle : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
        linarith [Real.sin_le htle]
    have h0 : F 0 ≤ F y := hmono (Set.mem_Ici.mpr le_rfl) hy hy
    dsimp only [F] at h0
    simp only [Real.cos_zero, sq, mul_zero, zero_div, sub_zero, sub_self] at h0
    linarith
  rcases le_or_gt 0 x with hx | hx
  · exact hnonneg x hx
  · have := hnonneg (-x) (by linarith)
    rw [Real.cos_neg, neg_sq] at this
    exact this

lemma sub_cube_div_six_le_sin {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  let F : ℝ → ℝ := fun t => Real.sin t - (t - t ^ 3 / 6)
  have hmono : MonotoneOn F (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (Real.continuous_sin.sub (continuous_id.sub ((continuous_pow 3).div_const 6))).continuousOn
    · exact ((Real.differentiable_sin.sub
        (differentiable_id.sub ((differentiable_pow 3).div_const 6))).differentiableOn)
    · intro t _
      have hdt : HasDerivAt F (Real.cos t - (1 - t ^ 2 / 2)) t := by
        have h1 := Real.hasDerivAt_sin t
        have h2 : HasDerivAt (fun s : ℝ => s - s ^ 3 / 6) (1 - t ^ 2 / 2) t := by
          have := (hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6)
          convert this using 1
          ring
        exact h1.sub h2
      rw [hdt.deriv]
      linarith [one_sub_sq_div_two_le_cos t]
  have h0 : F 0 ≤ F x := hmono (Set.mem_Ici.mpr le_rfl) hx hx
  dsimp only [F] at h0
  simp only [Real.sin_zero, zero_pow (by decide : 3 ≠ 0), zero_div, sub_self] at h0
  linarith

lemma abs_sub_sin_le (u : ℝ) : |u - Real.sin u| ≤ |u| ^ 3 / 6 := by
  rcases le_or_gt 0 u with hu | hu
  · rw [abs_of_nonneg hu, abs_of_nonneg (by linarith [Real.sin_le hu])]
    linarith [sub_cube_div_six_le_sin hu]
  · have h1 := Real.sin_le (show 0 ≤ -u by linarith)
    have h2 := sub_cube_div_six_le_sin (show 0 ≤ -u by linarith)
    rw [Real.sin_neg] at h1 h2
    rw [abs_of_neg hu, abs_of_nonpos (by linarith)]
    have : (-u) ^ 3 = -(u ^ 3) := by ring
    linarith

lemma abs_one_sub_cos_sub_sq_le (u : ℝ) : |(1 - Real.cos u) - u ^ 2 / 2| ≤ u ^ 4 / 24 := by
  have hid : (1 - Real.cos u) - u ^ 2 / 2 =
      2 * (Real.sin (u / 2) - u / 2) * (Real.sin (u / 2) + u / 2) := by
    have hcos : Real.cos u = 1 - 2 * Real.sin (u / 2) ^ 2 := by
      have := Real.cos_two_mul (u / 2)
      have hsc := Real.sin_sq_add_cos_sq (u / 2)
      have h2 : 2 * (u / 2) = u := by ring
      rw [h2] at this
      linarith
    rw [hcos]; ring
  rw [hid, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have h1 : |Real.sin (u / 2) - u / 2| ≤ |u / 2| ^ 3 / 6 := by
    rw [abs_sub_comm]; exact abs_sub_sin_le (u / 2)
  have h2 : |Real.sin (u / 2) + u / 2| ≤ 2 * |u / 2| := by
    have hsin : |Real.sin (u / 2)| ≤ |u / 2| := Real.abs_sin_le_abs
    linarith [abs_add_le (Real.sin (u / 2)) (u / 2)]
  have h3 : 2 * |Real.sin (u / 2) - u / 2| * |Real.sin (u / 2) + u / 2| ≤
      2 * (|u / 2| ^ 3 / 6) * (2 * |u / 2|) := by
    have hm := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    linarith
  have h4 : 2 * (|u / 2| ^ 3 / 6) * (2 * |u / 2|) = u ^ 4 / 24 := by
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have : |u| ^ 4 = u ^ 4 := by
      have : |u| ^ 2 = u ^ 2 := sq_abs u
      calc |u| ^ 4 = (|u| ^ 2) ^ 2 := by ring
        _ = (u ^ 2) ^ 2 := by rw [this]
        _ = u ^ 4 := by ring
    calc 2 * ((|u| / 2) ^ 3 / 6) * (2 * (|u| / 2)) = |u| ^ 4 / 24 := by ring
      _ = u ^ 4 / 24 := by rw [this]
  linarith

noncomputable def W (n : Nat) (θ : ℝ) : ℝ := (1 + 2 * Real.cos θ) ^ (6 * n)

noncomputable def H (θ : ℝ) : ℝ := θ * Real.sin θ / (1 + 2 * Real.cos θ)

lemma sqrt_three_bounds : (17 / 10 : ℝ) ≤ Real.sqrt 3 ∧ Real.sqrt 3 ≤ 9 / 5 := by
  constructor
  · exact Real.le_sqrt_of_sq_le (by norm_num)
  · exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩

lemma cos_ge_on_arc {θ : ℝ} (hlo : -Real.pi / 6 ≤ θ) (hhi : θ ≤ Real.pi / 6) :
    Real.sqrt 3 / 2 ≤ Real.cos θ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have habs_le : |θ| ≤ Real.pi / 6 := abs_le.mpr ⟨by linarith, hhi⟩
  have hmem1 : |θ| ∈ Set.Icc 0 Real.pi := ⟨abs_nonneg θ, by linarith⟩
  have hmem2 : Real.pi / 6 ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith⟩
  have hanti := Real.strictAntiOn_cos.antitoneOn hmem1 hmem2 habs_le
  rw [Real.cos_abs, Real.cos_pi_div_six] at hanti
  exact hanti

lemma one_add_two_cos_ge_two_on_arc {θ : ℝ} (hlo : -Real.pi / 6 ≤ θ) (hhi : θ ≤ Real.pi / 6) :
    (2 : ℝ) ≤ 1 + 2 * Real.cos θ := by
  have hc := cos_ge_on_arc hlo hhi
  have hs := sqrt_three_bounds.1
  linarith

lemma abs_one_add_two_cos_le_of_mem {φ : ℝ} (hlo : Real.pi / 6 ≤ φ) (hhi : φ ≤ 11 * Real.pi / 6) :
    |1 + 2 * Real.cos φ| ≤ 14 / 5 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcos_le : Real.cos φ ≤ Real.sqrt 3 / 2 := by
    rcases le_or_gt φ Real.pi with hle | hgt
    · have hanti := Real.strictAntiOn_cos.antitoneOn
        ⟨by linarith, by linarith⟩ ⟨by linarith, hle⟩ hlo
      rwa [Real.cos_pi_div_six] at hanti
    · have hanti := Real.strictAntiOn_cos.antitoneOn
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (show Real.pi / 6 ≤ 2 * Real.pi - φ by linarith)
      rw [Real.cos_two_pi_sub, Real.cos_pi_div_six] at hanti
      exact hanti
  have hneg := Real.neg_one_le_cos φ
  have hs := sqrt_three_bounds.2
  rw [abs_le]
  constructor <;> linarith

lemma Pn_sq_sub_W_bound (n : Nat) {θ : ℝ} (hlo : -Real.pi / 6 ≤ θ) (hhi : θ ≤ Real.pi / 6) :
    |(Pn n θ) ^ 2 - (1 / 36 : ℝ) * W n θ| ≤ 2 * (42 / 5 : ℝ) ^ (3 * n) := by
  let rem : ℝ := (1 / 6 : ℝ) * ∑ j ∈ (Finset.range 6).erase 0,
    (if n % 2 = 1 then (1 : ℝ) else (-1 : ℝ) ^ j) *
      Phi (3 * n) (θ + (j : ℝ) * (Real.pi / 3))
  have hPn_split : Pn n θ = (1 / 6 : ℝ) * Phi (3 * n) θ + rem := by
    unfold Pn
    dsimp only [rem]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by decide : 0 < 6))]
    have h0 : (if n % 2 = 1 then (1 : ℝ) else (-1 : ℝ) ^ 0) *
        Phi (3 * n) (θ + ((0 : Nat) : ℝ) * (Real.pi / 3)) = Phi (3 * n) θ := by
      simp
    rw [h0]
    ring
  have hrem_abs : |rem| ≤ (14 / 5 : ℝ) ^ (3 * n) := by
    dsimp only [rem]
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 6)]
    have hsum_le : |∑ j ∈ (Finset.range 6).erase 0,
        (if n % 2 = 1 then (1 : ℝ) else (-1 : ℝ) ^ j) *
          Phi (3 * n) (θ + (j : ℝ) * (Real.pi / 3))| ≤
        ∑ j ∈ (Finset.range 6).erase 0,
          |(if n % 2 = 1 then (1 : ℝ) else (-1 : ℝ) ^ j) *
            Phi (3 * n) (θ + (j : ℝ) * (Real.pi / 3))| := Finset.abs_sum_le_sum_abs _ _
    have hterm_le : ∀ j ∈ (Finset.range 6).erase 0,
        |(if n % 2 = 1 then (1 : ℝ) else (-1 : ℝ) ^ j) *
          Phi (3 * n) (θ + (j : ℝ) * (Real.pi / 3))| ≤ (14 / 5 : ℝ) ^ (3 * n) := by
      intro j hj
      rw [Finset.mem_erase, Finset.mem_range] at hj
      have hj1 : 1 ≤ j := by omega
      have hj5 : j ≤ 5 := by omega
      have hsign : |(if n % 2 = 1 then (1 : ℝ) else (-1 : ℝ) ^ j)| = 1 := by
        split_ifs
        · norm_num
        · rw [abs_pow]; norm_num
      rw [abs_mul, hsign, one_mul]
      unfold Phi
      rw [abs_pow]
      have hpi : 0 < Real.pi := Real.pi_pos
      have hj1R : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
      have hj5R : (j : ℝ) ≤ 5 := by exact_mod_cast hj5
      have harg_lo : Real.pi / 6 ≤ θ + (j : ℝ) * (Real.pi / 3) := by nlinarith
      have harg_hi : θ + (j : ℝ) * (Real.pi / 3) ≤ 11 * Real.pi / 6 := by nlinarith
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_one_add_two_cos_le_of_mem harg_lo harg_hi) (3 * n)
    have hsum_bound : ∑ j ∈ (Finset.range 6).erase 0,
        |(if n % 2 = 1 then (1 : ℝ) else (-1 : ℝ) ^ j) *
          Phi (3 * n) (θ + (j : ℝ) * (Real.pi / 3))| ≤
        ∑ _j ∈ (Finset.range 6).erase 0, (14 / 5 : ℝ) ^ (3 * n) :=
      Finset.sum_le_sum hterm_le
    have hcard : ((Finset.range 6).erase 0).card = 5 := by decide
    rw [Finset.sum_const, hcard, nsmul_eq_mul] at hsum_bound
    have hpow_nn : (0 : ℝ) ≤ (14 / 5 : ℝ) ^ (3 * n) := by positivity
    linarith
  have hPhi_abs : |Phi (3 * n) θ| ≤ (3 : ℝ) ^ (3 * n) := by
    unfold Phi
    rw [abs_pow]
    have h1 : |1 + 2 * Real.cos θ| ≤ 3 := by
      have hc1 := Real.cos_le_one θ
      have hc2 := Real.neg_one_le_cos θ
      rw [abs_le]; constructor <;> linarith
    exact pow_le_pow_left₀ (abs_nonneg _) h1 (3 * n)
  have hW_eq : (Phi (3 * n) θ) ^ 2 = W n θ := by
    unfold Phi W
    rw [← pow_mul]
    congr 1; omega
  have hdiff : (Pn n θ) ^ 2 - (1 / 36 : ℝ) * W n θ =
      (1 / 3 : ℝ) * Phi (3 * n) θ * rem + rem ^ 2 := by
    rw [hPn_split, ← hW_eq]; ring
  rw [hdiff]
  have htri := abs_add_le ((1 / 3 : ℝ) * Phi (3 * n) θ * rem) (rem ^ 2)
  have h1 : |(1 / 3 : ℝ) * Phi (3 * n) θ * rem| ≤ (1 / 3 : ℝ) * (42 / 5 : ℝ) ^ (3 * n) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    have hm : |Phi (3 * n) θ| * |rem| ≤ (3 : ℝ) ^ (3 * n) * (14 / 5 : ℝ) ^ (3 * n) :=
      mul_le_mul hPhi_abs hrem_abs (abs_nonneg _) (by positivity)
    rw [← mul_pow] at hm
    have hmul_eq : (3 : ℝ) * (14 / 5 : ℝ) = 42 / 5 := by norm_num
    rw [hmul_eq] at hm
    linarith
  have h2 : |rem ^ 2| ≤ (42 / 5 : ℝ) ^ (3 * n) := by
    rw [abs_pow]
    calc |rem| ^ 2 ≤ ((14 / 5 : ℝ) ^ (3 * n)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hrem_abs 2
      _ = ((14 / 5 : ℝ) ^ 2) ^ (3 * n) := by rw [← pow_mul, mul_comm, pow_mul]
      _ ≤ (42 / 5 : ℝ) ^ (3 * n) := pow_le_pow_left₀ (by positivity) (by norm_num) (3 * n)
  have hnn : (0 : ℝ) ≤ (42 / 5 : ℝ) ^ (3 * n) := by positivity
  linarith

lemma W_nonneg (n : Nat) (θ : ℝ) : 0 ≤ W n θ := by
  unfold W
  have h6 : 6 * n = 2 * (3 * n) := by omega
  rw [h6, pow_mul]
  exact pow_nonneg (sq_nonneg _) _

lemma W_endpoint_le (n : Nat) : W n (Real.pi / 6) ≤ (42 / 5 : ℝ) ^ (3 * n) := by
  unfold W
  have h6 : 6 * n = 2 * (3 * n) := by omega
  rw [h6, pow_mul]
  have hbase : (1 + 2 * Real.cos (Real.pi / 6)) ^ 2 ≤ 42 / 5 := by
    rw [Real.cos_pi_div_six]
    have hs1 := sqrt_three_bounds.1
    have hs2 := sqrt_three_bounds.2
    have hval : 1 + 2 * (Real.sqrt 3 / 2) = 1 + Real.sqrt 3 := by ring
    rw [hval]
    nlinarith
  exact pow_le_pow_left₀ (sq_nonneg _) hbase (3 * n)

lemma W_integral_lower_bound (n : Nat) :
    (1 / 5 : ℝ) * (894 / 100 : ℝ) ^ (3 * n) ≤
      ∫ θ in (-Real.pi / 6)..(Real.pi / 6), W n θ := by
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hcont : Continuous (W n) := by unfold W; fun_prop
  have h1 : ∫ θ in (-Real.pi / 6)..(Real.pi / 6), W n θ =
      (∫ θ in (-Real.pi / 6)..(-1 / 10 : ℝ), W n θ) +
      (∫ θ in (-1 / 10 : ℝ)..(1 / 10 : ℝ), W n θ) +
      (∫ θ in (1 / 10 : ℝ)..(Real.pi / 6), W n θ) := by
    have ha := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-Real.pi / 6) (-1 / 10) (μ := volume))
      (hcont.intervalIntegrable (-1 / 10) (1 / 10) (μ := volume))
    have hb := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-Real.pi / 6) (1 / 10) (μ := volume))
      (hcont.intervalIntegrable (1 / 10) (Real.pi / 6) (μ := volume))
    linarith
  have hleft : 0 ≤ ∫ θ in (-Real.pi / 6)..(-1 / 10 : ℝ), W n θ :=
    intervalIntegral.integral_nonneg (by linarith) (fun θ _ => W_nonneg n θ)
  have hright : 0 ≤ ∫ θ in (1 / 10 : ℝ)..(Real.pi / 6), W n θ :=
    intervalIntegral.integral_nonneg (by linarith) (fun θ _ => W_nonneg n θ)
  have hmid : (1 / 5 : ℝ) * (894 / 100 : ℝ) ^ (3 * n) ≤
      ∫ θ in (-1 / 10 : ℝ)..(1 / 10 : ℝ), W n θ := by
    have hconst : ∫ _θ in (-1 / 10 : ℝ)..(1 / 10 : ℝ), (894 / 100 : ℝ) ^ (3 * n) =
        (1 / 5 : ℝ) * (894 / 100 : ℝ) ^ (3 * n) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [← hconst]
    refine intervalIntegral.integral_mono_on (by norm_num) (continuous_const.intervalIntegrable _ _)
      (hcont.intervalIntegrable _ _) (fun θ hθ => ?_)
    have hlo : (-1 / 10 : ℝ) ≤ θ := hθ.1
    have hhi : θ ≤ (1 / 10 : ℝ) := hθ.2
    have hcos := one_sub_sq_div_two_le_cos θ
    have hsq : θ ^ 2 ≤ 1 / 100 := by nlinarith
    have hbase1 : (299 / 100 : ℝ) ≤ 1 + 2 * Real.cos θ := by linarith
    have hbase2 : (894 / 100 : ℝ) ≤ (1 + 2 * Real.cos θ) ^ 2 := by nlinarith
    unfold W
    have hW6 : (1 + 2 * Real.cos θ) ^ (6 * n) = ((1 + 2 * Real.cos θ) ^ 2) ^ (3 * n) := by
      rw [← pow_mul]; congr 1; omega
    rw [hW6]
    exact pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 894 / 100) hbase2 (3 * n)
  linarith

lemma hasDerivAt_W (n : Nat) (hn : 1 ≤ n) {θ : ℝ} (hlo : -Real.pi / 6 ≤ θ) (hhi : θ ≤ Real.pi / 6) :
    HasDerivAt (W n) (-(12 * (n : ℝ)) * (Real.sin θ / (1 + 2 * Real.cos θ)) * W n θ) θ := by
  have hpos : (2 : ℝ) ≤ 1 + 2 * Real.cos θ := one_add_two_cos_ge_two_on_arc hlo hhi
  have hne : 1 + 2 * Real.cos θ ≠ 0 := by linarith
  have hinner : HasDerivAt (fun t : ℝ => 1 + 2 * Real.cos t) (-(2 * Real.sin θ)) θ := by
    have := ((Real.hasDerivAt_cos θ).const_mul 2).const_add 1
    convert this using 1; ring
  have hpow := hinner.pow (6 * n)
  have hW_split : W n θ = (1 + 2 * Real.cos θ) ^ (6 * n - 1) * (1 + 2 * Real.cos θ) := by
    unfold W
    have h6 : 6 * n = (6 * n - 1) + 1 := by omega
    conv_lhs => rw [h6, pow_succ]
  have hpow' : HasDerivAt (W n) (((6 * n : Nat) : ℝ) * (1 + 2 * Real.cos θ) ^ (6 * n - 1) * -(2 * Real.sin θ)) θ := hpow
  convert hpow' using 1
  rw [hW_split]
  push_cast
  field_simp [hne]
  ring

lemma H_lower_bound {θ : ℝ} (hlo : -Real.pi / 6 ≤ θ) (hhi : θ ≤ Real.pi / 6) :
    (5 / 18 : ℝ) * θ ^ 2 ≤ H θ := by
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hden_pos : 0 < 1 + 2 * Real.cos θ := by linarith [one_add_two_cos_ge_two_on_arc hlo hhi]
  have hden_le : 1 + 2 * Real.cos θ ≤ 3 := by linarith [Real.cos_le_one θ]
  have htsin : (5 / 6 : ℝ) * θ ^ 2 ≤ θ * Real.sin θ := by
    have hsq : θ ^ 2 ≤ 4 / 9 := by nlinarith
    rcases le_or_gt 0 θ with h0 | h0
    · have hs := sub_cube_div_six_le_sin h0
      nlinarith
    · have hs := sub_cube_div_six_le_sin (show 0 ≤ -θ by linarith)
      rw [Real.sin_neg] at hs
      nlinarith
  unfold H
  rw [le_div_iff₀ hden_pos]
  nlinarith

lemma H_approx_bound {θ : ℝ} (hlo : -Real.pi / 6 ≤ θ) (hhi : θ ≤ Real.pi / 6) :
    |H θ - θ ^ 2 / 3| ≤ θ ^ 4 / 4 := by
  have hden : (2 : ℝ) ≤ 1 + 2 * Real.cos θ := one_add_two_cos_ge_two_on_arc hlo hhi
  have hne : 1 + 2 * Real.cos θ ≠ 0 := by linarith
  have hdiff : H θ - θ ^ 2 / 3 =
      (3 * θ * (Real.sin θ - θ) + 2 * θ ^ 2 * (1 - Real.cos θ)) / (3 * (1 + 2 * Real.cos θ)) := by
    unfold H
    field_simp [hne]
    ring
  rw [hdiff, abs_div, abs_of_nonneg (by linarith : 0 ≤ 3 * (1 + 2 * Real.cos θ))]
  rw [div_le_iff₀ (by linarith : 0 < 3 * (1 + 2 * Real.cos θ))]
  have hsin : |Real.sin θ - θ| ≤ |θ| ^ 3 / 6 := by
    rw [abs_sub_comm]; exact abs_sub_sin_le θ
  have h1 : |3 * θ * (Real.sin θ - θ)| ≤ (1 / 2 : ℝ) * θ ^ 4 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
    have h4 : |θ| * |θ| ^ 3 = θ ^ 4 := by
      have : |θ| ^ 2 = θ ^ 2 := sq_abs θ
      calc |θ| * |θ| ^ 3 = (|θ| ^ 2) ^ 2 := by ring
        _ = (θ ^ 2) ^ 2 := by rw [this]
        _ = θ ^ 4 := by ring
    nlinarith [abs_nonneg θ]
  have h2 : |2 * θ ^ 2 * (1 - Real.cos θ)| ≤ θ ^ 4 := by
    have hc1 : 0 ≤ 1 - Real.cos θ := by linarith [Real.cos_le_one θ]
    have hc2 : 1 - Real.cos θ ≤ θ ^ 2 / 2 := by linarith [one_sub_sq_div_two_le_cos θ]
    rw [abs_of_nonneg (by positivity)]
    nlinarith [sq_nonneg θ]
  have htri := abs_add_le (3 * θ * (Real.sin θ - θ)) (2 * θ ^ 2 * (1 - Real.cos θ))
  nlinarith [pow_nonneg (sq_nonneg θ) 2]

lemma integrand_approx_bound (d : Nat) {θ : ℝ} (hlo : -Real.pi / 6 ≤ θ) (hhi : θ ≤ Real.pi / 6) :
    |(1 - Real.cos ((6 * d : ℝ) * θ)) - 54 * (d : ℝ) ^ 2 * H θ| ≤
      (54 * (d : ℝ) ^ 4 + 14 * (d : ℝ) ^ 2) * θ ^ 4 := by
  have h1 := abs_one_sub_cos_sub_sq_le ((6 * d : ℝ) * θ)
  have h1a : ((6 * d : ℝ) * θ) ^ 2 / 2 = 18 * (d : ℝ) ^ 2 * θ ^ 2 := by ring
  have h1b : ((6 * d : ℝ) * θ) ^ 4 / 24 = 54 * (d : ℝ) ^ 4 * θ ^ 4 := by ring
  rw [h1a, h1b] at h1
  have h2 := H_approx_bound hlo hhi
  have hsplit : (1 - Real.cos ((6 * d : ℝ) * θ)) - 54 * (d : ℝ) ^ 2 * H θ =
      ((1 - Real.cos ((6 * d : ℝ) * θ)) - 18 * (d : ℝ) ^ 2 * θ ^ 2) +
      (-(54 * (d : ℝ) ^ 2)) * (H θ - θ ^ 2 / 3) := by ring
  rw [hsplit]
  have htri := abs_add_le ((1 - Real.cos ((6 * d : ℝ) * θ)) - 18 * (d : ℝ) ^ 2 * θ ^ 2)
    ((-(54 * (d : ℝ) ^ 2)) * (H θ - θ ^ 2 / 3))
  rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 54 * (d : ℝ) ^ 2)] at htri
  have h3 : 54 * (d : ℝ) ^ 2 * |H θ - θ ^ 2 / 3| ≤ 54 * (d : ℝ) ^ 2 * (θ ^ 4 / 4) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have h4 : 0 ≤ (d : ℝ) ^ 2 * θ ^ 4 := by positivity
  linarith

lemma contOn_H : ContinuousOn H (Set.Icc (-Real.pi / 6) (Real.pi / 6)) := by
  unfold H
  refine ContinuousOn.div ?_ ?_ ?_
  · exact (continuous_id.mul Real.continuous_sin).continuousOn
  · exact (continuous_const.add (continuous_const.mul Real.continuous_cos)).continuousOn
  · intro θ hθ
    exact ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (one_add_two_cos_ge_two_on_arc hθ.1 hθ.2))

lemma ibp1 (n : Nat) (hn : 1 ≤ n) :
    12 * (n : ℝ) * ∫ θ in (-Real.pi / 6)..(Real.pi / 6), H θ * W n θ =
      (∫ θ in (-Real.pi / 6)..(Real.pi / 6), W n θ) -
        (Real.pi / 3) * W n (Real.pi / 6) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have huIcc : Set.uIcc (-Real.pi / 6) (Real.pi / 6) = Set.Icc (-Real.pi / 6) (Real.pi / 6) :=
    Set.uIcc_of_le (by linarith)
  have hderiv : ∀ θ ∈ Set.uIcc (-Real.pi / 6) (Real.pi / 6),
      HasDerivAt (fun t => t * W n t) (W n θ - 12 * (n : ℝ) * (H θ * W n θ)) θ := by
    intro θ hθ
    rw [huIcc] at hθ
    have hd := (hasDerivAt_id' θ).mul (hasDerivAt_W n hn hθ.1 hθ.2)
    convert hd using 1
    unfold H
    ring
  have hcontW : Continuous (W n) := by unfold W; fun_prop
  have hint1 : IntervalIntegrable (W n) volume (-Real.pi / 6) (Real.pi / 6) :=
    hcontW.intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun θ => H θ * W n θ) volume (-Real.pi / 6) (Real.pi / 6) := by
    apply ContinuousOn.intervalIntegrable
    rw [huIcc]
    exact contOn_H.mul hcontW.continuousOn
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.sub (hint2.const_mul _))
  rw [intervalIntegral.integral_sub hint1 (hint2.const_mul _), intervalIntegral.integral_const_mul] at hftc
  have heven : W n (-Real.pi / 6) = W n (Real.pi / 6) := by
    unfold W
    have : -Real.pi / 6 = -(Real.pi / 6) := by ring
    rw [this, Real.cos_neg]
  rw [heven] at hftc
  linarith

lemma second_moment_bound (n : Nat) (hn : 1 ≤ n) :
    ∫ θ in (-Real.pi / 6)..(Real.pi / 6), θ ^ 2 * W n θ ≤
      (3 / (10 * (n : ℝ))) * ∫ θ in (-Real.pi / 6)..(Real.pi / 6), W n θ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hcontW : Continuous (W n) := by unfold W; fun_prop
  have huIcc : Set.uIcc (-Real.pi / 6) (Real.pi / 6) = Set.Icc (-Real.pi / 6) (Real.pi / 6) :=
    Set.uIcc_of_le (by linarith)
  have hmono : ∫ θ in (-Real.pi / 6)..(Real.pi / 6), ((5 / 18 : ℝ) * θ ^ 2) * W n θ ≤
      ∫ θ in (-Real.pi / 6)..(Real.pi / 6), H θ * W n θ := by
    refine intervalIntegral.integral_mono_on (by linarith) ?_ ?_ (fun θ hθ => ?_)
    · exact ((continuous_const.mul (continuous_pow 2)).mul hcontW).intervalIntegrable _ _
    · apply ContinuousOn.intervalIntegrable; rw [huIcc]; exact contOn_H.mul hcontW.continuousOn
    · exact mul_le_mul_of_nonneg_right (H_lower_bound hθ.1 hθ.2) (W_nonneg n θ)
  have hpull : ∫ θ in (-Real.pi / 6)..(Real.pi / 6), ((5 / 18 : ℝ) * θ ^ 2) * W n θ =
      (5 / 18 : ℝ) * ∫ θ in (-Real.pi / 6)..(Real.pi / 6), θ ^ 2 * W n θ := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr (fun θ _ => by ring)
  rw [hpull] at hmono
  have h1 := ibp1 n hn
  have hW_nn : 0 ≤ (Real.pi / 3) * W n (Real.pi / 6) := mul_nonneg (by linarith) (W_nonneg n _)
  have h10 : 12 * (n : ℝ) * ((5 / 18 : ℝ) * ∫ θ in (-Real.pi / 6)..(Real.pi / 6), θ ^ 2 * W n θ) ≤
      ∫ θ in (-Real.pi / 6)..(Real.pi / 6), W n θ := by
    have : 12 * (n : ℝ) * ((5 / 18 : ℝ) * ∫ θ in (-Real.pi / 6)..(Real.pi / 6), θ ^ 2 * W n θ) ≤
        12 * (n : ℝ) * ∫ θ in (-Real.pi / 6)..(Real.pi / 6), H θ * W n θ :=
      mul_le_mul_of_nonneg_left hmono (by positivity)
    linarith
  have hsimp : 12 * (n : ℝ) * ((5 / 18 : ℝ) * ∫ θ in (-Real.pi / 6)..(Real.pi / 6), θ ^ 2 * W n θ) =
      (10 * (n : ℝ) / 3) * ∫ θ in (-Real.pi / 6)..(Real.pi / 6), θ ^ 2 * W n θ := by ring
  rw [hsimp] at h10
  have hpos10 : 0 < 10 * (n : ℝ) := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos10]
  linarith

lemma fourth_moment_bound (n : Nat) (hn : 1 ≤ n) :
    ∫ θ in (-Real.pi / 6)..(Real.pi / 6), θ ^ 4 * W n θ ≤
      (27 / (100 * (n : ℝ) ^ 2)) * ∫ θ in (-Real.pi / 6)..(Real.pi / 6), W n θ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hcontW : Continuous (W n) := by unfold W; fun_prop
  have huIcc : Set.uIcc (-Real.pi / 6) (Real.pi / 6) = Set.Icc (-Real.pi / 6) (Real.pi / 6) :=
    Set.uIcc_of_le (by linarith)
  have hderiv : ∀ θ ∈ Set.uIcc (-Real.pi / 6) (Real.pi / 6),
      HasDerivAt (fun t => t ^ 3 * W n t)
        (3 * (θ ^ 2 * W n θ) - 12 * (n : ℝ) * (θ ^ 2 * H θ * W n θ)) θ := by
    intro θ hθ
    rw [huIcc] at hθ
    have hd := (hasDerivAt_pow 3 θ).mul (hasDerivAt_W n hn hθ.1 hθ.2)
    convert hd using 1
    unfold H
    ring
  have hint1 : IntervalIntegrable (fun θ => θ ^ 2 * W n θ) volume (-Real.pi / 6) (Real.pi / 6) :=
    ((continuous_pow 2).mul hcontW).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun θ => θ ^ 2 * H θ * W n θ) volume (-Real.pi / 6) (Real.pi / 6) := by
    apply ContinuousOn.intervalIntegrable
    rw [huIcc]
    exact (((continuous_pow 2).continuousOn).mul contOn_H).mul hcontW.continuousOn
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((hint1.const_mul 3).sub (hint2.const_mul _))
  rw [intervalIntegral.integral_sub (hint1.const_mul 3) (hint2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hftc
  have heven : W n (-Real.pi / 6) = W n (Real.pi / 6) := by
    unfold W
    have : -Real.pi / 6 = -(Real.pi / 6) := by ring
    rw [this, Real.cos_neg]
  rw [heven] at hftc
  have hbd_nn : 0 ≤ (Real.pi / 6) ^ 3 * W n (Real.pi / 6) - (-Real.pi / 6) ^ 3 * W n (Real.pi / 6) := by
    have : (Real.pi / 6) ^ 3 * W n (Real.pi / 6) - (-Real.pi / 6) ^ 3 * W n (Real.pi / 6) =
        2 * (Real.pi / 6) ^ 3 * W n (Real.pi / 6) := by ring
    rw [this]
    exact mul_nonneg (by positivity) (W_nonneg n _)
  have hibp2 : 12 * (n : ℝ) * ∫ θ in (-Real.pi / 6)..(Real.pi / 6), θ ^ 2 * H θ * W n θ ≤
      3 * ∫ θ in (-Real.pi / 6)..(Real.pi / 6), θ ^ 2 * W n θ := by linarith
  have hmono : ∫ θ in (-Real.pi / 6)..(Real.pi / 6), ((5 / 18 : ℝ) * θ ^ 4) * W n θ ≤
      ∫ θ in (-Real.pi / 6)..(Real.pi / 6), θ ^ 2 * H θ * W n θ := by
    refine intervalIntegral.integral_mono_on (by linarith) ?_ hint2 (fun θ hθ => ?_)
    · exact ((continuous_const.mul (continuous_pow 4)).mul hcontW).intervalIntegrable _ _
    · have hH := H_lower_bound hθ.1 hθ.2
      have hsq : 0 ≤ θ ^ 2 := sq_nonneg θ
      have hmul : (5 / 18 : ℝ) * θ ^ 4 ≤ θ ^ 2 * H θ := by nlinarith
      exact mul_le_mul_of_nonneg_right hmul (W_nonneg n θ)
  have hpull : ∫ θ in (-Real.pi / 6)..(Real.pi / 6), ((5 / 18 : ℝ) * θ ^ 4) * W n θ =
      (5 / 18 : ℝ) * ∫ θ in (-Real.pi / 6)..(Real.pi / 6), θ ^ 4 * W n θ := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr (fun θ _ => by ring)
  rw [hpull] at hmono
  have hsec := second_moment_bound n hn
  have hstep1 : 12 * (n : ℝ) * ((5 / 18 : ℝ) * ∫ θ in (-Real.pi / 6)..(Real.pi / 6), θ ^ 4 * W n θ) ≤
      3 * ((3 / (10 * (n : ℝ))) * ∫ θ in (-Real.pi / 6)..(Real.pi / 6), W n θ) := by
    have ha : 12 * (n : ℝ) * ((5 / 18 : ℝ) * ∫ θ in (-Real.pi / 6)..(Real.pi / 6), θ ^ 4 * W n θ) ≤
        12 * (n : ℝ) * ∫ θ in (-Real.pi / 6)..(Real.pi / 6), θ ^ 2 * H θ * W n θ :=
      mul_le_mul_of_nonneg_left hmono (by positivity)
    linarith
  have hsimp1 : 12 * (n : ℝ) * ((5 / 18 : ℝ) * ∫ θ in (-Real.pi / 6)..(Real.pi / 6), θ ^ 4 * W n θ) =
      (10 * (n : ℝ) / 3) * ∫ θ in (-Real.pi / 6)..(Real.pi / 6), θ ^ 4 * W n θ := by ring
  rw [hsimp1] at hstep1
  have hpos_den : 0 < 100 * (n : ℝ) ^ 2 := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos_den]
  have hmul_n : (10 * (n : ℝ) / 3) * (∫ θ in (-Real.pi / 6)..(Real.pi / 6), θ ^ 4 * W n θ) * (30 * (n : ℝ)) ≤
      3 * ((3 / (10 * (n : ℝ))) * ∫ θ in (-Real.pi / 6)..(Real.pi / 6), W n θ) * (30 * (n : ℝ)) :=
    mul_le_mul_of_nonneg_right hstep1 (by positivity)
  have hL : (10 * (n : ℝ) / 3) * (∫ θ in (-Real.pi / 6)..(Real.pi / 6), θ ^ 4 * W n θ) * (30 * (n : ℝ)) =
      (∫ θ in (-Real.pi / 6)..(Real.pi / 6), θ ^ 4 * W n θ) * (100 * (n : ℝ) ^ 2) := by ring
  have hR : 3 * ((3 / (10 * (n : ℝ))) * ∫ θ in (-Real.pi / 6)..(Real.pi / 6), W n θ) * (30 * (n : ℝ)) =
      27 * ∫ θ in (-Real.pi / 6)..(Real.pi / 6), W n θ := by
    have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hnR
    field_simp [hn_ne]
    ring
  linarith

lemma bernoulli_ge (δ : ℝ) (hδ : 0 ≤ δ) (n : Nat) : 1 + (n : ℝ) * δ ≤ (1 + δ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have h1 : (1 + (n : ℝ) * δ) * (1 + δ) ≤ (1 + δ) ^ n * (1 + δ) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have h2 : (1 + ((n + 1 : Nat) : ℝ) * δ) ≤ (1 + (n : ℝ) * δ) * (1 + δ) := by
      push_cast
      nlinarith [show (0 : ℝ) ≤ (n : ℝ) * δ ^ 2 by positivity]
    linarith

lemma ratio_pow_le_inv_sq (n : Nat) (hn : 1 ≤ n) :
    ((42 / 5 : ℝ) / (894 / 100 : ℝ)) ^ (3 * n) ≤ 250 / ((n : ℝ) ^ 2) := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let r : ℝ := (42 / 5 : ℝ) / (894 / 100 : ℝ)
  have hr_pos : 0 < r := by dsimp only [r]; norm_num
  have hr_le1 : r ≤ 1 := by dsimp only [r]; norm_num
  have hinv : r⁻¹ = 1 + 9 / 140 := by dsimp only [r]; norm_num
  have hbern : 1 + (n : ℝ) * (9 / 140 : ℝ) ≤ (r⁻¹) ^ n := by
    rw [hinv]; exact bernoulli_ge (9 / 140) (by norm_num) n
  have hsq : ((n : ℝ) * (9 / 140 : ℝ)) ^ 2 ≤ ((r⁻¹) ^ n) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hpow2 : r ^ (3 * n) ≤ r ^ (2 * n) :=
    pow_le_pow_of_le_one (le_of_lt hr_pos) hr_le1 (by omega)
  have hinv_eq : (r ^ (2 * n))⁻¹ = ((r⁻¹) ^ n) ^ 2 := by
    rw [← pow_mul, mul_comm n 2, inv_pow]
  have hpos_r2 : 0 < r ^ (2 * n) := pow_pos hr_pos _
  have hle_inv : r ^ (2 * n) ≤ 1 / (((n : ℝ) * (9 / 140 : ℝ)) ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    have : ((n : ℝ) * (9 / 140 : ℝ)) ^ 2 * r ^ (2 * n) ≤ ((r⁻¹) ^ n) ^ 2 * r ^ (2 * n) :=
      mul_le_mul_of_nonneg_right hsq (le_of_lt hpos_r2)
    rw [← hinv_eq, inv_mul_cancel₀ (ne_of_gt hpos_r2)] at this
    linarith
  have hconst : 1 / (((n : ℝ) * (9 / 140 : ℝ)) ^ 2) ≤ 250 / ((n : ℝ) ^ 2) := by
    have hn2 : 0 < (n : ℝ) ^ 2 := by positivity
    rw [div_le_div_iff₀ (by positivity) hn2]
    nlinarith
  exact le_trans hpow2 (le_trans hle_inv hconst)

lemma conv_ratio_diff_bound (d n : Nat) (hn600 : 600 ≤ n) :
    |(1 - (conv n d : ℝ) / (conv n 0 : ℝ)) -
      (∫ θ in (-Real.pi / 6)..(Real.pi / 6), W n θ * (1 - Real.cos ((6 * d : ℝ) * θ))) /
      (∫ θ in (-Real.pi / 6)..(Real.pi / 6), W n θ)| ≤
    1152 * ((42 / 5 : ℝ) ^ (3 * n) / (∫ θ in (-Real.pi / 6)..(Real.pi / 6), W n θ)) := by
  have hn : 1 ≤ n := by omega
  have hnR : (600 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn600
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  let c0 : ℝ := ∫ θ in (-Real.pi / 6)..(Real.pi / 6), (Pn n θ) ^ 2
  let cd : ℝ := ∫ θ in (-Real.pi / 6)..(Real.pi / 6),
    (Pn n θ) ^ 2 * (1 - Real.cos ((6 * d : ℝ) * θ))
  let I0 : ℝ := ∫ θ in (-Real.pi / 6)..(Real.pi / 6), W n θ
  let Id : ℝ := ∫ θ in (-Real.pi / 6)..(Real.pi / 6),
    W n θ * (1 - Real.cos ((6 * d : ℝ) * θ))
  let E : ℝ := (42 / 5 : ℝ) ^ (3 * n)
  let B : ℝ := (894 / 100 : ℝ) ^ (3 * n)
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  have hI0_lb : (1 / 5 : ℝ) * B ≤ I0 := W_integral_lower_bound n
  have hI0_pos : 0 < I0 := by linarith
  have hEB : E / B ≤ 250 / ((n : ℝ) ^ 2) := by
    dsimp only [E, B]
    rw [← div_pow]
    exact ratio_pow_le_inv_sq n hn
  have hEI0 : E / I0 ≤ 1250 / ((n : ℝ) ^ 2) := by
    have h1 : E / I0 ≤ E / ((1 / 5 : ℝ) * B) :=
      div_le_div_of_nonneg_left (by dsimp only [E]; positivity) (by positivity) hI0_lb
    calc E / I0 ≤ E / ((1 / 5 : ℝ) * B) := h1
      _ = 5 * (E / B) := by ring
      _ ≤ 5 * (250 / (n : ℝ) ^ 2) := by linarith
      _ = 1250 / (n : ℝ) ^ 2 := by ring
  have hcontPn : Continuous (Pn n) := by unfold Pn Phi; fun_prop
  have hcontW : Continuous (W n) := by unfold W; fun_prop
  have hcontCos : Continuous (fun θ : ℝ => Real.cos ((6 * d : ℝ) * θ)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hc0_eq : (conv n 0 : ℝ) = (3 / Real.pi) * c0 := by
    have h := conv_eq_integral_arc n 0
    simpa [c0] using h
  have hcd_eq : (conv n 0 : ℝ) - (conv n d : ℝ) = (3 / Real.pi) * cd := by
    have h0 := conv_eq_integral_arc n 0
    simp only [Nat.cast_zero] at h0
    rw [h0, conv_eq_integral_arc n d, ← mul_sub]
    congr 1
    have h1 : IntervalIntegrable (fun θ => (Pn n θ) ^ 2 * Real.cos ((6 * 0 : ℝ) * θ))
        volume (-Real.pi / 6) (Real.pi / 6) :=
      ((hcontPn.pow 2).mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun θ => (Pn n θ) ^ 2 * Real.cos ((6 * d : ℝ) * θ))
        volume (-Real.pi / 6) (Real.pi / 6) :=
      ((hcontPn.pow 2).mul hcontCos).intervalIntegrable _ _
    rw [← intervalIntegral.integral_sub h1 h2]
    refine intervalIntegral.integral_congr (fun θ _ => ?_)
    simp [mul_sub]
  have hconv0_pos : (0 : ℝ) < (conv n 0 : ℝ) := by exact_mod_cast conv_pos_zero hn
  have hratio_eq : 1 - (conv n d : ℝ) / (conv n 0 : ℝ) = cd / c0 := by
    have hconv0_ne : (conv n 0 : ℝ) ≠ 0 := ne_of_gt hconv0_pos
    have h3pi_ne : (3 / Real.pi : ℝ) ≠ 0 := div_ne_zero (by norm_num) Real.pi_ne_zero
    have hc0_ne : c0 ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hc0_eq; exact hconv0_ne hc0_eq
    calc 1 - (conv n d : ℝ) / (conv n 0 : ℝ)
        = ((conv n 0 : ℝ) - (conv n d : ℝ)) / (conv n 0 : ℝ) := by field_simp [hconv0_ne]
      _ = ((3 / Real.pi) * cd) / ((3 / Real.pi) * c0) := by rw [hcd_eq, hc0_eq]
      _ = cd / c0 := by field_simp [h3pi_ne, hc0_ne]
  change |1 - (conv n d : ℝ) / (conv n 0 : ℝ) - Id / I0| ≤ 1152 * (E / I0)
  rw [hratio_eq]
  have hc0_diff : |36 * c0 - I0| ≤ 144 * E := by
    have hsub : 36 * c0 - I0 =
        36 * ∫ θ in (-Real.pi / 6)..(Real.pi / 6), ((Pn n θ) ^ 2 - (1 / 36 : ℝ) * W n θ) := by
      dsimp only [c0, I0]
      have hi1 : IntervalIntegrable (fun θ => (Pn n θ) ^ 2) volume (-Real.pi / 6) (Real.pi / 6) :=
        (hcontPn.pow 2).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun θ => (1 / 36 : ℝ) * W n θ) volume (-Real.pi / 6) (Real.pi / 6) :=
        (hcontW.const_mul _).intervalIntegrable _ _
      rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul]
      ring
    rw [hsub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 36)]
    have habs : |∫ θ in (-Real.pi / 6)..(Real.pi / 6), ((Pn n θ) ^ 2 - (1 / 36 : ℝ) * W n θ)| ≤
        ∫ θ in (-Real.pi / 6)..(Real.pi / 6), |(Pn n θ) ^ 2 - (1 / 36 : ℝ) * W n θ| :=
      intervalIntegral.abs_integral_le_integral_abs (by linarith)
    have hmono : ∫ θ in (-Real.pi / 6)..(Real.pi / 6), |(Pn n θ) ^ 2 - (1 / 36 : ℝ) * W n θ| ≤
        ∫ _θ in (-Real.pi / 6)..(Real.pi / 6), 2 * E := by
      refine intervalIntegral.integral_mono_on (by linarith) ?_ (continuous_const.intervalIntegrable _ _)
        (fun θ hθ => Pn_sq_sub_W_bound n hθ.1 hθ.2)
      exact (((hcontPn.pow 2).sub (hcontW.const_mul _)).abs).intervalIntegrable _ _
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hE_nn : 0 ≤ E := by dsimp only [E]; positivity
    have hlen : Real.pi / 6 - -Real.pi / 6 ≤ 2 := by linarith
    nlinarith
  have hcd_diff : |36 * cd - Id| ≤ 288 * E := by
    have hsub : 36 * cd - Id =
        36 * ∫ θ in (-Real.pi / 6)..(Real.pi / 6),
          ((Pn n θ) ^ 2 - (1 / 36 : ℝ) * W n θ) * (1 - Real.cos ((6 * d : ℝ) * θ)) := by
      dsimp only [cd, Id]
      have h1 : IntervalIntegrable (fun θ => (Pn n θ) ^ 2 * (1 - Real.cos ((6 * d : ℝ) * θ)))
          volume (-Real.pi / 6) (Real.pi / 6) :=
        ((hcontPn.pow 2).mul (continuous_const.sub hcontCos)).intervalIntegrable _ _
      have h2 : IntervalIntegrable (fun θ => ((1 / 36 : ℝ) * W n θ) * (1 - Real.cos ((6 * d : ℝ) * θ)))
          volume (-Real.pi / 6) (Real.pi / 6) :=
        ((hcontW.const_mul (1 / 36 : ℝ)).mul (continuous_const.sub hcontCos)).intervalIntegrable _ _
      have h3 : ∫ θ in (-Real.pi / 6)..(Real.pi / 6),
          ((Pn n θ) ^ 2 - (1 / 36 : ℝ) * W n θ) * (1 - Real.cos ((6 * d : ℝ) * θ)) =
          (∫ θ in (-Real.pi / 6)..(Real.pi / 6), (Pn n θ) ^ 2 * (1 - Real.cos ((6 * d : ℝ) * θ))) -
          (∫ θ in (-Real.pi / 6)..(Real.pi / 6), ((1 / 36 : ℝ) * W n θ) * (1 - Real.cos ((6 * d : ℝ) * θ))) := by
        rw [← intervalIntegral.integral_sub h1 h2]
        exact intervalIntegral.integral_congr (fun θ _ => by ring)
      rw [h3]
      have h4 : ∫ θ in (-Real.pi / 6)..(Real.pi / 6), ((1 / 36 : ℝ) * W n θ) * (1 - Real.cos ((6 * d : ℝ) * θ)) =
          (1 / 36 : ℝ) * ∫ θ in (-Real.pi / 6)..(Real.pi / 6), W n θ * (1 - Real.cos ((6 * d : ℝ) * θ)) := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr (fun θ _ => by ring)
      rw [h4]
      ring
    rw [hsub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 36)]
    have habs := intervalIntegral.abs_integral_le_integral_abs
      (f := fun θ => ((Pn n θ) ^ 2 - (1 / 36 : ℝ) * W n θ) * (1 - Real.cos ((6 * d : ℝ) * θ)))
      (μ := volume) (by linarith : -Real.pi / 6 ≤ Real.pi / 6)
    have hmono : ∫ θ in (-Real.pi / 6)..(Real.pi / 6),
          |((Pn n θ) ^ 2 - (1 / 36 : ℝ) * W n θ) * (1 - Real.cos ((6 * d : ℝ) * θ))| ≤
        ∫ _θ in (-Real.pi / 6)..(Real.pi / 6), 4 * E := by
      refine intervalIntegral.integral_mono_on (by linarith) ?_ (continuous_const.intervalIntegrable _ _)
        (fun θ hθ => ?_)
      · exact ((((hcontPn.pow 2).sub (hcontW.const_mul _)).mul (continuous_const.sub hcontCos)).abs).intervalIntegrable _ _
      · rw [abs_mul]
        have h1 := Pn_sq_sub_W_bound n hθ.1 hθ.2
        have h2 : |1 - Real.cos ((6 * d : ℝ) * θ)| ≤ 2 := by
          rw [abs_le]; constructor <;> linarith [Real.cos_le_one ((6 * d : ℝ) * θ), Real.neg_one_le_cos ((6 * d : ℝ) * θ)]
        have hE_nn : 0 ≤ E := by dsimp only [E]; positivity
        nlinarith [abs_nonneg ((Pn n θ) ^ 2 - (1 / 36 : ℝ) * W n θ), abs_nonneg (1 - Real.cos ((6 * d : ℝ) * θ))]
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hE_nn : 0 ≤ E := by dsimp only [E]; positivity
    have hlen : Real.pi / 6 - -Real.pi / 6 ≤ 2 := by linarith
    nlinarith
  have h144 : 144 * E ≤ (1 / 2 : ℝ) * I0 := by
    have h1 : E ≤ (1250 / (n : ℝ) ^ 2) * I0 := (div_le_iff₀ hI0_pos).mp hEI0
    have h2 : 144 * (1250 / (n : ℝ) ^ 2) ≤ 1 / 2 := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    nlinarith
  have hc0_lb : (1 / 2 : ℝ) * I0 ≤ 36 * c0 := by
    linarith [(abs_le.mp hc0_diff).1]
  have hId_nn : 0 ≤ Id :=
    intervalIntegral.integral_nonneg (by linarith) (fun θ _ =>
      mul_nonneg (W_nonneg n θ) (by linarith [Real.cos_le_one ((6 * d : ℝ) * θ)]))
  have hId_ub : Id ≤ 2 * I0 := by
    have h2 : 2 * I0 = ∫ θ in (-Real.pi / 6)..(Real.pi / 6), W n θ * 2 := by
      dsimp only [I0]
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr (fun θ _ => by ring)
    rw [h2]
    refine intervalIntegral.integral_mono_on (by linarith)
      ((hcontW.mul (continuous_const.sub hcontCos)).intervalIntegrable _ _)
      ((hcontW.mul continuous_const).intervalIntegrable _ _) (fun θ _ => ?_)
    exact mul_le_mul_of_nonneg_left (by linarith [Real.neg_one_le_cos ((6 * d : ℝ) * θ)]) (W_nonneg n θ)
  have hc0_ne : 36 * c0 ≠ 0 := by linarith
  have hI0_ne : I0 ≠ 0 := ne_of_gt hI0_pos
  have hrew : cd / c0 - Id / I0 =
      ((36 * cd - Id) + (Id / I0) * (I0 - 36 * c0)) / (36 * c0) := by
    have hc0_ne' : c0 ≠ 0 := by linarith
    field_simp [hc0_ne', hI0_ne]
    ring
  rw [hrew, abs_div, abs_of_pos (by linarith : 0 < 36 * c0)]
  have hnum : |(36 * cd - Id) + (Id / I0) * (I0 - 36 * c0)| ≤ 576 * E := by
    have htri := abs_add_le (36 * cd - Id) ((Id / I0) * (I0 - 36 * c0))
    rw [abs_mul, abs_of_nonneg (div_nonneg hId_nn (le_of_lt hI0_pos)), abs_sub_comm I0 (36 * c0)] at htri
    have hId_rat : Id / I0 ≤ 2 := (div_le_iff₀ hI0_pos).mpr hId_ub
    have hprod : (Id / I0) * |36 * c0 - I0| ≤ 2 * (144 * E) :=
      mul_le_mul hId_rat hc0_diff (abs_nonneg _) (by norm_num)
    linarith
  calc |(36 * cd - Id) + (Id / I0) * (I0 - 36 * c0)| / (36 * c0)
      ≤ (576 * E) / ((1 / 2 : ℝ) * I0) :=
        div_le_div₀ (by dsimp only [E]; positivity) hnum (by positivity) hc0_lb
    _ = 1152 * (E / I0) := by ring

lemma W_ratio_main_bound (d n : Nat) (hn : 1 ≤ n) :
    |(n : ℝ) * ((∫ θ in (-Real.pi / 6)..(Real.pi / 6), W n θ * (1 - Real.cos ((6 * d : ℝ) * θ))) /
      (∫ θ in (-Real.pi / 6)..(Real.pi / 6), W n θ)) - 9 * (d : ℝ) ^ 2 / 2| ≤
    6 * (d : ℝ) ^ 2 * ((42 / 5 : ℝ) ^ (3 * n) / (∫ θ in (-Real.pi / 6)..(Real.pi / 6), W n θ)) +
      (54 * (d : ℝ) ^ 4 + 14 * (d : ℝ) ^ 2) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  let I0 : ℝ := ∫ θ in (-Real.pi / 6)..(Real.pi / 6), W n θ
  let Id : ℝ := ∫ θ in (-Real.pi / 6)..(Real.pi / 6),
    W n θ * (1 - Real.cos ((6 * d : ℝ) * θ))
  let E : ℝ := (42 / 5 : ℝ) ^ (3 * n)
  have hI0_pos : 0 < I0 := lt_of_lt_of_le (by positivity) (W_integral_lower_bound n)
  have hcontW : Continuous (W n) := by unfold W; fun_prop
  have hcontCos : Continuous (fun θ : ℝ => Real.cos ((6 * d : ℝ) * θ)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have huIcc : Set.uIcc (-Real.pi / 6) (Real.pi / 6) = Set.Icc (-Real.pi / 6) (Real.pi / 6) :=
    Set.uIcc_of_le (by linarith)
  have hintH : IntervalIntegrable (fun θ => H θ * W n θ) volume (-Real.pi / 6) (Real.pi / 6) := by
    apply ContinuousOn.intervalIntegrable; rw [huIcc]; exact contOn_H.mul hcontW.continuousOn
  have hintId : IntervalIntegrable (fun θ => W n θ * (1 - Real.cos ((6 * d : ℝ) * θ)))
      volume (-Real.pi / 6) (Real.pi / 6) :=
    (hcontW.mul (continuous_const.sub hcontCos)).intervalIntegrable _ _
  have hId_split : Id = 54 * (d : ℝ) ^ 2 * (∫ θ in (-Real.pi / 6)..(Real.pi / 6), H θ * W n θ) +
      ∫ θ in (-Real.pi / 6)..(Real.pi / 6),
        ((1 - Real.cos ((6 * d : ℝ) * θ)) - 54 * (d : ℝ) ^ 2 * H θ) * W n θ := by
    have hsub := intervalIntegral.integral_sub hintId (hintH.const_mul (54 * (d : ℝ) ^ 2))
    rw [intervalIntegral.integral_const_mul] at hsub
    have hcongr : ∫ θ in (-Real.pi / 6)..(Real.pi / 6),
        (W n θ * (1 - Real.cos ((6 * d : ℝ) * θ)) - 54 * (d : ℝ) ^ 2 * (H θ * W n θ)) =
        ∫ θ in (-Real.pi / 6)..(Real.pi / 6),
          ((1 - Real.cos ((6 * d : ℝ) * θ)) - 54 * (d : ℝ) ^ 2 * H θ) * W n θ :=
      intervalIntegral.integral_congr (fun θ _ => by ring)
    dsimp only [Id]
    linarith
  have hibp := ibp1 n hn
  have hI0_ne : I0 ≠ 0 := ne_of_gt hI0_pos
  have hrew : (n : ℝ) * (Id / I0) - 9 * (d : ℝ) ^ 2 / 2 =
      -(3 * Real.pi * (d : ℝ) ^ 2 / 2) * (W n (Real.pi / 6) / I0) +
      ((n : ℝ) / I0) * ∫ θ in (-Real.pi / 6)..(Real.pi / 6),
        ((1 - Real.cos ((6 * d : ℝ) * θ)) - 54 * (d : ℝ) ^ 2 * H θ) * W n θ := by
    rw [hId_split]
    have hHW : (n : ℝ) * (∫ θ in (-Real.pi / 6)..(Real.pi / 6), H θ * W n θ) =
        (I0 - (Real.pi / 3) * W n (Real.pi / 6)) / 12 := by
      dsimp only [I0]; linarith
    have : (n : ℝ) * ((54 * (d : ℝ) ^ 2 * (∫ θ in (-Real.pi / 6)..(Real.pi / 6), H θ * W n θ) +
        ∫ θ in (-Real.pi / 6)..(Real.pi / 6),
          ((1 - Real.cos ((6 * d : ℝ) * θ)) - 54 * (d : ℝ) ^ 2 * H θ) * W n θ) / I0) =
        54 * (d : ℝ) ^ 2 * ((n : ℝ) * (∫ θ in (-Real.pi / 6)..(Real.pi / 6), H θ * W n θ)) / I0 +
        ((n : ℝ) / I0) * ∫ θ in (-Real.pi / 6)..(Real.pi / 6),
          ((1 - Real.cos ((6 * d : ℝ) * θ)) - 54 * (d : ℝ) ^ 2 * H θ) * W n θ := by ring
    rw [this, hHW]
    field_simp [hI0_ne]
    ring
  change |(n : ℝ) * (Id / I0) - 9 * (d : ℝ) ^ 2 / 2| ≤
    6 * (d : ℝ) ^ 2 * (E / I0) + (54 * (d : ℝ) ^ 4 + 14 * (d : ℝ) ^ 2) / (n : ℝ)
  rw [hrew]
  have htri := abs_add_le
    (-(3 * Real.pi * (d : ℝ) ^ 2 / 2) * (W n (Real.pi / 6) / I0))
    (((n : ℝ) / I0) * ∫ θ in (-Real.pi / 6)..(Real.pi / 6),
      ((1 - Real.cos ((6 * d : ℝ) * θ)) - 54 * (d : ℝ) ^ 2 * H θ) * W n θ)
  have hpart1 : |-(3 * Real.pi * (d : ℝ) ^ 2 / 2) * (W n (Real.pi / 6) / I0)| ≤
      6 * (d : ℝ) ^ 2 * (E / I0) := by
    rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 3 * Real.pi * (d : ℝ) ^ 2 / 2),
      abs_of_nonneg (div_nonneg (W_nonneg n _) (le_of_lt hI0_pos))]
    have hWle : W n (Real.pi / 6) / I0 ≤ E / I0 :=
      div_le_div_of_nonneg_right (W_endpoint_le n) (le_of_lt hI0_pos)
    have h3pi : 3 * Real.pi * (d : ℝ) ^ 2 / 2 ≤ 6 * (d : ℝ) ^ 2 := by nlinarith [sq_nonneg (d : ℝ)]
    exact mul_le_mul h3pi hWle (div_nonneg (W_nonneg n _) (le_of_lt hI0_pos)) (by positivity)
  have hpart2 : |((n : ℝ) / I0) * ∫ θ in (-Real.pi / 6)..(Real.pi / 6),
        ((1 - Real.cos ((6 * d : ℝ) * θ)) - 54 * (d : ℝ) ^ 2 * H θ) * W n θ| ≤
      (54 * (d : ℝ) ^ 4 + 14 * (d : ℝ) ^ 2) / (n : ℝ) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) / I0)]
    have habs := intervalIntegral.abs_integral_le_integral_abs
      (f := fun θ => ((1 - Real.cos ((6 * d : ℝ) * θ)) - 54 * (d : ℝ) ^ 2 * H θ) * W n θ)
      (μ := volume) (by linarith : -Real.pi / 6 ≤ Real.pi / 6)
    have hmono : ∫ θ in (-Real.pi / 6)..(Real.pi / 6),
          |((1 - Real.cos ((6 * d : ℝ) * θ)) - 54 * (d : ℝ) ^ 2 * H θ) * W n θ| ≤
        ∫ θ in (-Real.pi / 6)..(Real.pi / 6),
          (54 * (d : ℝ) ^ 4 + 14 * (d : ℝ) ^ 2) * (θ ^ 4 * W n θ) := by
      refine intervalIntegral.integral_mono_on (by linarith) ?_ ?_ (fun θ hθ => ?_)
      · apply ContinuousOn.intervalIntegrable; rw [huIcc]
        exact (((continuous_const.sub hcontCos).continuousOn.sub
          (continuousOn_const.mul contOn_H)).mul hcontW.continuousOn).abs
      · exact (((continuous_pow 4).mul hcontW).const_mul _).intervalIntegrable _ _
      · rw [abs_mul, abs_of_nonneg (W_nonneg n θ)]
        have hb := integrand_approx_bound d hθ.1 hθ.2
        have := mul_le_mul_of_nonneg_right hb (W_nonneg n θ)
        linarith
    rw [intervalIntegral.integral_const_mul] at hmono
    have h4 := fourth_moment_bound n hn
    have hcomb : |∫ θ in (-Real.pi / 6)..(Real.pi / 6),
          ((1 - Real.cos ((6 * d : ℝ) * θ)) - 54 * (d : ℝ) ^ 2 * H θ) * W n θ| ≤
        (54 * (d : ℝ) ^ 4 + 14 * (d : ℝ) ^ 2) * ((27 / (100 * (n : ℝ) ^ 2)) * I0) :=
      le_trans habs (le_trans hmono (mul_le_mul_of_nonneg_left h4 (by positivity)))
    have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ (n : ℝ) / I0)
    have hsimp : ((n : ℝ) / I0) * ((54 * (d : ℝ) ^ 4 + 14 * (d : ℝ) ^ 2) *
          ((27 / (100 * (n : ℝ) ^ 2)) * I0)) =
        (27 / 100 : ℝ) * ((54 * (d : ℝ) ^ 4 + 14 * (d : ℝ) ^ 2) / (n : ℝ)) := by
      have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
      field_simp [hI0_ne, hn_ne]
    rw [hsimp] at hmul
    have hnn : 0 ≤ (54 * (d : ℝ) ^ 4 + 14 * (d : ℝ) ^ 2) / (n : ℝ) := by positivity
    linarith
  linarith

lemma conv_ratio_tendsto (d : Nat) :
    Filter.Tendsto
      (fun k : Nat => ((k + 1 : Nat) : ℝ) * (1 - (conv (k + 1) d : ℝ) / (conv (k + 1) 0 : ℝ)))
      Filter.atTop (nhds (9 * (d : ℝ) ^ 2 / 2)) := by
  let C : ℝ := 2000000 + 8000 * (d : ℝ) ^ 2 + 54 * (d : ℝ) ^ 4
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  have hbound : ∀ n : Nat, 600 ≤ n →
      |(n : ℝ) * (1 - (conv n d : ℝ) / (conv n 0 : ℝ)) - 9 * (d : ℝ) ^ 2 / 2| ≤ C / (n : ℝ) := by
    intro n hn600
    have hn : 1 ≤ n := by omega
    have hnR : (600 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn600
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    let I0 : ℝ := ∫ θ in (-Real.pi / 6)..(Real.pi / 6), W n θ
    let Id : ℝ := ∫ θ in (-Real.pi / 6)..(Real.pi / 6),
      W n θ * (1 - Real.cos ((6 * d : ℝ) * θ))
    let E : ℝ := (42 / 5 : ℝ) ^ (3 * n)
    let B : ℝ := (894 / 100 : ℝ) ^ (3 * n)
    have hI0_lb : (1 / 5 : ℝ) * B ≤ I0 := W_integral_lower_bound n
    have hEB : E / B ≤ 250 / ((n : ℝ) ^ 2) := by
      dsimp only [E, B]; rw [← div_pow]; exact ratio_pow_le_inv_sq n hn
    have hEI0 : E / I0 ≤ 1250 / ((n : ℝ) ^ 2) := by
      have h1 : E / I0 ≤ E / ((1 / 5 : ℝ) * B) :=
        div_le_div_of_nonneg_left (by dsimp only [E]; positivity) (by dsimp only [B]; positivity) hI0_lb
      calc E / I0 ≤ E / ((1 / 5 : ℝ) * B) := h1
        _ = 5 * (E / B) := by ring
        _ ≤ 5 * (250 / (n : ℝ) ^ 2) := by linarith
        _ = 1250 / (n : ℝ) ^ 2 := by ring
    have hratio_diff : |(1 - (conv n d : ℝ) / (conv n 0 : ℝ)) - Id / I0| ≤ 1152 * (E / I0) :=
      conv_ratio_diff_bound d n hn600
    have hmain_diff : |(n : ℝ) * (Id / I0) - 9 * (d : ℝ) ^ 2 / 2| ≤
        6 * (d : ℝ) ^ 2 * (E / I0) + (54 * (d : ℝ) ^ 4 + 14 * (d : ℝ) ^ 2) / (n : ℝ) :=
      W_ratio_main_bound d n hn
    have hsplit_tot : (n : ℝ) * (1 - (conv n d : ℝ) / (conv n 0 : ℝ)) - 9 * (d : ℝ) ^ 2 / 2 =
        (n : ℝ) * ((1 - (conv n d : ℝ) / (conv n 0 : ℝ)) - Id / I0) +
        ((n : ℝ) * (Id / I0) - 9 * (d : ℝ) ^ 2 / 2) := by ring
    rw [hsplit_tot]
    have htri := abs_add_le
      ((n : ℝ) * ((1 - (conv n d : ℝ) / (conv n 0 : ℝ)) - Id / I0))
      ((n : ℝ) * (Id / I0) - 9 * (d : ℝ) ^ 2 / 2)
    rw [abs_mul, abs_of_nonneg (le_of_lt hn_pos)] at htri
    have h1 : (n : ℝ) * |(1 - (conv n d : ℝ) / (conv n 0 : ℝ)) - Id / I0| ≤ 1440000 / (n : ℝ) := by
      have ha : (n : ℝ) * |(1 - (conv n d : ℝ) / (conv n 0 : ℝ)) - Id / I0| ≤
          (n : ℝ) * (1152 * (1250 / (n : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left (le_trans hratio_diff (mul_le_mul_of_nonneg_left hEI0 (by norm_num)))
          (le_of_lt hn_pos)
      have hb : (n : ℝ) * (1152 * (1250 / (n : ℝ) ^ 2)) = 1440000 / (n : ℝ) := by
        field_simp [hn_ne]; ring
      linarith
    have h2 : 6 * (d : ℝ) ^ 2 * (E / I0) ≤ 7500 * (d : ℝ) ^ 2 / (n : ℝ) := by
      have ha : 6 * (d : ℝ) ^ 2 * (E / I0) ≤ 6 * (d : ℝ) ^ 2 * (1250 / (n : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hEI0 (by positivity)
      have h1n : (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / (n : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hn_pos]
        have : (1 : ℝ) ≤ (n : ℝ) := by linarith
        nlinarith
      have hb : 6 * (d : ℝ) ^ 2 * (1250 / (n : ℝ) ^ 2) ≤ 7500 * (d : ℝ) ^ 2 / (n : ℝ) := by
        calc 6 * (d : ℝ) ^ 2 * (1250 / (n : ℝ) ^ 2)
            = 7500 * (d : ℝ) ^ 2 * (1 / (n : ℝ) ^ 2) := by ring
          _ ≤ 7500 * (d : ℝ) ^ 2 * (1 / (n : ℝ)) := mul_le_mul_of_nonneg_left h1n (by positivity)
          _ = 7500 * (d : ℝ) ^ 2 / (n : ℝ) := by ring
      exact le_trans ha hb
    have hCsum : 1440000 / (n : ℝ) + 7500 * (d : ℝ) ^ 2 / (n : ℝ) +
        (54 * (d : ℝ) ^ 4 + 14 * (d : ℝ) ^ 2) / (n : ℝ) ≤ C / (n : ℝ) := by
      rw [← add_div, ← add_div]
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hn_pos)
      dsimp only [C]
      have hd2 : 0 ≤ (d : ℝ) ^ 2 := sq_nonneg (d : ℝ)
      linarith
    linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (C / ε)
  refine ⟨max 600 M, fun k hk => ?_⟩
  rw [Real.dist_eq]
  have hk1 : 600 ≤ k + 1 := by omega
  have hle := hbound (k + 1) hk1
  have hMlt : C / ε < ((k + 1 : Nat) : ℝ) := by
    have : (M : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_trans (le_max_right 600 M) hk)
    push_cast
    linarith
  have hkpos : (0 : ℝ) < ((k + 1 : Nat) : ℝ) := by positivity
  have hdiv : C / ((k + 1 : Nat) : ℝ) < ε := by
    rw [div_lt_iff₀ hkpos]
    have := (div_lt_iff₀ hε).mp hMlt
    linarith
  exact lt_of_le_of_lt hle hdiv

end PEqualNP.Outside.L_lib_2537_aux

open PEqualNP.Outside.L_lib_2537_aux in
theorem PEqualNP.Outside.L_lib_2537 :
letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
let J := fun (k q : Nat) =>
  let n := k+1
  let h := 3*n
  let bottom := fun (i : Nat) => 1+i*(h+1)
  let Y := bottom (1)
  let live := fun (x y : Nat) => ∀ i < 1, ¬ (x=2 ∧ bottom i < y ∧ y < bottom i+h)
  let step := fun (a b : Fin 3) => if (a.val+1) % 3 = b.val then (1 : Int) else -1
  let ok := fun (f : Fin 5 → Fin (Y+1) → Fin 3) =>
    let c := fun (x y : Nat) => f (Fin.ofNat 5 x) (Fin.ofNat (Y+1) y)
    (∀ x ≤ 4, ∀ y ≤ Y,
      (¬ live x y → c x y = 0) ∧
      (live x y → (x < 4 → live (x+1) y → c x y ≠ c (x+1) y) ∧
        (y < Y → live x (y+1) → c x y ≠ c x (y+1)))) ∧
    (∀ x ≤ 4, x ≠ 2 →
      let b : Fin 3 := if x=0 ∨ x=4 then 1 else 0
      let u : Fin 3 := if x=0 ∨ x=4 then 0 else 1
      c x 0 = u ∧ c x Y = b ∧ ∀ i < 1, c x (bottom i) = b ∧ c x (bottom i+h) = u) ∧
    (∀ i < 1,
      let y := bottom i
      let rise :=
        (∑ x ∈ Finset.range 2, (step (c (1+x) y) (c (2+x) y) -
          step (c (1+x) (y+h)) (c (2+x) (y+h)))) +
        (∑ j ∈ Finset.range h, (step (c 3 (y+j)) (c 3 (y+j+1)) -
          step (c 1 (y+j)) (c 1 (y+j+1))))
      rise = 6*(q : Int))
  (Finset.univ.filter (fun f : Fin 5 → Fin (Y+1) → Fin 3 => ok f)).card
(∀ k, 0 < J k 0 ∧ ∀ d : Nat, J k d * (J k 0)^d ≤ J k 0 * (J k 1)^d) ∧
  ∀ d : Nat, Filter.Tendsto
    (fun k : Nat => ((k+1 : Nat) : ℝ) * (1 - (J k d : ℝ) / (J k 0 : ℝ)))
    Filter.atTop (nhds (9*(d : ℝ)^2/2)) := by
  intro J
  classical
  have hJ_eq : ∀ k q : Nat, J k q = 9 * conv (k + 1) q := by
    intro k q
    rw [← Jaux_eq_nine_mul_conv k q]
    dsimp only [J, Jaux, gridOk]
    apply congrArg Finset.card
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hf
      refine ⟨hf.1, ?_, ?_⟩
      · intro x hx hx2
        have h := hf.2.1 x hx hx2
        by_cases h04 : x = 0 ∨ x = 4 <;> simp only [h04, ↓reduceIte] at h ⊢ <;> exact h
      · intro i hi
        have h := hf.2.2 i hi
        have hst : ∀ (a b : Fin 3) [Decidable ((a.val + 1) % 3 = b.val)],
            (if (a.val + 1) % 3 = b.val then (1 : Int) else -1) = step3 a b := by
          intro a b _; unfold step3; by_cases hc : (a.val + 1) % 3 = b.val <;> simp [hc]
        simpa only [hst] using h
    · intro hf
      refine ⟨hf.1, ?_, ?_⟩
      · intro x hx hx2
        have h := hf.2.1 x hx hx2
        by_cases h04 : x = 0 ∨ x = 4 <;> simp only [h04, ↓reduceIte] at h ⊢ <;> exact h
      · intro i hi
        have h := hf.2.2 i hi
        have hst : ∀ (a b : Fin 3) [Decidable ((a.val + 1) % 3 = b.val)],
            (if (a.val + 1) % 3 = b.val then (1 : Int) else -1) = step3 a b := by
          intro a b _; unfold step3; by_cases hc : (a.val + 1) % 3 = b.val <;> simp [hc]
        simpa only [hst] using h
  constructor
  · intro k
    rw [hJ_eq k 0, hJ_eq k 1]
    constructor
    · exact Nat.mul_pos (by norm_num) (conv_pos_zero (by omega))
    · intro d
      rw [hJ_eq k d]
      have htb := conv_tail_bound (k + 1) (by omega) d
      calc 9 * conv (k + 1) d * (9 * conv (k + 1) 0) ^ d
          = 9 ^ (d + 1) * (conv (k + 1) d * conv (k + 1) 0 ^ d) := by rw [mul_pow, pow_succ]; ring
        _ ≤ 9 ^ (d + 1) * (conv (k + 1) 0 * conv (k + 1) 1 ^ d) := Nat.mul_le_mul_left _ htb
        _ = 9 * conv (k + 1) 0 * (9 * conv (k + 1) 1) ^ d := by rw [mul_pow, pow_succ]; ring
  · intro d
    have hfun : (fun k : Nat => ((k + 1 : Nat) : ℝ) * (1 - (J k d : ℝ) / (J k 0 : ℝ))) =
        fun k : Nat => ((k + 1 : Nat) : ℝ) * (1 - (conv (k + 1) d : ℝ) / (conv (k + 1) 0 : ℝ)) := by
      funext k
      rw [hJ_eq k d, hJ_eq k 0]
      push_cast
      have h9 : (9 : ℝ) ≠ 0 := by norm_num
      rw [mul_div_mul_left _ _ h9]
    rw [hfun]
    exact conv_ratio_tendsto d
