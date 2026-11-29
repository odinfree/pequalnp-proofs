import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3308_aux

section helpers

def cellA {q k : Nat} (x : Fin k → Fin q) (a : Fin q) : Finset (Fin k) :=
  Finset.univ.filter (fun i => x i = a)

def eligA {q k : Nat} (x : Fin k → Fin q) (s : Nat) : Finset (Fin q) :=
  Finset.univ.filter (fun a => q + 1 - s ≤ (cellA x a).card)

def widthA {q k : Nat} (x : Fin k → Fin q) : Nat :=
  ((Finset.range (q + 1)).filter (fun s => s ≤ (eligA x s).card)).sup id

def activeA {q k : Nat} (x : Fin k → Fin q) : Finset (Fin q) :=
  eligA x (widthA x)

def coreOfA {q k : Nat} (x : Fin k → Fin q) : Finset (Finset (Fin k)) :=
  (activeA x).image (cellA x)

def fitsA {q k : Nat} (x y : Fin k → Fin q) : Prop :=
  ∃ p : Equiv.Perm (Fin q), ∀ i, p (x i) ≠ y i

theorem eligA_mono {q k : Nat} (x : Fin k → Fin q) {s t : Nat} (hst : s ≤ t) :
    eligA x s ⊆ eligA x t := by
  intro a ha
  simp only [eligA, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
  omega

theorem widthA_le_q {q k : Nat} (x : Fin k → Fin q) : widthA x ≤ q := by
  apply Finset.sup_le
  intro s hs
  have hsr : s < q + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hs).1
  dsimp
  omega

theorem widthA_mem {q k : Nat} (x : Fin k → Fin q) :
    widthA x ∈ (Finset.range (q + 1)).filter (fun s => s ≤ (eligA x s).card) := by
  let S0 := (Finset.range (q + 1)).filter (fun s => s ≤ (eligA x s).card)
  change widthA x ∈ S0
  by_cases hw0 : widthA x = 0
  · rw [hw0]
    simp [S0]
  · by_contra hNotMem
    have hLePred : widthA x ≤ widthA x - 1 := by
      apply Finset.sup_le
      intro s hs
      have hsLe : s ≤ widthA x := Finset.le_sup (f := id) hs
      have hsNe : s ≠ widthA x := fun hEq => hNotMem (hEq ▸ hs)
      dsimp
      omega
    omega

theorem card_activeA_eq_widthA {q k : Nat} (x : Fin k → Fin q) :
    (activeA x).card = widthA x := by
  have hwMem := widthA_mem x
  have hwLeCard : widthA x ≤ (activeA x).card := (Finset.mem_filter.mp hwMem).2
  by_contra hNe
  have hLt : widthA x < (activeA x).card := by omega
  let m := (activeA x).card
  have hmLeQ : m ≤ q := by
    have hc : m ≤ (Finset.univ : Finset (Fin q)).card := Finset.card_le_univ _
    simpa [Finset.card_univ, Fintype.card_fin] using hc
  have hSub : activeA x ⊆ eligA x m := eligA_mono x (Nat.le_of_lt hLt)
  have hmLeElig : m ≤ (eligA x m).card := Finset.card_le_card hSub
  have hmMem : m ∈ (Finset.range (q + 1)).filter (fun s => s ≤ (eligA x s).card) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hmLeElig⟩
  have hmLeW : m ≤ widthA x := Finset.le_sup (f := id) hmMem
  omega

theorem activeA_cell_nonempty {q k : Nat} (x : Fin k → Fin q) {a : Fin q}
    (ha : a ∈ activeA x) : (cellA x a).Nonempty := by
  have hwLeQ : widthA x ≤ q := widthA_le_q x
  have hCardGe : q + 1 - widthA x ≤ (cellA x a).card :=
    (Finset.mem_filter.mp ha).2
  exact Finset.card_pos.mp (by omega)

theorem cellA_injOn_activeA {q k : Nat} (x : Fin k → Fin q) :
    Set.InjOn (cellA x) ↑(activeA x) := by
  intro a1 ha1 a2 _ hEq
  obtain ⟨i, hi⟩ := activeA_cell_nonempty x ha1
  have hi2 : i ∈ cellA x a2 := hEq ▸ hi
  have hx1 : x i = a1 := (Finset.mem_filter.mp hi).2
  have hx2 : x i = a2 := (Finset.mem_filter.mp hi2).2
  exact hx1.symm.trans hx2

theorem extend_inj_to_perm {q : Nat} (A : Finset (Fin q)) (f : Fin q → Fin q)
    (hInj : Set.InjOn f ↑A) :
    ∃ p : Equiv.Perm (Fin q), ∀ a ∈ A, p a = f a := by
  classical
  let B : Finset (Fin q) := A.image f
  have hCardB : B.card = A.card := Finset.card_image_of_injOn hInj
  let Ac : Finset (Fin q) := Finset.univ \ A
  let Bc : Finset (Fin q) := Finset.univ \ B
  have hSubA : A ⊆ Finset.univ := Finset.subset_univ A
  have hSubB : B ⊆ Finset.univ := Finset.subset_univ B
  have hCardAc : Ac.card = q - A.card := by
    rw [Finset.card_sdiff_of_subset hSubA, Finset.card_univ, Fintype.card_fin]
  have hCardBc : Bc.card = q - B.card := by
    rw [Finset.card_sdiff_of_subset hSubB, Finset.card_univ, Fintype.card_fin]
  have hEqCard : Ac.card = Bc.card := by rw [hCardAc, hCardBc, hCardB]
  let eCompl : ↥Ac ≃ ↥Bc := Fintype.equivOfCardEq (by simpa using hEqCard)
  let g : Fin q → Fin q := fun a =>
    if ha : a ∈ A then f a else (eCompl ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩⟩).val
  have hgInj : Function.Injective g := by
    intro a1 a2 hgEq
    dsimp only [g] at hgEq
    by_cases h1 : a1 ∈ A <;> by_cases h2 : a2 ∈ A
    · rw [dif_pos h1, dif_pos h2] at hgEq
      exact hInj h1 h2 hgEq
    · rw [dif_pos h1, dif_neg h2] at hgEq
      have hMemB : f a1 ∈ B := Finset.mem_image_of_mem f h1
      let u2 : ↥Ac := ⟨a2, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a2, h2⟩⟩
      have hNotMemB : (eCompl u2).val ∉ B :=
        (Finset.mem_sdiff.mp (eCompl u2).property).2
      exact False.elim (hNotMemB (hgEq ▸ hMemB))
    · rw [dif_neg h1, dif_pos h2] at hgEq
      have hMemB : f a2 ∈ B := Finset.mem_image_of_mem f h2
      let u1 : ↥Ac := ⟨a1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a1, h1⟩⟩
      have hNotMemB : (eCompl u1).val ∉ B :=
        (Finset.mem_sdiff.mp (eCompl u1).property).2
      exact False.elim (hNotMemB (hgEq.symm ▸ hMemB))
    · rw [dif_neg h1, dif_neg h2] at hgEq
      have hSubEq := eCompl.injective (Subtype.ext hgEq)
      exact congrArg Subtype.val hSubEq
  have hgBij : Function.Bijective g := Finite.injective_iff_bijective.mp hgInj
  refine ⟨Equiv.ofBijective g hgBij, fun a ha => ?_⟩
  change g a = f a
  dsimp only [g]
  rw [dif_pos ha]

theorem not_fits_iff_obstruction {q k : Nat} (x y : Fin k → Fin q) :
    ¬ fitsA x y ↔
      ∃ S T : Finset (Fin q), S.Nonempty ∧ q + 1 - S.card ≤ T.card ∧
        ∀ a ∈ S, ∀ b ∈ T, ∃ i ∈ cellA x a, y i = b := by
  classical
  let av : Fin q → Finset (Fin q) :=
    fun a => Finset.univ.filter (fun b => ∀ i ∈ cellA x a, y i ≠ b)
  have hFitsHall : fitsA x y ↔ ∀ S : Finset (Fin q), S.card ≤ (S.biUnion av).card := by
    rw [Finset.all_card_le_biUnion_card_iff_exists_injective]
    constructor
    · rintro ⟨p, hp⟩
      refine ⟨p, p.injective, fun a => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      intro i hi hEq
      have hxa : x i = a := (Finset.mem_filter.mp hi).2
      exact hp i (hxa.symm ▸ hEq.symm)
    · rintro ⟨g, hgInj, hgMem⟩
      have hgBij : Function.Bijective g := Finite.injective_iff_bijective.mp hgInj
      refine ⟨Equiv.ofBijective g hgBij, fun i hEq => ?_⟩
      have hi : i ∈ cellA x (x i) := Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
      have hNe := (Finset.mem_filter.mp (hgMem (x i))).2 i hi
      exact hNe hEq.symm
  rw [hFitsHall]
  constructor
  · intro hNotAll
    have hEx : ∃ S : Finset (Fin q), (S.biUnion av).card < S.card := by
      by_contra hAll
      apply hNotAll
      intro S
      by_contra hLt
      exact hAll ⟨S, Nat.lt_of_not_ge hLt⟩
    obtain ⟨S, hSLt⟩ := hEx
    have hSPos : 0 < S.card := by omega
    let U := S.biUnion av
    have hULt : U.card < S.card := hSLt
    let T := Finset.univ \ U
    have hSubU : U ⊆ Finset.univ := Finset.subset_univ U
    have hCardT : T.card = q - U.card := by
      rw [Finset.card_sdiff_of_subset hSubU, Finset.card_univ, Fintype.card_fin]
    have hSLeQ : S.card ≤ q := by
      have hc : S.card ≤ (Finset.univ : Finset (Fin q)).card := Finset.card_le_univ S
      simpa [Finset.card_univ, Fintype.card_fin] using hc
    refine ⟨S, T, Finset.card_pos.mp hSPos, by omega, ?_⟩
    intro a ha b hb
    have hbNotU : b ∉ U := (Finset.mem_sdiff.mp hb).2
    have hbNotAv : b ∉ av a := fun hba => hbNotU (Finset.mem_biUnion.mpr ⟨a, ha, hba⟩)
    by_contra hNoI
    apply hbNotAv
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ b, fun i hi hEq => hNoI ⟨i, hi, hEq⟩⟩
  · rintro ⟨S, T, hSNe, hTCard, hHit⟩
    intro hAll
    have hLe : S.card ≤ (S.biUnion av).card := hAll S
    have hDisj : Disjoint T (S.biUnion av) := by
      rw [Finset.disjoint_left]
      intro b hb hbu
      obtain ⟨a, ha, hbAv⟩ := Finset.mem_biUnion.mp hbu
      obtain ⟨i, hi, hyi⟩ := hHit a ha b hb
      exact (Finset.mem_filter.mp hbAv).2 i hi hyi
    have hUnionLe : (T ∪ S.biUnion av).card ≤ q := by
      have hc : (T ∪ S.biUnion av).card ≤ (Finset.univ : Finset (Fin q)).card :=
        Finset.card_le_univ _
      simpa [Finset.card_univ, Fintype.card_fin] using hc
    rw [Finset.card_union_of_disjoint hDisj] at hUnionLe
    have hSPos : 0 < S.card := Finset.card_pos.mpr hSNe
    have hSLeQ : S.card ≤ q := by
      have hc : S.card ≤ (Finset.univ : Finset (Fin q)).card := Finset.card_le_univ S
      simpa [Finset.card_univ, Fintype.card_fin] using hc
    omega

theorem obstruction_subset_activeA {q k : Nat} (x y : Fin k → Fin q)
    {S T : Finset (Fin q)} (hTCard : q + 1 - S.card ≤ T.card)
    (hHit : ∀ a ∈ S, ∀ b ∈ T, ∃ i ∈ cellA x a, y i = b) :
    S ⊆ activeA x := by
  have hSubElig : S ⊆ eligA x S.card := by
    intro a ha
    have hTSubImg : T ⊆ (cellA x a).image y := by
      intro b hb
      obtain ⟨i, hi, hyi⟩ := hHit a ha b hb
      exact Finset.mem_image.mpr ⟨i, hi, hyi⟩
    have hCardLe : T.card ≤ (cellA x a).card :=
      le_trans (Finset.card_le_card hTSubImg) Finset.card_image_le
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, le_trans hTCard hCardLe⟩
  have hSLeQ : S.card ≤ q := by
    have hc : S.card ≤ (Finset.univ : Finset (Fin q)).card := Finset.card_le_univ S
    simpa [Finset.card_univ, Fintype.card_fin] using hc
  have hSMem : S.card ∈ (Finset.range (q + 1)).filter (fun s => s ≤ (eligA x s).card) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Finset.card_le_card hSubElig⟩
  have hSLeW : S.card ≤ widthA x := Finset.le_sup (f := id) hSMem
  exact Finset.Subset.trans hSubElig (eligA_mono x hSLeW)

theorem part2_backward {q k : Nat} (x z : Fin k → Fin q)
    (hPerm : ∃ p : Equiv.Perm (Fin q), ∀ i, x i ∈ activeA x → z i = p (x i)) :
    ∀ y, fitsA z y → fitsA x y := by
  obtain ⟨p, hp⟩ := hPerm
  intro y hFitsZ
  by_contra hNotFitsX
  obtain ⟨S, T, hSNe, hTCard, hHit⟩ := (not_fits_iff_obstruction x y).mp hNotFitsX
  have hSubAct : S ⊆ activeA x := obstruction_subset_activeA x y hTCard hHit
  let S' := S.image p
  have hS'Card : S'.card = S.card := Finset.card_image_of_injective S p.injective
  have hNotFitsZ : ¬ fitsA z y := by
    apply (not_fits_iff_obstruction z y).mpr
    refine ⟨S', T, hSNe.image p, by rw [hS'Card]; exact hTCard, ?_⟩
    intro a' ha' b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ha'
    obtain ⟨i, hi, hyi⟩ := hHit a ha b hb
    have hxi : x i = a := (Finset.mem_filter.mp hi).2
    have hzi : z i = p a := by
      have hAct : x i ∈ activeA x := hxi ▸ hSubAct ha
      rw [hp i hAct, hxi]
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hzi⟩, hyi⟩
  exact hNotFitsZ hFitsZ

theorem part2_forward {q k : Nat} (hq : 2 ≤ q) (x z : Fin k → Fin q)
    (hImp : ∀ y, fitsA z y → fitsA x y) :
    ∃ p : Equiv.Perm (Fin q), ∀ i, x i ∈ activeA x → z i = p (x i) := by
  classical
  let A := activeA x
  let s := widthA x
  have hsEq : A.card = s := card_activeA_eq_widthA x
  have hsLeQ : s ≤ q := widthA_le_q x
  by_cases hs0 : s = 0
  · have hAEmpty : A = ∅ := Finset.card_eq_zero.mp (hsEq.trans hs0)
    refine ⟨Equiv.refl (Fin q), fun i hi => ?_⟩
    change x i ∈ A at hi
    rw [hAEmpty] at hi
    exact False.elim (Finset.notMem_empty _ hi)
  · by_contra hNoPerm
    let rep : ↥A → Fin k := fun a => (activeA_cell_nonempty x a.property).choose
    have hRepMem : ∀ a : ↥A, rep a ∈ cellA x a.val :=
      fun a => (activeA_cell_nonempty x a.property).choose_spec
    let mono : Finset ↥A :=
      Finset.univ.filter (fun a => ∀ i ∈ cellA x a.val, z i = z (rep a))
    let M : Finset (Fin q) := mono.image (fun a => z (rep a))
    have hMCardLt : M.card < s := by
      have hMLeMono : M.card ≤ mono.card := Finset.card_image_le
      have hMonoLeA : mono.card ≤ s := by
        have hc : mono.card ≤ (Finset.univ : Finset ↥A).card := Finset.card_le_univ _
        rw [Finset.card_univ, Fintype.card_coe, hsEq] at hc
        exact hc
      by_contra hNotLt
      have hMonoEq : mono.card = s := by omega
      have hMEq : M.card = mono.card := by omega
      have hMonoUniv : mono = Finset.univ := by
        apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        rw [Finset.card_univ, Fintype.card_coe, hsEq, hMonoEq]
      have hInjMono : Set.InjOn (fun a : ↥A => z (rep a)) ↑mono :=
        Finset.injOn_of_card_image_eq hMEq
      let f : Fin q → Fin q := fun a =>
        if ha : a ∈ A then z (rep ⟨a, ha⟩) else a
      have hfInj : Set.InjOn f ↑A := by
        intro a1 ha1 a2 ha2 hfEq
        have ha1' : a1 ∈ A := ha1
        have ha2' : a2 ∈ A := ha2
        dsimp only [f] at hfEq
        rw [dif_pos ha1', dif_pos ha2'] at hfEq
        have hm1 : (⟨a1, ha1'⟩ : ↥A) ∈ (↑mono : Set ↥A) := by
          change (⟨a1, ha1'⟩ : ↥A) ∈ mono
          rw [hMonoUniv]
          exact Finset.mem_univ _
        have hm2 : (⟨a2, ha2'⟩ : ↥A) ∈ (↑mono : Set ↥A) := by
          change (⟨a2, ha2'⟩ : ↥A) ∈ mono
          rw [hMonoUniv]
          exact Finset.mem_univ _
        exact congrArg Subtype.val (hInjMono hm1 hm2 hfEq)
      obtain ⟨p, hp⟩ := extend_inj_to_perm A f hfInj
      apply hNoPerm
      refine ⟨p, fun i hi => ?_⟩
      change x i ∈ A at hi
      have hm : (⟨x i, hi⟩ : ↥A) ∈ mono := by
        rw [hMonoUniv]
        exact Finset.mem_univ _
      have hiCell : i ∈ cellA x (x i) := Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
      have hzRep : z i = z (rep ⟨x i, hi⟩) := (Finset.mem_filter.mp hm).2 i hiCell
      have hpVal : p (x i) = f (x i) := hp (x i) hi
      dsimp only [f] at hpVal
      rw [dif_pos hi] at hpVal
      exact hzRep.trans hpVal.symm
    have hSubM : M ⊆ Finset.univ := Finset.subset_univ M
    have hComplCard : q + 1 - s ≤ (Finset.univ \ M).card := by
      rw [Finset.card_sdiff_of_subset hSubM, Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨T, hTSub, hTCard⟩ := Finset.exists_subset_card_eq hComplCard
    have hTNotMono : ∀ a : ↥A, ∀ b ∈ T, ∃ i ∈ cellA x a.val, z i ≠ b := by
      intro a b hb
      have hbNotM : b ∉ M := (Finset.mem_sdiff.mp (hTSub hb)).2
      by_contra hAllEq
      push_neg at hAllEq
      have hbEqRep : z (rep a) = b := hAllEq (rep a) (hRepMem a)
      have haMono : a ∈ mono := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ a, fun i hi => ?_⟩
        exact (hAllEq i hi).trans hbEqRep.symm
      exact hbNotM (Finset.mem_image.mpr ⟨a, haMono, hbEqRep⟩)
    have hMatch : ∀ a : ↥A, ∃ φ : ↥T → ↥(cellA x a.val),
        Function.Injective φ ∧ ∀ b : ↥T, z (φ b).val ≠ b.val := by
      intro a
      let avA : ↥T → Finset ↥(cellA x a.val) :=
        fun b => Finset.univ.filter (fun u => z u.val ≠ b.val)
      have hHall : ∀ U : Finset ↥T, U.card ≤ (U.biUnion avA).card := by
        intro U
        by_cases hU0 : U.card = 0
        · omega
        · by_cases hU1 : U.card = 1
          · obtain ⟨b0, hb0⟩ := Finset.card_eq_one.mp hU1
            subst hb0
            obtain ⟨i0, hi0, hzi0⟩ := hTNotMono a b0.val b0.property
            have hMem : (⟨i0, hi0⟩ : ↥(cellA x a.val)) ∈ ({b0} : Finset ↥T).biUnion avA := by
              refine Finset.mem_biUnion.mpr ⟨b0, Finset.mem_singleton_self b0, ?_⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzi0⟩
            have hPos : 0 < (({b0} : Finset ↥T).biUnion avA).card :=
              Finset.card_pos.mpr ⟨⟨i0, hi0⟩, hMem⟩
            simp only [Finset.card_singleton]
            omega
          · have hUGt1 : 1 < U.card := by omega
            obtain ⟨b1, hb1, b2, hb2, hb12⟩ := Finset.one_lt_card.mp hUGt1
            have hAllUniv : U.biUnion avA = Finset.univ := by
              ext u
              simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true, avA, Finset.mem_filter,
                true_and]
              by_cases hzu : z u.val = b1.val
              · refine ⟨b2, hb2, ?_⟩
                rw [hzu]
                exact fun hEq => hb12 (Subtype.ext hEq)
              · exact ⟨b1, hb1, hzu⟩
            have hCardCell : q + 1 - s ≤ (cellA x a.val).card :=
              (Finset.mem_filter.mp a.property).2
            have hULeT : U.card ≤ T.card := by
              have hc : U.card ≤ (Finset.univ : Finset ↥T).card := Finset.card_le_univ U
              simpa [Finset.card_univ, Fintype.card_coe] using hc
            rw [hAllUniv, Finset.card_univ, Fintype.card_coe]
            omega
      obtain ⟨φ, hφInj, hφMem⟩ :=
        (Finset.all_card_le_biUnion_card_iff_exists_injective avA).mp hHall
      exact ⟨φ, hφInj, fun b => (Finset.mem_filter.mp (hφMem b)).2⟩
    let φ : ∀ a : ↥A, ↥T → ↥(cellA x a.val) := fun a => (hMatch a).choose
    have hφNe : ∀ (a : ↥A) (b : ↥T), z (φ a b).val ≠ b.val :=
      fun a b => (hMatch a).choose_spec.2 b
    let alt : Fin q → Fin q := fun c =>
      if c.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hAltNe : ∀ c : Fin q, alt c ≠ c := by
      intro c hEq
      dsimp only [alt] at hEq
      by_cases hc0 : c.val = 0
      · rw [if_pos hc0] at hEq
        have hv := congrArg Fin.val hEq
        dsimp at hv
        omega
      · rw [if_neg hc0] at hEq
        have hv := congrArg Fin.val hEq
        dsimp at hv
        omega
    let hitPred : Fin k → Prop := fun i =>
      ∃ ha : x i ∈ A, ∃ b : ↥T, (φ ⟨x i, ha⟩ b).val = i
    let y : Fin k → Fin q := fun i =>
      if h : hitPred i then h.choose_spec.choose.val else alt (z i)
    have hFitsZ : fitsA z y := by
      refine ⟨Equiv.refl (Fin q), fun i hEq => ?_⟩
      change z i = y i at hEq
      dsimp only [y] at hEq
      by_cases h : hitPred i
      · rw [dif_pos h] at hEq
        let ha := h.choose
        let b := h.choose_spec.choose
        have hbEq : (φ ⟨x i, ha⟩ b).val = i := h.choose_spec.choose_spec
        have hzNe := hφNe ⟨x i, ha⟩ b
        rw [hbEq] at hzNe
        exact hzNe hEq
      · rw [dif_neg h] at hEq
        exact hAltNe (z i) hEq.symm
    have hNotFitsX : ¬ fitsA x y := by
      apply (not_fits_iff_obstruction x y).mpr
      have hANe : A.Nonempty := Finset.card_pos.mp (by omega)
      refine ⟨A, T, hANe, by rw [hsEq, hTCard], ?_⟩
      intro a ha b hb
      let i0 : Fin k := (φ ⟨a, ha⟩ ⟨b, hb⟩).val
      have hi0Cell : i0 ∈ cellA x a := (φ ⟨a, ha⟩ ⟨b, hb⟩).property
      have hxi0 : x i0 = a := (Finset.mem_filter.mp hi0Cell).2
      have hHitI0 : hitPred i0 := by
        refine ⟨hxi0 ▸ ha, ⟨b, hb⟩, ?_⟩
        have hSubA : (⟨x i0, hxi0 ▸ ha⟩ : ↥A) = ⟨a, ha⟩ := Subtype.ext hxi0
        rw [hSubA]
      refine ⟨i0, hi0Cell, ?_⟩
      dsimp only [y]
      rw [dif_pos hHitI0]
      let ha' := hHitI0.choose
      let b' := hHitI0.choose_spec.choose
      have hb'Eq : (φ ⟨x i0, ha'⟩ b').val = i0 := hHitI0.choose_spec.choose_spec
      have hSubEq : (⟨x i0, ha'⟩ : ↥A) = ⟨a, ha⟩ := Subtype.ext hxi0
      rw [hSubEq] at hb'Eq
      have hInjA : Function.Injective (φ ⟨a, ha⟩) := (hMatch ⟨a, ha⟩).choose_spec.1
      have hbEqB' : b' = ⟨b, hb⟩ := hInjA (Subtype.ext hb'Eq)
      exact congrArg Subtype.val hbEqB'
    exact hNotFitsX (hImp y hFitsZ)

theorem part2_3308 {q k : Nat} (hq : 2 ≤ q) (x z : Fin k → Fin q) :
    (∀ y, fitsA z y → fitsA x y) ↔
      ∃ p : Equiv.Perm (Fin q), ∀ i, x i ∈ activeA x → z i = p (x i) :=
  ⟨part2_forward hq x z, part2_backward x z⟩

theorem part3_3308 {q k : Nat} (hq : 2 ≤ q) (x z : Fin k → Fin q) :
    (∀ y, fitsA x y ↔ fitsA z y) ↔ coreOfA x = coreOfA z := by
  have hSplit : (∀ y, fitsA x y ↔ fitsA z y) ↔
      (∀ y, fitsA z y → fitsA x y) ∧ (∀ y, fitsA x y → fitsA z y) :=
    ⟨fun h => ⟨fun y hz => (h y).mpr hz, fun y hx => (h y).mp hx⟩,
     fun ⟨h1, h2⟩ y => ⟨h2 y, h1 y⟩⟩
  rw [hSplit, part2_3308 hq x z, part2_3308 hq z x]
  constructor
  · rintro ⟨⟨p1, hp1⟩, ⟨p2, hp2⟩⟩
    have hCellSub1 : ∀ a ∈ activeA x, cellA x a ⊆ cellA z (p1 a) := by
      intro a ha i hi
      have hxi : x i = a := (Finset.mem_filter.mp hi).2
      have hzi : z i = p1 a := by
        rw [hp1 i (hxi ▸ ha), hxi]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hzi⟩
    have hCellSub2 : ∀ b ∈ activeA z, cellA z b ⊆ cellA x (p2 b) := by
      intro b hb i hi
      have hzi : z i = b := (Finset.mem_filter.mp hi).2
      have hxi : x i = p2 b := by
        rw [hp2 i (hzi ▸ hb), hzi]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩
    have hImgSub1 : (activeA x).image p1 ⊆ eligA z (widthA x) := by
      intro b hb
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
      have hc1 : q + 1 - widthA x ≤ (cellA x a).card := (Finset.mem_filter.mp ha).2
      have hc2 : (cellA x a).card ≤ (cellA z (p1 a)).card := Finset.card_le_card (hCellSub1 a ha)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans hc1 hc2⟩
    have hWxLeWz : widthA x ≤ widthA z := by
      have hCard1 : widthA x ≤ (eligA z (widthA x)).card := by
        calc
          widthA x = (activeA x).card := (card_activeA_eq_widthA x).symm
          _ = ((activeA x).image p1).card :=
            (Finset.card_image_of_injective _ p1.injective).symm
          _ ≤ (eligA z (widthA x)).card := Finset.card_le_card hImgSub1
      have hwLeQ : widthA x ≤ q := widthA_le_q x
      have hMem : widthA x ∈ (Finset.range (q + 1)).filter (fun s => s ≤ (eligA z s).card) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hCard1⟩
      exact Finset.le_sup (f := id) hMem
    have hImgSub2 : (activeA z).image p2 ⊆ eligA x (widthA z) := by
      intro a ha
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
      have hc1 : q + 1 - widthA z ≤ (cellA z b).card := (Finset.mem_filter.mp hb).2
      have hc2 : (cellA z b).card ≤ (cellA x (p2 b)).card := Finset.card_le_card (hCellSub2 b hb)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans hc1 hc2⟩
    have hWzLeWx : widthA z ≤ widthA x := by
      have hCard2 : widthA z ≤ (eligA x (widthA z)).card := by
        calc
          widthA z = (activeA z).card := (card_activeA_eq_widthA z).symm
          _ = ((activeA z).image p2).card :=
            (Finset.card_image_of_injective _ p2.injective).symm
          _ ≤ (eligA x (widthA z)).card := Finset.card_le_card hImgSub2
      have hwLeQ : widthA z ≤ q := widthA_le_q z
      have hMem : widthA z ∈ (Finset.range (q + 1)).filter (fun s => s ≤ (eligA x s).card) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hCard2⟩
      exact Finset.le_sup (f := id) hMem
    have hWEq : widthA x = widthA z := le_antisymm hWxLeWz hWzLeWx
    have hImgSubAct : (activeA x).image p1 ⊆ activeA z := by
      change (activeA x).image p1 ⊆ eligA z (widthA z)
      rw [← hWEq]
      exact hImgSub1
    have hImgEqAct : (activeA x).image p1 = activeA z := by
      apply Finset.eq_of_subset_of_card_le hImgSubAct
      rw [Finset.card_image_of_injective _ p1.injective, card_activeA_eq_widthA x,
        card_activeA_eq_widthA z, hWEq]
    have hCellEq : ∀ a ∈ activeA x, cellA x a = cellA z (p1 a) := by
      intro a ha
      have hp1a : p1 a ∈ activeA z := hImgSubAct (Finset.mem_image_of_mem p1 ha)
      obtain ⟨i0, hi0⟩ := activeA_cell_nonempty x ha
      have hi0Z : i0 ∈ cellA z (p1 a) := hCellSub1 a ha hi0
      have hi0X2 : i0 ∈ cellA x (p2 (p1 a)) := hCellSub2 (p1 a) hp1a hi0Z
      have haEq : p2 (p1 a) = a := by
        have h1 : x i0 = a := (Finset.mem_filter.mp hi0).2
        have h2 : x i0 = p2 (p1 a) := (Finset.mem_filter.mp hi0X2).2
        exact h2.symm.trans h1
      refine Finset.Subset.antisymm (hCellSub1 a ha) ?_
      intro i hi
      rw [← haEq]
      exact hCellSub2 (p1 a) hp1a hi
    dsimp only [coreOfA]
    rw [← hImgEqAct, Finset.image_image]
    apply Finset.image_congr
    intro a ha
    exact hCellEq a ha
  · intro hCoreEq
    have hPermFromCore : ∀ (u v : Fin k → Fin q), coreOfA u = coreOfA v →
        ∃ p : Equiv.Perm (Fin q), ∀ i, u i ∈ activeA u → v i = p (u i) := by
      intro u v hEq
      classical
      have hExB : ∀ a ∈ activeA u, ∃ b ∈ activeA v, cellA v b = cellA u a := by
        intro a ha
        have hMem : cellA u a ∈ coreOfA v := hEq ▸ Finset.mem_image_of_mem (cellA u) ha
        exact Finset.mem_image.mp hMem
      let f : Fin q → Fin q := fun a =>
        if ha : a ∈ activeA u then (hExB a ha).choose else a
      have hfSpec : ∀ a (ha : a ∈ activeA u),
          f a ∈ activeA v ∧ cellA v (f a) = cellA u a := by
        intro a ha
        dsimp only [f]
        rw [dif_pos ha]
        exact (hExB a ha).choose_spec
      have hfInj : Set.InjOn f ↑(activeA u) := by
        intro a1 ha1 a2 ha2 hfEq
        have ha1' : a1 ∈ activeA u := ha1
        have ha2' : a2 ∈ activeA u := ha2
        have hc1 := (hfSpec a1 ha1').2
        have hc2 := (hfSpec a2 ha2').2
        have hCellEq : cellA u a1 = cellA u a2 := hc1.symm.trans (hfEq ▸ hc2)
        exact cellA_injOn_activeA u ha1 ha2 hCellEq
      obtain ⟨p, hp⟩ := extend_inj_to_perm (activeA u) f hfInj
      refine ⟨p, fun i hi => ?_⟩
      have hiU : i ∈ cellA u (u i) := Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
      have hiV : i ∈ cellA v (f (u i)) := (hfSpec (u i) hi).2 ▸ hiU
      have hvi : v i = f (u i) := (Finset.mem_filter.mp hiV).2
      exact hvi.trans (hp (u i) hi).symm
    exact ⟨hPermFromCore x z hCoreEq, hPermFromCore z x hCoreEq.symm⟩

end helpers

end PEqualNP.Outside.L_lib_3308_aux

theorem PEqualNP.Outside.L_lib_3308 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (q k : Nat), 2 ≤ q →
  let W := Fin k → Fin q
  let cell := fun (x : W) (a : Fin q) => Finset.univ.filter (fun i => x i = a)
  let eligible := fun (x : W) (s : Nat) =>
    Finset.univ.filter (fun a => q+1-s ≤ (cell x a).card)
  let width := fun (x : W) =>
    ((Finset.range (q+1)).filter (fun s => s ≤ (eligible x s).card)).sup id
  let active := fun (x : W) => eligible x (width x)
  let coreOf := fun (x : W) => (active x).image (cell x)
  let fits := fun (x y : W) => ∃ p : Equiv.Perm (Fin q), ∀ i, p (x i) ≠ y i
  ∀ x z : W, (active x).card = width x ∧
    ((∀ y, fits z y → fits x y) ↔
      ∃ p : Equiv.Perm (Fin q), ∀ i, x i ∈ active x → z i = p (x i)) ∧
    ((∀ y, fits x y ↔ fits z y) ↔ coreOf x = coreOf z) := by
  intro q k hq W cell eligible width active coreOf fits x z
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  have hCell : ∀ (w : W) (a : Fin q), cell w a = PEqualNP.Outside.L_lib_3308_aux.cellA w a := by
    intro w a
    ext i
    simp [cell, PEqualNP.Outside.L_lib_3308_aux.cellA]
  have hElig : ∀ (w : W) (s : Nat), eligible w s = PEqualNP.Outside.L_lib_3308_aux.eligA w s := by
    intro w s
    ext a
    simp [eligible, PEqualNP.Outside.L_lib_3308_aux.eligA, hCell w a]
  have hWidth : ∀ (w : W), width w = PEqualNP.Outside.L_lib_3308_aux.widthA w := by
    intro w
    dsimp only [width, PEqualNP.Outside.L_lib_3308_aux.widthA]
    congr 1
    ext s
    simp [hElig w s]
  have hAct : ∀ (w : W), active w = PEqualNP.Outside.L_lib_3308_aux.activeA w := by
    intro w
    dsimp only [active, PEqualNP.Outside.L_lib_3308_aux.activeA]
    rw [hWidth w, hElig w]
  have hCore : ∀ (w : W), coreOf w = PEqualNP.Outside.L_lib_3308_aux.coreOfA w := by
    intro w
    ext S
    simp only [coreOf, PEqualNP.Outside.L_lib_3308_aux.coreOfA, Finset.mem_image, hAct w]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a, ha, (hCell w a).symm⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a, ha, hCell w a⟩
  rw [hAct x, hWidth x, hCore x, hCore z]
  exact ⟨PEqualNP.Outside.L_lib_3308_aux.card_activeA_eq_widthA x,
    PEqualNP.Outside.L_lib_3308_aux.part2_3308 hq x z,
    PEqualNP.Outside.L_lib_3308_aux.part3_3308 hq x z⟩
