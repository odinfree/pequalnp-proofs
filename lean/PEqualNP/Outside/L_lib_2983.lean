import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2983_aux

private def toZ3 (c : Fin 3) : ZMod 3 := (c.val : ZMod 3)

private lemma toZ3_add (x y : Fin 3) : toZ3 (x + y) = toZ3 x + toZ3 y := by
  fin_cases x <;> fin_cases y <;> decide

private lemma toZ3_eq_iff (x y : Fin 3) : toZ3 x = toZ3 y ↔ x = y := by
  fin_cases x <;> fin_cases y <;> decide

private lemma z3_mul_eq_zero (x y : ZMod 3) : x * y = 0 ↔ x = 0 ∨ y = 0 := by
  rw [← ZMod.val_eq_zero, ← ZMod.val_eq_zero, ← ZMod.val_eq_zero, ZMod.val_mul]
  have hx := x.val_lt
  have hy := y.val_lt
  interval_cases x.val <;> interval_cases y.val <;> simp

open scoped Classical

private lemma z3_prod_ne_zero {α : Type*} (s : Finset α) (f : α → ZMod 3)
    (h : ∀ a ∈ s, f a ≠ 0) : (∏ a ∈ s, f a) ≠ 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    intro h0
    rcases (z3_mul_eq_zero _ _).mp h0 with h1 | h2
    · exact h a (Finset.mem_insert_self _ _) h1
    · exact ih (fun b hb => h b (Finset.mem_insert_of_mem hb)) h2

private lemma z3_neg_one_pow_ne_zero (n : Nat) : ((-1 : ZMod 3) ^ n) ≠ 0 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ]
    intro h0
    rcases (z3_mul_eq_zero _ _).mp h0 with h1 | h2
    · exact ih h1
    · revert h2; decide

private lemma prod_ite_one_zero {α : Type*} (s : Finset α) (P : α → Prop) [DecidablePred P] :
    (∏ a ∈ s, (if P a then (1 : ZMod 3) else 0)) = if ∀ a ∈ s, P a then 1 else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ih]
    by_cases hPa : P a <;> by_cases hPs : ∀ b ∈ s, P b
    · have hall : ∀ b ∈ insert a s, P b := by
        intro b hb
        rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact hPa
        · exact hPs b hb'
      simp [hPa, hPs, hall]
    · have hnot : ¬ ∀ b ∈ insert a s, P b := fun hall =>
        hPs fun b hb => hall b (Finset.mem_insert_of_mem hb)
      simp [hPa, hPs, hnot]
    · have hnot : ¬ ∀ b ∈ insert a s, P b := fun hall =>
        hPa (hall a (Finset.mem_insert_self _ _))
      simp [hPa, hPs, hnot]
    · have hnot : ¬ ∀ b ∈ insert a s, P b := fun hall =>
        hPa (hall a (Finset.mem_insert_self _ _))
      simp [hPa, hPs, hnot]

private lemma sum_sign_superset {α : Type*} [DecidableEq α] (M0 U : Finset α) (hU : U ⊆ M0) :
    (∑ T ∈ M0.powerset, if U ⊆ T then (-1 : ZMod 3) ^ T.card else 0) =
      if U = M0 then (-1 : ZMod 3) ^ M0.card else 0 := by
  by_cases hEq : U = M0
  · subst hEq
    rw [if_pos rfl]
    have hsingle : ∀ T ∈ U.powerset,
        (if U ⊆ T then (-1 : ZMod 3) ^ T.card else 0) =
        if T = U then (-1 : ZMod 3) ^ U.card else 0 := by
      intro T hT
      have hsub : T ⊆ U := Finset.mem_powerset.mp hT
      by_cases hUT : U ⊆ T
      · have : T = U := Finset.Subset.antisymm hsub hUT
        simp [hUT, this]
      · have : T ≠ U := fun h => hUT (h ▸ Finset.Subset.refl _)
        simp [hUT, this]
    rw [Finset.sum_congr rfl hsingle]
    simp [Finset.mem_powerset]
  · rw [if_neg hEq]
    have hne : (M0 \ U).Nonempty := by
      rw [Finset.sdiff_nonempty]
      intro hsub
      exact hEq (Finset.Subset.antisymm hU hsub)
    obtain ⟨u0, hu0⟩ := hne
    have hu0M : u0 ∈ M0 := (Finset.mem_sdiff.mp hu0).1
    have hu0U : u0 ∉ U := (Finset.mem_sdiff.mp hu0).2
    let A0 := M0.powerset.filter (fun T => U ⊆ T ∧ u0 ∉ T)
    let A1 := M0.powerset.filter (fun T => U ⊆ T ∧ u0 ∈ T)
    have hsplit : (∑ T ∈ M0.powerset, if U ⊆ T then (-1 : ZMod 3) ^ T.card else 0) =
        (∑ T ∈ M0.powerset.filter (fun T => U ⊆ T), (-1 : ZMod 3) ^ T.card) := by
      rw [Finset.sum_filter]
    rw [hsplit]
    have hunion : A0 ∪ A1 = M0.powerset.filter (fun T => U ⊆ T) := by
      ext T
      simp only [A0, A1, Finset.mem_union, Finset.mem_filter]
      tauto
    have hdisj : Disjoint A0 A1 := by
      rw [Finset.disjoint_left]
      intro T h0 h1
      simp only [A0, A1, Finset.mem_filter] at h0 h1
      exact h0.2.2 h1.2.2
    rw [← hunion, Finset.sum_union hdisj]
    have hbij : (∑ T ∈ A1, (-1 : ZMod 3) ^ T.card) =
        ∑ T ∈ A0, -((-1 : ZMod 3) ^ T.card) := by
      symm
      refine Finset.sum_bij (fun T _ => insert u0 T) ?_ ?_ ?_ ?_
      · intro T hT
        simp only [A0, A1, Finset.mem_filter, Finset.mem_powerset] at hT ⊢
        refine ⟨Finset.insert_subset hu0M hT.1, ?_, Finset.mem_insert_self _ _⟩
        exact Finset.Subset.trans hT.2.1 (Finset.subset_insert _ _)
      · intro T1 hT1 T2 hT2 heq
        simp only [A0, Finset.mem_filter] at hT1 hT2
        have h1 : (insert u0 T1).erase u0 = T1 := Finset.erase_insert hT1.2.2
        have h2 : (insert u0 T2).erase u0 = T2 := Finset.erase_insert hT2.2.2
        rw [← h1, ← h2, heq]
      · intro T hT
        simp only [A0, A1, Finset.mem_filter, Finset.mem_powerset] at hT ⊢
        refine ⟨T.erase u0, ⟨Finset.Subset.trans (Finset.erase_subset _ _) hT.1, ?_,
          Finset.notMem_erase _ _⟩, Finset.insert_erase hT.2.2⟩
        intro x hx
        exact Finset.mem_erase.mpr ⟨fun hxu => hu0U (hxu ▸ hx), hT.2.1 hx⟩
      · intro T hT
        simp only [A0, Finset.mem_filter] at hT
        rw [Finset.card_insert_of_notMem hT.2.2, pow_succ]
        ring
    rw [hbij, Finset.sum_neg_distrib, add_neg_cancel]

private theorem solve {k m : Nat}
    (a b : Fin k → Fin 3) (p : Fin m → Fin k)
    (E : Finset (Fin m × Fin k))
    (w : Fin k ⊕ Fin m → Bool)
    (hok_w : ∀ e ∈ E,
      (if w (.inl e.2) then b e.2 else a e.2) ≠
      (if w (.inl (p e.1)) then b (p e.1) else a (p e.1)) + (if w (.inr e.1) then 1 else 2))
    (S : Finset (Fin k ⊕ Fin m)) :
    ∃ (F : Finset (Fin k ⊕ Fin m)) (pick : Fin k ⊕ Fin m → Option (Fin m × Fin k)),
      F ⊆ S ∧
      (∀ v ∈ S \ F, ∃ e ∈ E, pick v = some e ∧
        (v = Sum.inl e.2 ∨ v = Sum.inl (p e.1) ∨ v = Sum.inr e.1)) ∧
      (∀ u ∈ S \ F, ∀ v ∈ S \ F, pick u = pick v → u = v) ∧
      ∀ x : Fin k ⊕ Fin m → Bool, ∃ y : Fin k ⊕ Fin m → Bool,
        (∀ e ∈ E,
          (if y (.inl e.2) then b e.2 else a e.2) ≠
          (if y (.inl (p e.1)) then b (p e.1) else a (p e.1)) + (if y (.inr e.1) then 1 else 2)) ∧
        (∀ v, v ∉ S → y v = w v) ∧ (∀ v ∈ F, y v = x v) := by
  let B := Fin k ⊕ Fin m
  let term : (B → Bool) → Fin k → Fin 3 := fun y i => if y (.inl i) then b i else a i
  let center : (B → Bool) → Fin m → Fin 3 := fun y j =>
    term y (p j) + (if y (.inr j) then (1 : Fin 3) else 2)
  let evalBit : (B → Bool) → B → ZMod 3 := fun y v => if y v then 1 else 0
  let bitOpt : (B → Bool) → Option B → ZMod 3 := fun y o =>
    match o with
    | none => 1
    | some v => evalBit y v
  let g : (Fin m × Fin k) → (B → Bool) → ZMod 3 := fun e y =>
    toZ3 (term y e.2) - toZ3 (center y e.1)
  let varOf : (Fin m × Fin k) → Fin 4 → Option B := fun e t =>
    match t with
    | ⟨0, _⟩ => none
    | ⟨1, _⟩ => some (.inl e.2)
    | ⟨2, _⟩ => some (.inl (p e.1))
    | ⟨3, _⟩ => some (.inr e.1)
  let coeffOf : (Fin m × Fin k) → Fin 4 → ZMod 3 := fun e t =>
    match t with
    | ⟨0, _⟩ =>
      (if (.inl e.2 : B) ∈ S then toZ3 (a e.2) else toZ3 (term w e.2)) -
      (if (.inl (p e.1) : B) ∈ S then toZ3 (a (p e.1)) else toZ3 (term w (p e.1))) -
      (if (.inr e.1 : B) ∈ S then (2 : ZMod 3) else toZ3 (if w (.inr e.1) then 1 else 2))
    | ⟨1, _⟩ => if (.inl e.2 : B) ∈ S then toZ3 (b e.2) - toZ3 (a e.2) else 0
    | ⟨2, _⟩ => if (.inl (p e.1) : B) ∈ S then -(toZ3 (b (p e.1)) - toZ3 (a (p e.1))) else 0
    | ⟨3, _⟩ => if (.inr e.1 : B) ∈ S then -(2 : ZMod 3) else 0
  have hg_expand : ∀ (e : Fin m × Fin k) (y : B → Bool), (∀ v, v ∉ S → y v = w v) →
      g e y = ∑ t : Fin 4, coeffOf e t * bitOpt y (varOf e t) := by
    intro e y hagree
    rw [Fin.sum_univ_four]
    dsimp only [g, center, coeffOf, varOf, bitOpt, evalBit]
    rw [toZ3_add]
    have h1 : toZ3 (term y e.2) =
        (if (.inl e.2 : B) ∈ S then toZ3 (a e.2) else toZ3 (term w e.2)) +
        (if (.inl e.2 : B) ∈ S then toZ3 (b e.2) - toZ3 (a e.2) else 0) *
          (if y (.inl e.2) = true then 1 else 0) := by
      by_cases hm1 : (.inl e.2 : B) ∈ S
      · simp only [hm1, ↓reduceIte, term]
        cases y (.inl e.2) <;> simp
      · have hye : y (.inl e.2) = w (.inl e.2) := hagree _ hm1
        simp only [hm1, ↓reduceIte, term, hye, zero_mul, add_zero]
    have h2 : toZ3 (term y (p e.1)) =
        (if (.inl (p e.1) : B) ∈ S then toZ3 (a (p e.1)) else toZ3 (term w (p e.1))) +
        (if (.inl (p e.1) : B) ∈ S then toZ3 (b (p e.1)) - toZ3 (a (p e.1)) else 0) *
          (if y (.inl (p e.1)) = true then 1 else 0) := by
      by_cases hm2 : (.inl (p e.1) : B) ∈ S
      · simp only [hm2, ↓reduceIte, term]
        cases y (.inl (p e.1)) <;> simp
      · have hye : y (.inl (p e.1)) = w (.inl (p e.1)) := hagree _ hm2
        simp only [hm2, ↓reduceIte, term, hye, zero_mul, add_zero]
    have h3 : toZ3 (if y (.inr e.1) = true then 1 else 2) =
        (if (.inr e.1 : B) ∈ S then (2 : ZMod 3) else toZ3 (if w (.inr e.1) = true then 1 else 2)) +
        (if (.inr e.1 : B) ∈ S then (2 : ZMod 3) else 0) *
          (if y (.inr e.1) = true then 1 else 0) := by
      by_cases hm3 : (.inr e.1 : B) ∈ S
      · simp only [hm3, ↓reduceIte]
        cases y (.inr e.1)
        · simp [toZ3]
        · decide
      · have hye : y (.inr e.1) = w (.inr e.1) := hagree _ hm3
        simp only [hm3, ↓reduceIte, hye, zero_mul, add_zero]
    rw [h1, h2, h3]
    by_cases hm2 : (.inl (p e.1) : B) ∈ S <;> by_cases hm3 : (.inr e.1 : B) ∈ S <;>
      simp only [hm2, hm3, ↓reduceIte] <;> ring
  let supp : (E → Fin 4) → Finset B := fun ch =>
    Finset.univ.filter (fun v => ∃ e : E, varOf e.1 (ch e) = some v)
  let wgt : (E → Fin 4) → ZMod 3 := fun ch => ∏ e : E, coeffOf e.1 (ch e)
  have hbit_prod : ∀ (ch : E → Fin 4) (y : B → Bool),
      (∏ e : E, bitOpt y (varOf e.1 (ch e))) = ∏ v ∈ supp ch, evalBit y v := by
    intro ch y
    have hL : (∏ e : E, bitOpt y (varOf e.1 (ch e))) =
        ∏ e : E, (if ∀ v, varOf e.1 (ch e) = some v → y v = true then (1 : ZMod 3) else 0) := by
      refine Finset.prod_congr rfl fun e _ => ?_
      cases hvar : varOf e.1 (ch e) with
      | none => simp [bitOpt]
      | some v => simp [bitOpt, evalBit]
    rw [hL, prod_ite_one_zero]
    dsimp only [evalBit]
    rw [prod_ite_one_zero]
    have hiff : (∀ e ∈ (Finset.univ : Finset E), ∀ v, varOf e.1 (ch e) = some v → y v = true) ↔
        ∀ v ∈ supp ch, y v = true := by
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hall v ⟨e, he⟩ => hall e trivial v he,
        fun hall e _ v he => hall v ⟨e, he⟩⟩
    by_cases hP : ∀ v ∈ supp ch, y v = true
    · rw [if_pos (hiff.mpr hP), if_pos hP]
    · rw [if_neg (fun h => hP (hiff.mp h)), if_neg hP]
  have hsupp_sub : ∀ (ch : E → Fin 4), wgt ch ≠ 0 → supp ch ⊆ S := by
    intro ch hne v hv
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨e, he⟩ := hv
    by_contra hvS
    apply hne
    refine Finset.prod_eq_zero (Finset.mem_univ e) ?_
    have hc0 : coeffOf e.1 (ch e) = 0 := by
      generalize ht : ch e = t
      rw [ht] at he
      fin_cases t
      · simp [varOf] at he
      · simp only [varOf, Option.some.injEq] at he
        subst he; simp [coeffOf, hvS]
      · simp only [varOf, Option.some.injEq] at he
        subst he; simp [coeffOf, hvS]
      · simp only [varOf, Option.some.injEq] at he
        subst he; simp [coeffOf, hvS]
    exact hc0
  let C : Finset B → ZMod 3 := fun M =>
    ∑ ch : E → Fin 4, if supp ch = M then wgt ch else 0
  have hP_expand : ∀ y : B → Bool, (∀ v, v ∉ S → y v = w v) →
      (∏ e : E, g e.1 y) = ∑ M ∈ S.powerset, C M * ∏ v ∈ M, evalBit y v := by
    intro y hagree
    have h1 : (∏ e : E, g e.1 y) =
        ∏ e : E, ∑ t : Fin 4, coeffOf e.1 t * bitOpt y (varOf e.1 t) :=
      Finset.prod_congr rfl fun e _ => hg_expand e.1 y hagree
    rw [h1, Fintype.prod_sum]
    have h2 : (∑ ch : E → Fin 4, ∏ e : E, coeffOf e.1 (ch e) * bitOpt y (varOf e.1 (ch e))) =
        ∑ ch : E → Fin 4, wgt ch * ∏ v ∈ supp ch, evalBit y v := by
      refine Finset.sum_congr rfl fun ch _ => ?_
      rw [Finset.prod_mul_distrib, hbit_prod]
    rw [h2]
    have h3 : (∑ ch : E → Fin 4, wgt ch * ∏ v ∈ supp ch, evalBit y v) =
        ∑ ch ∈ Finset.univ.filter (fun ch : E → Fin 4 => supp ch ⊆ S),
          wgt ch * ∏ v ∈ supp ch, evalBit y v := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro ch _ hnot
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      have hw0 : wgt ch = 0 := by
        by_contra hne
        exact hnot (hsupp_sub ch hne)
      rw [hw0, zero_mul]
    rw [h3]
    have h4 : (∑ M ∈ S.powerset, C M * ∏ v ∈ M, evalBit y v) =
        ∑ M ∈ S.powerset, ∑ ch ∈ (Finset.univ.filter (fun ch : E → Fin 4 => supp ch ⊆ S)).filter
            (fun ch => supp ch = M), wgt ch * ∏ v ∈ supp ch, evalBit y v := by
      refine Finset.sum_congr rfl fun M hM => ?_
      have hMS : M ⊆ S := Finset.mem_powerset.mp hM
      dsimp only [C]
      rw [Finset.sum_mul]
      simp_rw [ite_mul, zero_mul]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun ch hch => ?_
      · ext ch
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => ⟨h ▸ hMS, h⟩, fun h => h.2⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hch
        rw [hch.2]
    rw [h4, Finset.sum_fiberwise_of_maps_to]
    intro ch hch
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hch
    exact Finset.mem_powerset.mpr hch
  have hPw_ne : (∏ e : E, g e.1 w) ≠ 0 := by
    refine z3_prod_ne_zero Finset.univ _ fun e _ => ?_
    intro h0
    have heq : toZ3 (term w e.1.2) = toZ3 (center w e.1.1) := sub_eq_zero.mp h0
    exact hok_w e.1 e.2 ((toZ3_eq_iff _ _).mp heq)
  let NZ := S.powerset.filter (fun M => C M ≠ 0)
  have hNZ : NZ.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hPw_ne
    rw [hP_expand w (fun _ _ => rfl)]
    refine Finset.sum_eq_zero fun M hM => ?_
    have hCM : C M = 0 := by
      by_contra hne
      have hmem : M ∈ NZ := Finset.mem_filter.mpr ⟨hM, hne⟩
      rw [hempty] at hmem
      exact Finset.notMem_empty _ hmem
    rw [hCM, zero_mul]
  obtain ⟨M0, hM0_mem, hM0_max⟩ := Finset.exists_max_image NZ Finset.card hNZ
  have hM0_sub : M0 ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hM0_mem).1
  have hCM0_ne : C M0 ≠ 0 := (Finset.mem_filter.mp hM0_mem).2
  have hC_zero_sup : ∀ M ∈ S.powerset, M0 ⊆ M → M ≠ M0 → C M = 0 := by
    intro M hM hsub hne
    by_contra hCM
    have hM_nz : M ∈ NZ := Finset.mem_filter.mpr ⟨hM, hCM⟩
    have hle := hM0_max M hM_nz
    have hlt : M0.card < M.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne.symm⟩)
    omega
  have hex_ch : ∃ ch : E → Fin 4, supp ch = M0 := by
    by_contra hno
    push_neg at hno
    apply hCM0_ne
    dsimp only [C]
    refine Finset.sum_eq_zero fun ch _ => ?_
    rw [if_neg (hno ch)]
  obtain ⟨ch0, hch0⟩ := hex_ch
  let F : Finset B := S \ M0
  have hSF : S \ F = M0 := Finset.sdiff_sdiff_eq_self hM0_sub
  let pick : B → Option (Fin m × Fin k) := fun v =>
    if hex : ∃ e : E, varOf e.1 (ch0 e) = some v then some (Classical.choose hex).1 else none
  refine ⟨F, pick, Finset.sdiff_subset, ?_, ?_, ?_⟩
  · intro v hv
    rw [hSF, ← hch0] at hv
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    dsimp only [pick]
    rw [dif_pos hv]
    set e := Classical.choose hv
    have hev : varOf e.1 (ch0 e) = some v := Classical.choose_spec hv
    refine ⟨e.1, e.2, rfl, ?_⟩
    generalize ht : ch0 e = t
    rw [ht] at hev
    fin_cases t
    · simp [varOf] at hev
    · simp only [varOf, Option.some.injEq] at hev; left; exact hev.symm
    · simp only [varOf, Option.some.injEq] at hev; right; left; exact hev.symm
    · simp only [varOf, Option.some.injEq] at hev; right; right; exact hev.symm
  · intro u hu v hv heq
    rw [hSF, ← hch0] at hu hv
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    dsimp only [pick] at heq
    rw [dif_pos hu, dif_pos hv] at heq
    have he1 : (Classical.choose hu).1 = (Classical.choose hv).1 := Option.some.inj heq
    have he : Classical.choose hu = Classical.choose hv := Subtype.ext he1
    have hsu := Classical.choose_spec hu
    have hsv := Classical.choose_spec hv
    rw [he] at hsu
    exact Option.some.inj (hsu.symm.trans hsv)
  · intro x
    let yT : Finset B → B → Bool := fun T v =>
      if v ∈ M0 then decide (v ∈ T) else if v ∈ F then x v else w v
    have hyT_out : ∀ T v, v ∉ S → yT T v = w v := by
      intro T v hv
      have h1 : v ∉ M0 := fun h => hv (hM0_sub h)
      have h2 : v ∉ F := fun h => hv (Finset.sdiff_subset h)
      simp [yT, h1, h2]
    have hyT_F : ∀ T, ∀ v ∈ F, yT T v = x v := by
      intro T v hv
      have h1 : v ∉ M0 := (Finset.mem_sdiff.mp hv).2
      simp [yT, h1, hv]
    have hsum_val : (∑ T ∈ M0.powerset, (-1 : ZMod 3) ^ T.card * ∏ e : E, g e.1 (yT T)) =
        C M0 * (-1 : ZMod 3) ^ M0.card := by
      have hstep1 : (∑ T ∈ M0.powerset, (-1 : ZMod 3) ^ T.card * ∏ e : E, g e.1 (yT T)) =
          ∑ T ∈ M0.powerset, ∑ M ∈ S.powerset,
            (-1 : ZMod 3) ^ T.card * (C M * ∏ v ∈ M, evalBit (yT T) v) := by
        refine Finset.sum_congr rfl fun T _ => ?_
        rw [hP_expand (yT T) (hyT_out T), Finset.mul_sum]
      rw [hstep1, Finset.sum_comm]
      have hinner : ∀ M ∈ S.powerset,
          (∑ T ∈ M0.powerset, (-1 : ZMod 3) ^ T.card * (C M * ∏ v ∈ M, evalBit (yT T) v)) =
          if M = M0 then C M0 * (-1 : ZMod 3) ^ M0.card else 0 := by
        intro M hM
        have hMS : M ⊆ S := Finset.mem_powerset.mp hM
        have hsplitM : ∀ T ∈ M0.powerset,
            (∏ v ∈ M, evalBit (yT T) v) =
            (∏ v ∈ M \ M0, evalBit x v) * (if M ∩ M0 ⊆ T then 1 else 0) := by
          intro T _
          have hdisj : Disjoint (M \ M0) (M ∩ M0) := Finset.disjoint_sdiff_inter M M0
          have hunion : (M \ M0) ∪ (M ∩ M0) = M := Finset.sdiff_union_inter M M0
          conv_lhs => rw [← hunion]
          rw [Finset.prod_union hdisj]
          congr 1
          · refine Finset.prod_congr rfl fun v hv => ?_
            have hvF : v ∈ F := Finset.mem_sdiff.mpr ⟨hMS (Finset.mem_sdiff.mp hv).1,
              (Finset.mem_sdiff.mp hv).2⟩
            simp [evalBit, hyT_F T v hvF]
          · have h2 : (∏ v ∈ M ∩ M0, evalBit (yT T) v) =
                ∏ v ∈ M ∩ M0, (if v ∈ T then (1 : ZMod 3) else 0) := by
              refine Finset.prod_congr rfl fun v hv => ?_
              have hvM0 : v ∈ M0 := (Finset.mem_inter.mp hv).2
              simp [evalBit, yT, hvM0]
            rw [h2, prod_ite_one_zero]
            congr 1
        have hrew : (∑ T ∈ M0.powerset, (-1 : ZMod 3) ^ T.card * (C M * ∏ v ∈ M, evalBit (yT T) v)) =
            C M * (∏ v ∈ M \ M0, evalBit x v) *
              ∑ T ∈ M0.powerset, if M ∩ M0 ⊆ T then (-1 : ZMod 3) ^ T.card else 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun T hT => ?_
          rw [hsplitM T hT]
          by_cases hsub : M ∩ M0 ⊆ T <;> simp [hsub] <;> ring
        rw [hrew, sum_sign_superset M0 (M ∩ M0) Finset.inter_subset_right]
        by_cases hEq : M = M0
        · subst hEq
          simp
        · rw [if_neg hEq]
          by_cases hsub : M ∩ M0 = M0
          · have hM0M : M0 ⊆ M := Finset.inter_eq_right.mp hsub
            rw [hC_zero_sup M hM hM0M hEq, zero_mul, zero_mul]
          · rw [if_neg hsub, mul_zero]
      rw [Finset.sum_congr rfl hinner]
      simp [Finset.mem_powerset, hM0_sub]
    have hsum_ne : (∑ T ∈ M0.powerset, (-1 : ZMod 3) ^ T.card * ∏ e : E, g e.1 (yT T)) ≠ 0 := by
      rw [hsum_val]
      intro h0
      rcases (z3_mul_eq_zero _ _).mp h0 with h1 | h2
      · exact hCM0_ne h1
      · exact z3_neg_one_pow_ne_zero M0.card h2
    have hexT : ∃ T ∈ M0.powerset, (∏ e : E, g e.1 (yT T)) ≠ 0 := by
      by_contra hall
      push_neg at hall
      apply hsum_ne
      refine Finset.sum_eq_zero fun T hT => ?_
      rw [hall T hT, mul_zero]
    obtain ⟨T, _, hPT⟩ := hexT
    refine ⟨yT T, ?_, hyT_out T, hyT_F T⟩
    intro e heE heq
    apply hPT
    refine Finset.prod_eq_zero (Finset.mem_univ (⟨e, heE⟩ : E)) ?_
    dsimp only [g, center, term]
    rw [heq, sub_self]

private lemma mem_sdiff_of_inst {α : Type*} (D1 D2 : DecidableEq α) (s t : Finset α) {x : α}
    (h : x ∈ @SDiff.sdiff (Finset α) (@Finset.instSDiff α D1) s t) :
    x ∈ @SDiff.sdiff (Finset α) (@Finset.instSDiff α D2) s t := by
  rw [@Finset.mem_sdiff α D2]
  exact (@Finset.mem_sdiff α D1 _ _ _).mp h

private lemma ite_bool_eq {α : Type*} (b : Bool) (d1 d2 : Decidable (b = true)) (x y : α) :
    @ite α (b = true) d1 x y = @ite α (b = true) d2 x y := by
  cases b <;> simp

private theorem main :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ∀ (k m : Nat),
      let I := Fin k
      let J := Fin m
      let C := Fin 3
      let B := Sum I J
      ∀ (a b : I → C) (N : J → Finset I) (p : J → I), (∀ j, p j ∈ N j) →
        let term := fun (w : B → Bool) (i : I) => if w (.inl i) then b i else a i
        let center := fun (w : B → Bool) (j : J) =>
          term w (p j) + (if w (.inr j) then (1 : C) else 2)
        let E := (Finset.univ : Finset (J × I)).filter (fun e => e.2 ∈ N e.1 ∧ e.2 ≠ p e.1)
        let ok := fun (w : B → Bool) => ∀ e ∈ E, term w e.2 ≠ center w e.1
        ∀ (w : B → Bool), ok w → ∀ (S : Finset B), (∀ i, Sum.inl i ∈ S → a i ≠ b i) →
          ∃ (F : Finset B) (pick : B → Option (J × I)), F ⊆ S ∧
            (∀ v ∈ S \ F, ∃ e ∈ E, pick v = some e ∧
              (v = Sum.inl e.2 ∨ v = Sum.inl (p e.1) ∨ v = Sum.inr e.1)) ∧
            (∀ u ∈ S \ F, ∀ v ∈ S \ F, pick u = pick v → u = v) ∧
            ∀ x : B → Bool, ∃ y : B → Bool, ok y ∧
              (∀ v, v ∉ S → y v = w v) ∧ (∀ v ∈ F, y v = x v) := by
  intro k m
  dsimp only
  intro a b N p _ w hok_w S _
  let E_let : Finset (Fin m × Fin k) :=
    @Finset.filter (Fin m × Fin k) (fun e => e.2 ∈ N e.1 ∧ e.2 ≠ p e.1)
      (fun e => Classical.propDecidable _)
      (@Finset.univ (Fin m × Fin k) (@instFintypeProd (Fin m) (Fin k) (Fin.fintype m) (Fin.fintype k)))
  have hok_w' : ∀ e ∈ E_let,
      (if w (.inl e.2) then b e.2 else a e.2) ≠
      (if w (.inl (p e.1)) then b (p e.1) else a (p e.1)) + (if w (.inr e.1) then 1 else 2) := by
    intro e he
    have h := hok_w e he
    rw [ite_bool_eq (w (.inl e.2)) _ (Classical.propDecidable _),
        ite_bool_eq (w (.inl (p e.1))) _ (Classical.propDecidable _),
        ite_bool_eq (w (.inr e.1)) _ (Classical.propDecidable _)]
    exact h
  obtain ⟨F, pick, hFS, hpick_mem, hpick_inj, hcomp⟩ := solve a b p E_let w hok_w' S
  refine ⟨F, pick, hFS, ?_, ?_, ?_⟩
  · intro v hv
    exact hpick_mem v (mem_sdiff_of_inst _ _ S F hv)
  · intro u hu v hv heq
    exact hpick_inj u (mem_sdiff_of_inst _ _ S F hu) v (mem_sdiff_of_inst _ _ S F hv) heq
  · intro x
    obtain ⟨y, hy_ok, hy_out, hy_F⟩ := hcomp x
    refine ⟨y, ?_, hy_out, hy_F⟩
    intro e he
    have h := hy_ok e he
    rw [ite_bool_eq (y (.inl e.2)) (Classical.propDecidable _) _,
        ite_bool_eq (y (.inl (p e.1))) (Classical.propDecidable _) _,
        ite_bool_eq (y (.inr e.1)) (Classical.propDecidable _) _]
    exact h

end PEqualNP.Outside.L_lib_2983_aux

theorem PEqualNP.Outside.L_lib_2983 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (k m : Nat),
  let I := Fin k
  let J := Fin m
  let C := Fin 3
  let B := Sum I J
  ∀ (a b : I → C) (N : J → Finset I) (p : J → I), (∀ j, p j ∈ N j) →
    let term := fun (w : B → Bool) (i : I) => if w (.inl i) then b i else a i
    let center := fun (w : B → Bool) (j : J) =>
      term w (p j) + (if w (.inr j) then (1 : C) else 2)
    let E := (Finset.univ : Finset (J × I)).filter (fun e => e.2 ∈ N e.1 ∧ e.2 ≠ p e.1)
    let ok := fun (w : B → Bool) => ∀ e ∈ E, term w e.2 ≠ center w e.1
    ∀ (w : B → Bool), ok w → ∀ (S : Finset B), (∀ i, Sum.inl i ∈ S → a i ≠ b i) →
      ∃ (F : Finset B) (pick : B → Option (J × I)), F ⊆ S ∧
        (∀ v ∈ S \ F, ∃ e ∈ E, pick v = some e ∧
          (v = Sum.inl e.2 ∨ v = Sum.inl (p e.1) ∨ v = Sum.inr e.1)) ∧
        (∀ u ∈ S \ F, ∀ v ∈ S \ F, pick u = pick v → u = v) ∧
        ∀ x : B → Bool, ∃ y : B → Bool, ok y ∧
          (∀ v, v ∉ S → y v = w v) ∧ (∀ v ∈ F, y v = x v) :=
  PEqualNP.Outside.L_lib_2983_aux.main
