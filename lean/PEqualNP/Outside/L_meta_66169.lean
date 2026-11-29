import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66169_aux

open Classical

private lemma decide_inst_eq (P : Prop) (d1 d2 : Decidable P) : @decide P d1 = @decide P d2 := by
  cases d1 <;> cases d2
  · rfl
  · contradiction
  · contradiction
  · rfl

private lemma univ_filter_eq {α : Type*} {f1 f2 : Fintype α} {p1 p2 : α → Prop}
    {d1 : DecidablePred p1} {d2 : DecidablePred p2}
    (hp : ∀ x : α, p1 x ↔ p2 x) :
    @Finset.filter α p1 d1 (@Finset.univ α f1) = @Finset.filter α p2 d2 (@Finset.univ α f2) := by
  ext x
  simp only [Finset.mem_filter, @Finset.mem_univ α f1, @Finset.mem_univ α f2, true_and]
  exact hp x

private lemma sup_congr_eq {α β : Type*} [SemilatticeSup β] [OrderBot β]
    {s1 s2 : Finset α} {f1 f2 : α → β} (hs : s1 = s2) (hf : ∀ x ∈ s1, f1 x = f2 x) :
    s1.sup f1 = s2.sup f2 := by
  subst hs
  exact Finset.sup_congr rfl hf

private lemma sum_congr_eq {α β : Type*} [AddCommMonoid β]
    {s1 s2 : Finset α} {f1 f2 : α → β} (hs : s1 = s2) (hf : ∀ x ∈ s1, f1 x = f2 x) :
    s1.sum f1 = s2.sum f2 := by
  subst hs
  exact Finset.sum_congr rfl hf

private lemma card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun a => ¬ p a)).card = s.card := by
  have h := Finset.sum_filter_add_sum_filter_not (s := s) (p := p) (f := fun _ => (1 : Nat))
  simpa using h

private lemma nat_mix_bound (N M t : Nat) (hMN : M ≤ N) (hMt : M ≤ t) (htN : t ≤ N) :
    N * N ≤ t * (2 * N - M) + (N - t) * (N - M) := by
  have hM2 : M ≤ 2 * N := by omega
  zify [hMN, htN, hM2]
  nlinarith

private lemma list_getD_eq_getElem {α : Type*} (L : List α) (k : Nat) (hk : k < L.length) (d0 : α) :
    L.getD k d0 = L[k] := by
  induction L generalizing k with
  | nil => cases hk
  | cons a tl ih =>
    cases k with
    | zero => rfl
    | succ k' => exact ih k' (Nat.lt_of_succ_lt_succ hk)

private def distAux (n q : Nat) (x z : Fin n → Fin q) : Nat :=
  ((Finset.univ : Finset (Fin n)).filter (fun v => x v ≠ z v)).card

private lemma distAux_self (n q : Nat) (x : Fin n → Fin q) : distAux n q x x = 0 := by
  simp [distAux]

private lemma distAux_comm (n q : Nat) (x y : Fin n → Fin q) :
    distAux n q x y = distAux n q y x := by
  unfold distAux
  congr 1
  ext v
  simp [ne_comm]

private lemma distAux_triangle (n q : Nat) (x y z : Fin n → Fin q) :
    distAux n q x z ≤ distAux n q x y + distAux n q y z := by
  unfold distAux
  have hsub : (Finset.univ : Finset (Fin n)).filter (fun v => x v ≠ z v) ⊆
      (Finset.univ : Finset (Fin n)).filter (fun v => x v ≠ y v) ∪
      (Finset.univ : Finset (Fin n)).filter (fun v => y v ≠ z v) := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hv ⊢
    by_cases hxy : x v = y v
    · right; intro hyz; exact hv (hxy.trans hyz)
    · left; exact hxy
  exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)

private lemma hamming_geodesic (n q r : Nat) (x y : Fin n → Fin q)
    (hxy : distAux n q x y ≤ 2 * r) :
    ∃ z : Fin n → Fin q, distAux n q x z ≤ r ∧ distAux n q y z ≤ r := by
  let D : Finset (Fin n) := (Finset.univ : Finset (Fin n)).filter (fun v => x v ≠ y v)
  have hD_card : D.card = distAux n q x y := rfl
  obtain ⟨A, hAD, hA_card⟩ := Finset.exists_subset_card_eq (s := D) (n := min r D.card)
    (Nat.min_le_right r D.card)
  let z : Fin n → Fin q := fun v => if v ∈ A then y v else x v
  refine ⟨z, ?_, ?_⟩
  · have hfxz : (Finset.univ : Finset (Fin n)).filter (fun v => x v ≠ z v) = A := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, z]
      by_cases hv : v ∈ A
      · simp only [hv, ↓reduceIte, iff_true]
        have hvD : v ∈ D := hAD hv
        simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hvD
        exact hvD
      · simp [hv]
    unfold distAux
    rw [hfxz, hA_card]
    exact Nat.min_le_left r D.card
  · have hfyz : (Finset.univ : Finset (Fin n)).filter (fun v => y v ≠ z v) = D \ A := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, D, z]
      by_cases hv : v ∈ A
      · simp [hv]
      · simp [hv, ne_comm]
    unfold distAux
    rw [hfyz, Finset.card_sdiff_of_subset hAD, hA_card, hD_card]
    omega

private def modAdd (q : Nat) (_hq : 2 ≤ q) (a b : Fin q) : Fin q :=
  ⟨if a.val + b.val < q then a.val + b.val else a.val + b.val - q, by
    have ha := a.isLt; have hb := b.isLt; split_ifs <;> omega⟩

private def modSub (q : Nat) (_hq : 2 ≤ q) (a b : Fin q) : Fin q :=
  ⟨if b.val ≤ a.val then a.val - b.val else a.val + q - b.val, by
    have ha := a.isLt; have hb := b.isLt; split_ifs <;> omega⟩

private lemma modSub_invol (q : Nat) (hq : 2 ≤ q) (z s : Fin q) :
    modSub q hq z (modSub q hq z s) = s := by
  ext
  simp only [modSub]
  have hz := z.isLt; have hs := s.isLt
  split_ifs <;> omega

private lemma modAdd_eq_iff (q : Nat) (hq : 2 ≤ q) (s x z : Fin q) :
    modAdd q hq x s = z ↔ x = modSub q hq z s := by
  constructor
  · intro h
    have hv := congrArg Fin.val h
    ext
    simp only [modAdd, modSub] at hv ⊢
    have hs := s.isLt; have hx := x.isLt; have hz := z.isLt
    split_ifs at hv ⊢ <;> omega
  · intro h
    subst h
    ext
    simp only [modAdd, modSub]
    have hs := s.isLt; have hz := z.isLt
    split_ifs <;> omega

private def shiftW (n q : Nat) (hq : 2 ≤ q) (sh x : Fin n → Fin q) : Fin n → Fin q :=
  fun v => modAdd q hq (x v) (sh v)

private def dualW (n q : Nat) (hq : 2 ≤ q) (z sh : Fin n → Fin q) : Fin n → Fin q :=
  fun v => modSub q hq (z v) (sh v)

private lemma dualW_invol (n q : Nat) (hq : 2 ≤ q) (z sh : Fin n → Fin q) :
    dualW n q hq z (dualW n q hq z sh) = sh := by
  funext v
  exact modSub_invol q hq (z v) (sh v)

private lemma distAux_shiftW (n q : Nat) (hq : 2 ≤ q) (sh x z : Fin n → Fin q) :
    distAux n q (shiftW n q hq sh x) z = distAux n q x (dualW n q hq z sh) := by
  unfold distAux shiftW dualW
  congr 1
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact not_congr (modAdd_eq_iff q hq (sh v) (x v) (z v))

private lemma card_shift_hits (n q r : Nat) (hq : 2 ≤ q) (C : Finset (Fin n → Fin q))
    (z0 : Fin n → Fin q) :
    ((Finset.univ : Finset (Fin n → Fin q)).filter
      (fun sh => ∃ x ∈ C, distAux n q (shiftW n q hq sh x) z0 ≤ r)).card =
    ((Finset.univ : Finset (Fin n → Fin q)).filter
      (fun w => ∃ x ∈ C, distAux n q x w ≤ r)).card := by
  apply Finset.card_bij (fun sh _ => dualW n q hq z0 sh)
  · intro sh hsh
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hsh ⊢
    rcases hsh with ⟨x, hx, hd⟩
    exact ⟨x, hx, by rwa [← distAux_shiftW n q hq sh x z0]⟩
  · intro sh1 _ sh2 _ h
    have := congrArg (dualW n q hq z0) h
    simpa [dualW_invol] using this
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    refine ⟨dualW n q hq z0 w, ?_, dualW_invol n q hq z0 w⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hw with ⟨x, hx, hd⟩
    refine ⟨x, hx, ?_⟩
    rw [distAux_shiftW n q hq, dualW_invol]
    exact hd

private def avoidVal (q : Nat) (_hq : 2 ≤ q) (a : Fin q) (t : Fin (q - 1)) : Fin q :=
  ⟨if t.val < a.val then t.val else t.val + 1, by
    have ha := a.isLt; have ht := t.isLt; split_ifs <;> omega⟩

private def unavoidVal (q : Nat) (a b : Fin q) (hne : a ≠ b) : Fin (q - 1) :=
  ⟨if b.val < a.val then b.val else b.val - 1, by
    have ha := a.isLt; have hb := b.isLt; have hv := Fin.val_ne_of_ne hne
    split_ifs <;> omega⟩

private lemma avoidVal_ne (q : Nat) (hq : 2 ≤ q) (a : Fin q) (t : Fin (q - 1)) :
    a ≠ avoidVal q hq a t := by
  intro h
  have hv := congrArg Fin.val h
  simp only [avoidVal] at hv
  have ha := a.isLt; have ht := t.isLt
  split_ifs at hv <;> omega

private lemma avoid_unavoid (q : Nat) (hq : 2 ≤ q) (a b : Fin q) (hne : a ≠ b) :
    avoidVal q hq a (unavoidVal q a b hne) = b := by
  ext
  simp only [avoidVal, unavoidVal]
  have ha := a.isLt; have hb := b.isLt; have hv := Fin.val_ne_of_ne hne
  split_ifs <;> omega

private lemma avoidVal_inj (q : Nat) (hq : 2 ≤ q) (a : Fin q) {t1 t2 : Fin (q - 1)}
    (h : avoidVal q hq a t1 = avoidVal q hq a t2) : t1 = t2 := by
  have hv := congrArg Fin.val h
  ext
  simp only [avoidVal] at hv
  split_ifs at hv <;> omega

private lemma card_support_eq (n q : Nat) (hq : 2 ≤ q) (x : Fin n → Fin q) (S : Finset (Fin n)) :
    ((Finset.univ : Finset (Fin n → Fin q)).filter
      (fun z => (Finset.univ : Finset (Fin n)).filter (fun v => x v ≠ z v) = S)).card =
      (q - 1) ^ S.card := by
  have hbij : ((Finset.univ : Finset (Fin n → Fin q)).filter
      (fun z => (Finset.univ : Finset (Fin n)).filter (fun v => x v ≠ z v) = S)).card =
      (Finset.univ : Finset (S → Fin (q - 1))).card := by
    symm
    apply Finset.card_bij (fun (g : S → Fin (q - 1)) _ =>
      fun v => if hv : v ∈ S then avoidVal q hq (x v) (g ⟨v, hv⟩) else x v)
    · intro g _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hv : v ∈ S
      · simp [hv, avoidVal_ne q hq (x v) (g ⟨v, hv⟩)]
      · simp [hv]
    · intro g1 _ g2 _ h
      funext ⟨v, hv⟩
      have hv_eq := congrFun h v
      simp only [hv, ↓reduceDIte] at hv_eq
      exact avoidVal_inj q hq (x v) hv_eq
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      have hmem : ∀ v ∈ S, x v ≠ z v := by
        intro v hv
        rw [← hz] at hv
        exact (Finset.mem_filter.mp hv).2
      refine ⟨fun u => unavoidVal q (x u.1) (z u.1) (hmem u.1 u.2), Finset.mem_univ _, ?_⟩
      funext v
      by_cases hv : v ∈ S
      · simp only [hv, ↓reduceDIte]
        exact avoid_unavoid q hq (x v) (z v) (hmem v hv)
      · simp only [hv, ↓reduceDIte]
        by_contra hne
        have : v ∈ S := by
          rw [← hz]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hne⟩
        exact hv this
  rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]

private lemma card_sphere_eq (n q j : Nat) (hq : 2 ≤ q) (x : Fin n → Fin q) :
    ((Finset.univ : Finset (Fin n → Fin q)).filter (fun z => distAux n q x z = j)).card =
      Nat.choose n j * (q - 1) ^ j := by
  have hpart : (Finset.univ : Finset (Fin n → Fin q)).filter (fun z => distAux n q x z = j) =
      (Finset.powersetCard j (Finset.univ : Finset (Fin n))).biUnion
        (fun S => (Finset.univ : Finset (Fin n → Fin q)).filter
          (fun z => (Finset.univ : Finset (Fin n)).filter (fun v => x v ≠ z v) = S)) := by
    ext z
    simp [distAux, Finset.mem_powersetCard]
  rw [hpart, Finset.card_biUnion]
  · have hsum : ∑ S ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
        ((Finset.univ : Finset (Fin n → Fin q)).filter
          (fun z => (Finset.univ : Finset (Fin n)).filter (fun v => x v ≠ z v) = S)).card =
        ∑ S ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)), (q - 1) ^ j := by
      refine Finset.sum_congr rfl (fun S hS => ?_)
      rw [card_support_eq n q hq x S, (Finset.mem_powersetCard.mp hS).2]
    rw [hsum, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
  · intro S1 _ S2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz1 hz2
    exact hne (hz1.symm.trans hz2)

private lemma card_ball_eq_vol (n q r : Nat) (hq : 2 ≤ q) (x : Fin n → Fin q) :
    ((Finset.univ : Finset (Fin n → Fin q)).filter (fun z => distAux n q x z ≤ r)).card =
      (Finset.range (r + 1)).sum (fun j => Nat.choose n j * (q - 1) ^ j) := by
  have hpart : (Finset.univ : Finset (Fin n → Fin q)).filter (fun z => distAux n q x z ≤ r) =
      (Finset.range (r + 1)).biUnion
        (fun j => (Finset.univ : Finset (Fin n → Fin q)).filter (fun z => distAux n q x z = j)) := by
    ext z
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨distAux n q x z, Nat.lt_succ_of_le h, rfl⟩,
      fun ⟨j, hj, heq⟩ => by omega⟩
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl (fun j _ => card_sphere_eq n q j hq x)
  · intro j1 _ j2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz1 hz2
    exact hne (hz1.symm.trans hz2)

private def anchoredAux (n q : Nat) (G : SimpleGraph (Sum (Fin q) (Fin n))) : Prop :=
  ∀ a b : Fin q, a ≠ b → G.Adj (Sum.inl a) (Sum.inl b)

private noncomputable def wordsAux (n q : Nat) (G : SimpleGraph (Sum (Fin q) (Fin n))) :
    Finset (Fin n → Fin q) :=
  (Finset.univ : Finset (Fin n → Fin q)).filter (fun z =>
    ∀ u v, G.Adj u v → Sum.elim (id : Fin q → Fin q) z u ≠ Sum.elim id z v)

private noncomputable def scoreAux (n q : Nat) (G : SimpleGraph (Sum (Fin q) (Fin n)))
    (x : Fin n → Fin q) : ℚ :=
  (wordsAux n q G).sum (fun z => (2 : ℚ) ^ (n - distAux n q x z))

private def emptyGraph (n q : Nat) : SimpleGraph (Sum (Fin q) (Fin n)) where
  Adj u v :=
    (∃ a b : Fin q, u = Sum.inl a ∧ v = Sum.inl b ∧ a ≠ b) ∨
    (∃ (a : Fin q) (i : Fin n), i.val = 0 ∧
      ((u = Sum.inl a ∧ v = Sum.inr i) ∨ (u = Sum.inr i ∧ v = Sum.inl a)))
  symm := ⟨by
    intro u v h
    rcases h with ⟨a, b, rfl, rfl, hne⟩ | ⟨a, i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · left; exact ⟨b, a, rfl, rfl, hne.symm⟩
    · right; exact ⟨a, i, hi, Or.inr ⟨rfl, rfl⟩⟩
    · right; exact ⟨a, i, hi, Or.inl ⟨rfl, rfl⟩⟩⟩
  loopless := ⟨by
    intro u h
    rcases h with ⟨a, b, hu, hv, hne⟩ | ⟨a, i, _, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
    · exact hne (Sum.inl.inj (hu.symm.trans hv))
    · cases hu.symm.trans hv
    · cases hu.symm.trans hv⟩

private lemma emptyGraph_anchored (n q : Nat) : anchoredAux n q (emptyGraph n q) := by
  intro a b hne
  left
  exact ⟨a, b, rfl, rfl, hne⟩

private lemma emptyGraph_words (n q : Nat) (hn : 0 < n) :
    wordsAux n q (emptyGraph n q) = ∅ := by
  ext z
  simp only [wordsAux, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hz
    let i0 : Fin n := ⟨0, hn⟩
    have hadj : (emptyGraph n q).Adj (Sum.inl (z i0)) (Sum.inr i0) := by
      right; exact ⟨z i0, i0, rfl, Or.inl ⟨rfl, rfl⟩⟩
    have hbad := hz (Sum.inl (z i0)) (Sum.inr i0) hadj
    simp at hbad
  · intro hz
    simp at hz

private def pinGraph (n q : Nat) (z0 : Fin n → Fin q) : SimpleGraph (Sum (Fin q) (Fin n)) where
  Adj u v :=
    (∃ a b : Fin q, u = Sum.inl a ∧ v = Sum.inl b ∧ a ≠ b) ∨
    (∃ (a : Fin q) (i : Fin n), a ≠ z0 i ∧
      ((u = Sum.inl a ∧ v = Sum.inr i) ∨ (u = Sum.inr i ∧ v = Sum.inl a)))
  symm := ⟨by
    intro u v h
    rcases h with ⟨a, b, rfl, rfl, hne⟩ | ⟨a, i, hne, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · left; exact ⟨b, a, rfl, rfl, hne.symm⟩
    · right; exact ⟨a, i, hne, Or.inr ⟨rfl, rfl⟩⟩
    · right; exact ⟨a, i, hne, Or.inl ⟨rfl, rfl⟩⟩⟩
  loopless := ⟨by
    intro u h
    rcases h with ⟨a, b, hu, hv, hne⟩ | ⟨a, i, _, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
    · exact hne (Sum.inl.inj (hu.symm.trans hv))
    · cases hu.symm.trans hv
    · cases hu.symm.trans hv⟩

private lemma pinGraph_anchored (n q : Nat) (z0 : Fin n → Fin q) :
    anchoredAux n q (pinGraph n q z0) := by
  intro a b hne
  left
  exact ⟨a, b, rfl, rfl, hne⟩

private lemma pinGraph_words (n q : Nat) (z0 : Fin n → Fin q) :
    wordsAux n q (pinGraph n q z0) = {z0} := by
  ext z
  simp only [wordsAux, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro hz
    funext i
    by_contra hne
    have hadj : (pinGraph n q z0).Adj (Sum.inl (z i)) (Sum.inr i) := by
      right; exact ⟨z i, i, hne, Or.inl ⟨rfl, rfl⟩⟩
    have hbad := hz (Sum.inl (z i)) (Sum.inr i) hadj
    simp at hbad
  · rintro rfl u v hadj
    rcases hadj with ⟨a, b, rfl, rfl, hne⟩ | ⟨a, i, hne, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · simpa using hne
    · simpa using hne
    · simpa [ne_comm] using hne

private def winAux (n q r d : Nat) (p : ℚ) : Prop :=
  let I := Fin n → Fin q
  let V := Sum (Fin q) (Fin n)
  let e : ℚ := (2 : ℚ) ^ (n - r - 1) / 2
  let H := List (I × ℚ)
  ∃ S : Nat, 0 < S ∧ ∃ (ask : Fin S → H → I) (accept : Fin S → H → Bool),
    ∀ (G : SimpleGraph V), anchoredAux n q G → ∀ ans : H → I → ℚ,
      (∀ h i, |ans h i - scoreAux n q G i| ≤ e) →
      let hist := fun s : Fin S => (List.range d).foldl
        (fun (h : H) _ => h ++ [(ask s h, ans h (ask s h))]) ([] : H)
      p * (S : ℚ) ≤ (((Finset.univ : Finset (Fin S)).filter (fun s =>
        accept s (hist s) = decide (wordsAux n q G).Nonempty)).card : ℚ)

private noncomputable def MAux (n q r d : Nat) : Nat :=
  ((Finset.univ : Finset (Finset (Fin n → Fin q))).filter (fun C => C.card ≤ d)).sup (fun C =>
    ((Finset.univ : Finset (Fin n → Fin q)).filter (fun z => ∃ x ∈ C, distAux n q x z ≤ r)).card)

private lemma MAux_le_card (n q r d : Nat) : MAux n q r d ≤ q ^ n := by
  unfold MAux
  apply Finset.sup_le
  intro C _
  calc ((Finset.univ : Finset (Fin n → Fin q)).filter _).card
    _ ≤ (Finset.univ : Finset (Fin n → Fin q)).card := Finset.card_filter_le _ _
    _ = q ^ n := by simp [Finset.card_univ, Fintype.card_fin]

private lemma foldl_snoc_length {α β : Type*} (L : List α) (f : List β → β) (init : List β) :
    (L.foldl (fun h _ => h ++ [f h]) init).length = init.length + L.length := by
  induction L generalizing init with
  | nil => simp
  | cons a tl ih =>
    simp [ih]
    omega

private lemma hist_eq_of_avoid {I : Type*} (ask1 : List (I × ℚ) → I)
    (ans1 ans2 : List (I × ℚ) → I → ℚ) (P : I → Prop)
    (heq : ∀ h i, ¬ P i → ans1 h i = ans2 h i) :
    ∀ k : Nat,
      (∀ p ∈ (List.range k).foldl (fun h _ => h ++ [(ask1 h, ans1 h (ask1 h))]) [], ¬ P p.1) →
      (List.range k).foldl (fun h _ => h ++ [(ask1 h, ans2 h (ask1 h))]) [] =
      (List.range k).foldl (fun h _ => h ++ [(ask1 h, ans1 h (ask1 h))]) [] := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro havoid
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at havoid
    have hprev : ∀ p ∈ (List.range k).foldl (fun h _ => h ++ [(ask1 h, ans1 h (ask1 h))]) [],
        ¬ P p.1 := fun p hp => havoid p (List.mem_append_left _ hp)
    have hih := ih hprev
    rw [hih]
    let hk := (List.range k).foldl (fun h _ => h ++ [(ask1 h, ans1 h (ask1 h))]) []
    have hlast : ¬ P (ask1 hk) :=
      havoid (ask1 hk, ans1 hk (ask1 hk)) (List.mem_append_right _ (List.mem_singleton_self _))
    rw [heq hk (ask1 hk) hlast]

private lemma bound_of_winAux (n q r d : Nat) (hq : 2 ≤ q) (hr : r < n)
    (p : ℚ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hw : winAux n q r d p) :
    p * (2 * ((q ^ n : Nat) : ℚ) - (MAux n q r d : ℚ)) ≤ ((q ^ n : Nat) : ℚ) := by
  have hn : 0 < n := by omega
  let W := Fin n → Fin q
  let e : ℚ := (2 : ℚ) ^ (n - r - 1) / 2
  have he_pos : 0 < e := by positivity
  rcases hw with ⟨S, hS_pos, ask, accept, hspec⟩
  let ans0 : List (W × ℚ) → W → ℚ := fun _ _ => e
  have hans0 : ∀ h i, |ans0 h i - scoreAux n q (emptyGraph n q) i| ≤ e := by
    intro h i
    simp [ans0, scoreAux, emptyGraph_words n q hn, abs_of_pos he_pos]
  let hist0 : Fin S → List (W × ℚ) := fun s =>
    (List.range d).foldl (fun h _ => h ++ [(ask s h, ans0 h (ask s h))]) []
  have h0_spec := hspec (emptyGraph n q) (emptyGraph_anchored n q) ans0 hans0
  dsimp only at h0_spec
  have h0_dec : decide (wordsAux n q (emptyGraph n q)).Nonempty = false := by
    simp [emptyGraph_words n q hn]
  let A0 : Finset (Fin S) := (Finset.univ : Finset (Fin S)).filter
    (fun s => accept s (hist0 s) = false)
  have hpA0 : p * (S : ℚ) ≤ (A0.card : ℚ) := by
    rw [h0_dec] at h0_spec
    exact h0_spec
  let queries0 : Fin S → Finset W := fun s => (hist0 s).toFinset.image Prod.fst
  have hq0_card : ∀ s : Fin S, (queries0 s).card ≤ d := by
    intro s
    calc (queries0 s).card
      _ ≤ (hist0 s).toFinset.card := Finset.card_image_le
      _ ≤ (hist0 s).length := List.toFinset_card_le (hist0 s)
      _ = d := by
          have := foldl_snoc_length (List.range d) (fun h => (ask s h, ans0 h (ask s h))) []
          simpa using this
  have hq0_M : ∀ s : Fin S,
      ((Finset.univ : Finset W).filter (fun z => ∃ x ∈ queries0 s, distAux n q x z ≤ r)).card ≤
        MAux n q r d := by
    intro s
    unfold MAux
    apply Finset.le_sup (f := fun C =>
      ((Finset.univ : Finset W).filter (fun z => ∃ x ∈ C, distAux n q x z ≤ r)).card)
    simp [hq0_card s]
  let ansz : W → List (W × ℚ) → W → ℚ := fun z _ i =>
    if distAux n q i z ≤ r then (2 : ℚ) ^ (n - distAux n q i z) else e
  have hansz : ∀ z h i, |ansz z h i - scoreAux n q (pinGraph n q z) i| ≤ e := by
    intro z h i
    have hsc : scoreAux n q (pinGraph n q z) i = (2 : ℚ) ^ (n - distAux n q i z) := by
      simp [scoreAux, pinGraph_words]
    rw [hsc]
    dsimp only [ansz]
    split_ifs with hd
    · simp [le_of_lt he_pos]
    · have hexp : n - distAux n q i z ≤ n - r - 1 := by omega
      have hu0 : (0 : ℚ) ≤ (2 : ℚ) ^ (n - distAux n q i z) := by positivity
      have hu2 : (2 : ℚ) ^ (n - distAux n q i z) ≤ 2 * e := by
        have hp2 : (2 : ℚ) ^ (n - distAux n q i z) ≤ (2 : ℚ) ^ (n - r - 1) :=
          pow_le_pow_right₀ (by norm_num) hexp
        have h2e : (2 : ℚ) ^ (n - r - 1) = 2 * e := by dsimp [e]; ring
        linarith
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  let histz : W → Fin S → List (W × ℚ) := fun z s =>
    (List.range d).foldl (fun h _ => h ++ [(ask s h, ansz z h (ask s h))]) []
  let Good : W → Finset (Fin S) := fun z =>
    (Finset.univ : Finset (Fin S)).filter (fun s => accept s (histz z s) = true)
  have hpGood : ∀ z : W, p * (S : ℚ) ≤ ((Good z).card : ℚ) := by
    intro z
    have hzs := hspec (pinGraph n q z) (pinGraph_anchored n q z) (ansz z) (hansz z)
    dsimp only at hzs
    have hz_dec : decide (wordsAux n q (pinGraph n q z)).Nonempty = true := by
      simp [pinGraph_words]
    rw [hz_dec] at hzs
    exact hzs
  have hGood_le : ∀ z : W,
      (Good z).card ≤ (S - A0.card) +
        (A0.filter (fun s => ∃ x ∈ queries0 s, distAux n q x z ≤ r)).card := by
    intro z
    have hsub : Good z ⊆ ((Finset.univ : Finset (Fin S)) \ A0) ∪
        A0.filter (fun s => ∃ x ∈ queries0 s, distAux n q x z ≤ r) := by
      intro s hs
      simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      by_cases hsA : s ∈ A0
      · apply Finset.mem_union_right
        refine Finset.mem_filter.mpr ⟨hsA, ?_⟩
        by_contra hno
        push_neg at hno
        have havoid : ∀ pm ∈ hist0 s, ¬ (distAux n q pm.1 z ≤ r) := by
          intro pm hpm
          have hmem : pm.1 ∈ queries0 s :=
            Finset.mem_image.mpr ⟨pm, List.mem_toFinset.mpr hpm, rfl⟩
          exact Nat.not_le.mpr (hno pm.1 hmem)
        have heq_hist : histz z s = hist0 s := by
          refine hist_eq_of_avoid (ask s) ans0 (ansz z) (fun i => distAux n q i z ≤ r) ?_ d havoid
          intro h i hi
          simp [ans0, ansz, hi]
        have hs0 : accept s (hist0 s) = false := (Finset.mem_filter.mp hsA).2
        rw [heq_hist, hs0] at hs
        cases hs
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, hsA⟩)
    calc (Good z).card
      _ ≤ (((Finset.univ : Finset (Fin S)) \ A0) ∪
            A0.filter (fun s => ∃ x ∈ queries0 s, distAux n q x z ≤ r)).card :=
          Finset.card_le_card hsub
      _ ≤ ((Finset.univ : Finset (Fin S)) \ A0).card +
            (A0.filter (fun s => ∃ x ∈ queries0 s, distAux n q x z ≤ r)).card :=
          Finset.card_union_le _ _
      _ = (S - A0.card) + (A0.filter (fun s => ∃ x ∈ queries0 s, distAux n q x z ≤ r)).card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ A0), Finset.card_univ, Fintype.card_fin]
  have hsum_nat : ∑ z : W, (Good z).card ≤ (q ^ n) * (S - A0.card) + A0.card * MAux n q r d := by
    have hcardW : (Finset.univ : Finset W).card = q ^ n := by
      simp [W, Finset.card_univ, Fintype.card_fin]
    have hswap : ∑ z : W, (A0.filter (fun s => ∃ x ∈ queries0 s, distAux n q x z ≤ r)).card =
        ∑ s ∈ A0, ((Finset.univ : Finset W).filter
          (fun z => ∃ x ∈ queries0 s, distAux n q x z ≤ r)).card := by
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
      exact Finset.sum_comm
    calc ∑ z : W, (Good z).card
      _ ≤ ∑ z : W, ((S - A0.card) +
            (A0.filter (fun s => ∃ x ∈ queries0 s, distAux n q x z ≤ r)).card) :=
          Finset.sum_le_sum (fun z _ => hGood_le z)
      _ = (∑ _z : W, (S - A0.card)) +
            ∑ z : W, (A0.filter (fun s => ∃ x ∈ queries0 s, distAux n q x z ≤ r)).card :=
          Finset.sum_add_distrib
      _ = (q ^ n) * (S - A0.card) +
            ∑ s ∈ A0, ((Finset.univ : Finset W).filter
              (fun z => ∃ x ∈ queries0 s, distAux n q x z ≤ r)).card := by
          rw [Finset.sum_const, hcardW, smul_eq_mul, hswap]
      _ ≤ (q ^ n) * (S - A0.card) + ∑ _s ∈ A0, MAux n q r d := by
          exact Nat.add_le_add_left (Finset.sum_le_sum (fun s _ => hq0_M s)) _
      _ = (q ^ n) * (S - A0.card) + A0.card * MAux n q r d := by
          rw [Finset.sum_const, smul_eq_mul]
  have hA0_le_S : A0.card ≤ S := by
    calc A0.card ≤ (Finset.univ : Finset (Fin S)).card := Finset.card_filter_le _ _
    _ = S := by simp
  have hM_le_N : MAux n q r d ≤ q ^ n := MAux_le_card n q r d
  have hsum_lb : ((q ^ n : Nat) : ℚ) * (p * (S : ℚ)) ≤ ∑ z : W, ((Good z).card : ℚ) := by
    have hcardW : (Finset.univ : Finset W).card = q ^ n := by
      simp [W, Finset.card_univ, Fintype.card_fin]
    calc ((q ^ n : Nat) : ℚ) * (p * (S : ℚ))
      _ = ∑ _z : W, (p * (S : ℚ)) := by
          rw [Finset.sum_const, hcardW, nsmul_eq_mul]
      _ ≤ ∑ z : W, ((Good z).card : ℚ) := Finset.sum_le_sum (fun z _ => hpGood z)
  have hsum_ub : (∑ z : W, ((Good z).card : ℚ)) ≤
      ((q ^ n : Nat) : ℚ) * ((S : ℚ) - (A0.card : ℚ)) + (A0.card : ℚ) * (MAux n q r d : ℚ) := by
    have hcast : ((∑ z : W, (Good z).card : Nat) : ℚ) ≤
        (((q ^ n) * (S - A0.card) + A0.card * MAux n q r d : Nat) : ℚ) := by
      exact_mod_cast hsum_nat
    rw [Nat.cast_sum] at hcast
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hA0_le_S, Nat.cast_mul] at hcast
    exact hcast
  have hNM_nonneg : (0 : ℚ) ≤ ((q ^ n : Nat) : ℚ) - (MAux n q r d : ℚ) := by
    have : (MAux n q r d : ℚ) ≤ ((q ^ n : Nat) : ℚ) := by exact_mod_cast hM_le_N
    linarith
  have hS_qpos : (0 : ℚ) < (S : ℚ) := by exact_mod_cast hS_pos
  nlinarith

private lemma card_filter_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (P : β → Prop) [DecidablePred P] [DecidablePred (fun a => P (e a))] :
    ((Finset.univ : Finset α).filter (fun a => P (e a))).card =
      ((Finset.univ : Finset β).filter P).card := by
  apply Finset.card_bij (fun a _ => e a)
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact ha
  · intro a1 _ a2 _ h
    exact e.injective h
  · intro b hb
    refine ⟨e.symm b, ?_, e.apply_symm_apply b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, e.apply_symm_apply] at hb ⊢
    exact hb

private lemma card_filter_prod {α β : Type*} [Fintype α] [Fintype β]
    (Q : α → β → Prop) [DecidablePred (fun p : α × β => Q p.1 p.2)]
    [∀ a, DecidablePred (Q a)] :
    ((Finset.univ : Finset (α × β)).filter (fun p => Q p.1 p.2)).card =
      ∑ a : α, ((Finset.univ : Finset β).filter (fun b => Q a b)).card := by
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Fintype.sum_prod_type _

private lemma card_fin_lt (K m : Nat) (hm : m ≤ K) :
    ((Finset.univ : Finset (Fin K)).filter (fun c => c.val < m)).card = m := by
  have hbij : ((Finset.univ : Finset (Fin K)).filter (fun c => c.val < m)).card =
      (Finset.range m).card := by
    apply Finset.card_bij (fun c _ => c.val)
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hc ⊢
      exact hc
    · intro c1 _ c2 _ h
      exact Fin.ext h
    · intro j hj
      rw [Finset.mem_range] at hj
      refine ⟨⟨j, Nat.lt_of_lt_of_le hj hm⟩, ?_, rfl⟩
      simp [hj]
  rw [hbij, Finset.card_range]

private lemma card_fin_ge (K m : Nat) (hm : m ≤ K) :
    ((Finset.univ : Finset (Fin K)).filter (fun c => ¬ c.val < m)).card = K - m := by
  have htot := card_filter_add_not (Finset.univ : Finset (Fin K)) (fun c : Fin K => c.val < m)
  rw [card_fin_lt K m hm, Finset.card_univ, Fintype.card_fin] at htot
  omega

private lemma mem_foldl_step_at {I : Type*} (f : Nat → I) (ans : List (I × ℚ) → I → ℚ) :
    ∀ t k : Nat, k < t →
      ∃ hprev : List (I × ℚ),
        (f k, ans hprev (f k)) ∈
          (List.range t).foldl (fun h _ => h ++ [(f h.length, ans h (f h.length))]) [] := by
  intro t
  induction t with
  | zero => intro k hk; omega
  | succ t ih =>
    intro k hk
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    by_cases hkt : k = t
    · subst hkt
      let ht := (List.range k).foldl (fun h _ => h ++ [(f h.length, ans h (f h.length))]) []
      have hlen : ht.length = k := by
        simpa using foldl_snoc_length (List.range k) (fun h => (f h.length, ans h (f h.length))) []
      refine ⟨ht, ?_⟩
      change (f k, ans ht (f k)) ∈ ht ++ [(f ht.length, ans ht (f ht.length))]
      rw [hlen]
      exact List.mem_append_right _ (List.mem_singleton_self _)
    · obtain ⟨hprev, hmem⟩ := ih k (by omega)
      exact ⟨hprev, List.mem_append_left _ hmem⟩

private lemma all_le_foldl_step {I : Type*} (f : Nat → I) (ans : List (I × ℚ) → I → ℚ)
    (e : ℚ) (hbound : ∀ h i, ans h i ≤ e) :
    ∀ t : Nat, ∀ pm ∈ (List.range t).foldl (fun h _ => h ++ [(f h.length, ans h (f h.length))]) [],
      pm.2 ≤ e := by
  intro t
  induction t with
  | zero => intro pm hpm; simp at hpm
  | succ t ih =>
    intro pm hpm
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at hpm
    rcases List.mem_append.mp hpm with h1 | h2
    · exact ih pm h1
    · rw [List.mem_singleton] at h2
      subst h2
      exact hbound _ _

private lemma winAux_of_bound (n q r d : Nat) (hq : 2 ≤ q) (hr : r < n)
    (p : ℚ) (hbound : p * (2 * ((q ^ n : Nat) : ℚ) - (MAux n q r d : ℚ)) ≤ ((q ^ n : Nat) : ℚ)) :
    winAux n q r d p := by
  have hn : 0 < n := by omega
  let W := Fin n → Fin q
  let N := q ^ n
  let M := MAux n q r d
  have hM_le_N : M ≤ N := MAux_le_card n q r d
  have hN_pos : 0 < N := Nat.pow_pos (by omega)
  let K := 2 * N - M
  have hK_pos : 0 < K := by omega
  have hNM_le_K : N - M ≤ K := by omega
  let S := N * K
  have hS_pos : 0 < S := Nat.mul_pos hN_pos hK_pos
  let F : Finset (Finset W) := (Finset.univ : Finset (Finset W)).filter (fun C => C.card ≤ d)
  have hF_ne : F.Nonempty := ⟨∅, by simp [F]⟩
  obtain ⟨C0, hC0_mem, hC0_sup⟩ := Finset.exists_mem_eq_sup F hF_ne
    (fun C => ((Finset.univ : Finset W).filter (fun z => ∃ x ∈ C, distAux n q x z ≤ r)).card)
  have hC0_card : C0.card ≤ d := (Finset.mem_filter.mp hC0_mem).2
  have hC0_M : ((Finset.univ : Finset W).filter (fun z => ∃ x ∈ C0, distAux n q x z ≤ r)).card = M :=
    hC0_sup.symm
  let L0 : List W := C0.toList
  have hL0_len : L0.length = C0.card := Finset.length_toList C0
  let defW : W := fun _ => ⟨0, by omega⟩
  let baseAsk : Nat → W := fun k => L0.getD k defW
  have hcardW : Fintype.card W = N := by simp [W, N, Fintype.card_fun, Fintype.card_fin]
  let eW : W ≃ Fin N := Fintype.equivFinOfCardEq hcardW
  let eS : Fin S ≃ W × Fin K :=
    finProdFinEquiv.symm.trans (Equiv.prodCongr eW.symm (Equiv.refl (Fin K)))
  let e : ℚ := (2 : ℚ) ^ (n - r - 1) / 2
  have he_pos : 0 < e := by positivity
  let ask : Fin S → List (W × ℚ) → W := fun s h => shiftW n q hq (eS s).1 (baseAsk h.length)
  let accept : Fin S → List (W × ℚ) → Bool := fun s h =>
    if h.any (fun pm => decide (e < pm.2)) then true else decide ((eS s).2.val < N - M)
  refine ⟨S, hS_pos, ask, accept, ?_⟩
  intro G _hanc ans hans
  dsimp only
  let histSh : W → List (W × ℚ) := fun sh =>
    (List.range d).foldl
      (fun h _ => h ++ [(shiftW n q hq sh (baseAsk h.length), ans h (shiftW n q hq sh (baseAsk h.length)))]) []
  let trig : W → Bool := fun sh => (histSh sh).any (fun pm => decide (e < pm.2))
  have hhist_eq : ∀ s : Fin S,
      (List.range d).foldl (fun h _ => h ++ [(ask s h, ans h (ask s h))]) [] = histSh (eS s).1 :=
    fun _ => rfl
  have hpS_le : p * (S : ℚ) ≤ ((N * N : Nat) : ℚ) := by
    have hSK : (S : ℚ) = (N : ℚ) * (2 * (N : ℚ) - (M : ℚ)) := by
      dsimp [S, K]
      rw [Nat.cast_mul, Nat.cast_sub (by omega : M ≤ 2 * N), Nat.cast_mul, Nat.cast_ofNat]
    have hNN : ((N * N : Nat) : ℚ) = (N : ℚ) * (N : ℚ) := by push_cast; ring
    have hN_qpos : (0 : ℚ) < (N : ℚ) := by exact_mod_cast hN_pos
    rw [hSK, hNN]
    dsimp only [N, M]
    nlinarith
  by_cases hne : (wordsAux n q G).Nonempty
  · have hdec : decide (wordsAux n q G).Nonempty = true := decide_eq_true hne
    rcases hne with ⟨z0, hz0⟩
    have htrig_of_hit : ∀ sh : W,
        (∃ x ∈ C0, distAux n q (shiftW n q hq sh x) z0 ≤ r) → trig sh = true := by
      intro sh ⟨x, hxC0, hdist⟩
      have hxL0 : x ∈ L0 := (Finset.mem_toList).mpr hxC0
      obtain ⟨k, hk_lt, hLk⟩ := List.mem_iff_getElem.mp hxL0
      have hk_d : k < d := by omega
      obtain ⟨hprev, hmem⟩ := mem_foldl_step_at (fun t => shiftW n q hq sh (baseAsk t)) ans d k hk_d
      have hbase_k : baseAsk k = x := by
        dsimp [baseAsk]
        rw [list_getD_eq_getElem L0 k hk_lt defW, hLk]
      rw [hbase_k] at hmem
      let qx := shiftW n q hq sh x
      have hqx_le : distAux n q qx z0 ≤ r := hdist
      have hsc_lb : (2 : ℚ) ^ (n - distAux n q qx z0) ≤ scoreAux n q G qx := by
        unfold scoreAux
        exact Finset.single_le_sum (f := fun z => (2 : ℚ) ^ (n - distAux n q qx z))
          (fun z _ => by positivity) hz0
      have hexp : (n - r - 1) + 1 ≤ n - distAux n q qx z0 := by omega
      have h4e : 4 * e ≤ (2 : ℚ) ^ (n - distAux n q qx z0) := by
        have hp2 : (2 : ℚ) ^ ((n - r - 1) + 1) ≤ (2 : ℚ) ^ (n - distAux n q qx z0) :=
          pow_le_pow_right₀ (by norm_num) hexp
        have h2e : (2 : ℚ) ^ ((n - r - 1) + 1) = 4 * e := by
          dsimp [e]; rw [pow_succ]; ring
        linarith
      have hans_lb : scoreAux n q G qx - e ≤ ans hprev qx := by
        have h1 : |ans hprev qx - scoreAux n q G qx| ≤ e := hans hprev qx
        have h2 := (abs_le.mp h1).1
        linarith
      have hgt : e < ans hprev qx := by linarith
      exact List.any_eq_true.mpr ⟨(qx, ans hprev qx), hmem, decide_eq_true hgt⟩
    let Tset : Finset W := (Finset.univ : Finset W).filter (fun sh => trig sh = true)
    have hM_le_T : M ≤ Tset.card := by
      have hsub : (Finset.univ : Finset W).filter
          (fun sh => ∃ x ∈ C0, distAux n q (shiftW n q hq sh x) z0 ≤ r) ⊆ Tset := by
        intro sh hsh
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Tset] at hsh ⊢
        exact htrig_of_hit sh hsh
      have hhit_M : ((Finset.univ : Finset W).filter
          (fun sh => ∃ x ∈ C0, distAux n q (shiftW n q hq sh x) z0 ≤ r)).card = M := by
        rw [card_shift_hits n q r hq C0 z0, hC0_M]
      rw [← hhit_M]
      exact Finset.card_le_card hsub
    have hT_le_N : Tset.card ≤ N := by
      calc Tset.card ≤ (Finset.univ : Finset W).card := Finset.card_filter_le _ _
      _ = N := by simp [Finset.card_univ, hcardW]
    have hgood_count : N * N ≤
        ((Finset.univ : Finset (Fin S)).filter (fun s =>
          accept s ((List.range d).foldl (fun h _ => h ++ [(ask s h, ans h (ask s h))]) []) =
            decide (wordsAux n q G).Nonempty)).card := by
      have hrew : ((Finset.univ : Finset (Fin S)).filter (fun s =>
          accept s ((List.range d).foldl (fun h _ => h ++ [(ask s h, ans h (ask s h))]) []) =
            decide (wordsAux n q G).Nonempty)).card =
          ((Finset.univ : Finset (W × Fin K)).filter (fun sc =>
            (if trig sc.1 then true else decide (sc.2.val < N - M)) = true)).card := by
        have hfg : ((Finset.univ : Finset (Fin S)).filter (fun s =>
            accept s ((List.range d).foldl (fun h _ => h ++ [(ask s h, ans h (ask s h))]) []) =
              decide (wordsAux n q G).Nonempty)) =
            ((Finset.univ : Finset (Fin S)).filter (fun s =>
              (if trig (eS s).1 then true else decide ((eS s).2.val < N - M)) = true)) := by
          ext s
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hhist_eq s, hdec, accept, trig]
        rw [hfg]
        exact card_filter_equiv eS (fun sc : W × Fin K =>
          (if trig sc.1 then true else decide (sc.2.val < N - M)) = true)
      rw [hrew, card_filter_prod (fun sh (c : Fin K) =>
        (if trig sh then true else decide (c.val < N - M)) = true)]
      have hper_sh : ∀ sh : W,
          ((Finset.univ : Finset (Fin K)).filter (fun c : Fin K =>
            (if trig sh then true else decide (c.val < N - M)) = true)).card =
          if trig sh = true then K else N - M := by
        intro sh
        by_cases ht : trig sh = true
        · simp [ht]
        · have hf : trig sh = false := Bool.eq_false_iff.mpr ht
          simp only [hf, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
          exact card_fin_lt K (N - M) hNM_le_K
      have hsum_eq : (∑ sh : W, ((Finset.univ : Finset (Fin K)).filter (fun c : Fin K =>
            (if trig sh then true else decide (c.val < N - M)) = true)).card) =
          Tset.card * K + (N - Tset.card) * (N - M) := by
        simp_rw [hper_sh]
        rw [← Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset W))
          (p := fun sh => trig sh = true)]
        have h1 : ∑ x ∈ (Finset.univ : Finset W).filter (fun sh => trig sh = true),
            (if trig x = true then K else N - M) = Tset.card * K := by
          trans (∑ _x ∈ Tset, K)
          · refine Finset.sum_congr rfl (fun x hx => ?_)
            simp [(Finset.mem_filter.mp hx).2]
          · simp
        have h2 : ∑ x ∈ (Finset.univ : Finset W).filter (fun sh => ¬ trig sh = true),
            (if trig x = true then K else N - M) = (N - Tset.card) * (N - M) := by
          have hneg_card : ((Finset.univ : Finset W).filter (fun sh => ¬ trig sh = true)).card =
              N - Tset.card := by
            have htot := card_filter_add_not (Finset.univ : Finset W) (fun sh => trig sh = true)
            rw [Finset.card_univ, hcardW] at htot
            change Tset.card + ((Finset.univ : Finset W).filter (fun sh => ¬ trig sh = true)).card = N at htot
            omega
          trans (∑ _x ∈ (Finset.univ : Finset W).filter (fun sh => ¬ trig sh = true), (N - M))
          · refine Finset.sum_congr rfl (fun x hx => ?_)
            simp [(Finset.mem_filter.mp hx).2]
          · rw [Finset.sum_const, hneg_card, smul_eq_mul]
        rw [h1, h2]
      rw [hsum_eq]
      exact nat_mix_bound N M Tset.card hM_le_N hM_le_T hT_le_N
    exact le_trans hpS_le (by exact_mod_cast hgood_count)
  · have hdec : decide (wordsAux n q G).Nonempty = false := decide_eq_false hne
    have hwords_emp : wordsAux n q G = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have htrig_false : ∀ sh : W, trig sh = false := by
      intro sh
      rw [Bool.eq_false_iff]
      intro htr
      rcases List.any_eq_true.mp htr with ⟨pm, hpm, hgt⟩
      rw [decide_eq_true_eq] at hgt
      have hle : pm.2 ≤ e := by
        refine all_le_foldl_step (fun t => shiftW n q hq sh (baseAsk t)) ans e ?_ d pm hpm
        intro h i
        have hsc0 : scoreAux n q G i = 0 := by simp [scoreAux, hwords_emp]
        have h1 : |ans h i - scoreAux n q G i| ≤ e := hans h i
        have h2 := (abs_le.mp h1).2
        linarith
      linarith
    have hgood_eq : ((Finset.univ : Finset (Fin S)).filter (fun s =>
          accept s ((List.range d).foldl (fun h _ => h ++ [(ask s h, ans h (ask s h))]) []) =
            decide (wordsAux n q G).Nonempty)).card = N * N := by
      have hfg : ((Finset.univ : Finset (Fin S)).filter (fun s =>
          accept s ((List.range d).foldl (fun h _ => h ++ [(ask s h, ans h (ask s h))]) []) =
            decide (wordsAux n q G).Nonempty)) =
          ((Finset.univ : Finset (Fin S)).filter (fun s => ¬ (eS s).2.val < N - M)) := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hhist_eq s, hdec, accept]
        have htf : (histSh (eS s).1).any (fun pm => decide (e < pm.2)) = false := htrig_false (eS s).1
        simp [htf]
      rw [hfg, card_filter_equiv eS (fun sc : W × Fin K => ¬ sc.2.val < N - M),
        card_filter_prod (fun (_sh : W) (c : Fin K) => ¬ c.val < N - M)]
      simp_rw [card_fin_ge K (N - M) hNM_le_K]
      rw [Finset.sum_const, Finset.card_univ, hcardW, smul_eq_mul]
      have hsub_eq : K - (N - M) = N := by omega
      rw [hsub_eq]
    rw [hgood_eq]
    exact hpS_le

private lemma part2_aux (n q r d : Nat) (hq : 2 ≤ q) (hr : r < n) :
    let vol := (Finset.range (r + 1)).sum (fun j => Nat.choose n j * (q - 1) ^ j)
    let N := q ^ n
    d * vol ≤ N →
      (winAux n q r d ((N : ℚ) / (2 * (N : ℚ) - (d * vol : Nat))) ↔
        ∃ C : Finset (Fin n → Fin q), C.card = d ∧
          ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 * r < distAux n q x y) := by
  intro vol N hdvol
  let W := Fin n → Fin q
  let B : W → Finset W := fun x => (Finset.univ : Finset W).filter (fun z => distAux n q x z ≤ r)
  have hB_card : ∀ x : W, (B x).card = vol := fun x => card_ball_eq_vol n q r hq x
  have hvol_pos : 0 < vol := by
    let x0 : W := fun _ => ⟨0, by omega⟩
    have hx0 : x0 ∈ B x0 := by simp [B, distAux_self]
    rw [← hB_card x0]
    exact Finset.card_pos.mpr ⟨x0, hx0⟩
  have hN_pos : 0 < N := Nat.pow_pos (by omega)
  let denom : ℚ := 2 * (N : ℚ) - (d * vol : Nat)
  have hdvol_q : ((d * vol : Nat) : ℚ) ≤ (N : ℚ) := by exact_mod_cast hdvol
  have hN_qpos : (0 : ℚ) < (N : ℚ) := by exact_mod_cast hN_pos
  have hdenom_pos : 0 < denom := by dsimp [denom]; linarith
  let p0 : ℚ := (N : ℚ) / denom
  have hp0_lo : 0 ≤ p0 := div_nonneg (le_of_lt hN_qpos) (le_of_lt hdenom_pos)
  have hp0_hi : p0 ≤ 1 := (div_le_one hdenom_pos).mpr (by dsimp [denom]; linarith)
  have hpart1 : winAux n q r d p0 ↔ p0 * (2 * (N : ℚ) - (MAux n q r d : ℚ)) ≤ (N : ℚ) :=
    ⟨bound_of_winAux n q r d hq hr p0 hp0_lo hp0_hi, winAux_of_bound n q r d hq hr p0⟩
  have hrat_iff : p0 * (2 * (N : ℚ) - (MAux n q r d : ℚ)) ≤ (N : ℚ) ↔ d * vol ≤ MAux n q r d := by
    dsimp [p0, denom]
    rw [div_mul_eq_mul_div, div_le_iff₀ hdenom_pos]
    constructor
    · intro h
      have h1 : 2 * (N : ℚ) - (MAux n q r d : ℚ) ≤ 2 * (N : ℚ) - ((d * vol : Nat) : ℚ) := by
        nlinarith
      have h2 : ((d * vol : Nat) : ℚ) ≤ (MAux n q r d : ℚ) := by linarith
      exact_mod_cast h2
    · intro h
      have h2 : ((d * vol : Nat) : ℚ) ≤ (MAux n q r d : ℚ) := by exact_mod_cast h
      nlinarith
  rw [hpart1, hrat_iff]
  have hbiU : ∀ C : Finset W,
      (Finset.univ : Finset W).filter (fun z => ∃ x ∈ C, distAux n q x z ≤ r) = C.biUnion B := by
    intro C
    ext z
    simp [B]
  constructor
  · intro hdM
    let F : Finset (Finset W) := (Finset.univ : Finset (Finset W)).filter (fun C => C.card ≤ d)
    have hF_ne : F.Nonempty := ⟨∅, by simp [F]⟩
    obtain ⟨C0, hC0_mem, hC0_sup⟩ := Finset.exists_mem_eq_sup F hF_ne
      (fun C => ((Finset.univ : Finset W).filter (fun z => ∃ x ∈ C, distAux n q x z ≤ r)).card)
    have hC0_le : C0.card ≤ d := (Finset.mem_filter.mp hC0_mem).2
    have hC0_M : (C0.biUnion B).card = MAux n q r d := by
      rw [← hbiU C0]
      exact hC0_sup.symm
    have hbiU_ub : (C0.biUnion B).card ≤ C0.card * vol := by
      calc (C0.biUnion B).card
        _ ≤ ∑ x ∈ C0, (B x).card := Finset.card_biUnion_le
        _ = ∑ _x ∈ C0, vol := Finset.sum_congr rfl (fun x _ => hB_card x)
        _ = C0.card * vol := by simp
    have hmul_le : d * vol ≤ C0.card * vol := le_trans hdM (hC0_M ▸ hbiU_ub)
    have hd_le : d ≤ C0.card := by nlinarith
    have hC0_eq_d : C0.card = d := le_antisymm hC0_le hd_le
    have hbiU_exact : (C0.biUnion B).card = C0.card * vol := by
      have h1 : C0.card * vol ≤ (C0.biUnion B).card := by rw [hC0_eq_d, hC0_M]; exact hdM
      exact le_antisymm hbiU_ub h1
    refine ⟨C0, hC0_eq_d, ?_⟩
    intro x hx y hy hne
    by_contra hnot
    have hle : distAux n q x y ≤ 2 * r := by omega
    obtain ⟨z0, hxz0, hyz0⟩ := hamming_geodesic n q r x y hle
    have hsplit : C0.biUnion B = B x ∪ (C0.erase x).biUnion B := by
      conv_lhs => rw [← Finset.insert_erase hx]
      rw [Finset.biUnion_insert]
    have hy_er : y ∈ C0.erase x := Finset.mem_erase.mpr ⟨hne.symm, hy⟩
    have hz_inter : z0 ∈ B x ∩ (C0.erase x).biUnion B := by
      refine Finset.mem_inter.mpr ⟨?_, Finset.mem_biUnion.mpr ⟨y, hy_er, ?_⟩⟩
      · simp [B, hxz0]
      · simp [B, hyz0]
    have hinter_pos : 1 ≤ (B x ∩ (C0.erase x).biUnion B).card :=
      Finset.card_pos.mpr ⟨z0, hz_inter⟩
    have her_ub : ((C0.erase x).biUnion B).card ≤ (C0.erase x).card * vol := by
      calc ((C0.erase x).biUnion B).card
        _ ≤ ∑ w ∈ C0.erase x, (B w).card := Finset.card_biUnion_le
        _ = ∑ _w ∈ C0.erase x, vol := Finset.sum_congr rfl (fun w _ => hB_card w)
        _ = (C0.erase x).card * vol := by simp
    have hcard_er : (C0.erase x).card + 1 = C0.card := Finset.card_erase_add_one hx
    have htot := Finset.card_union_add_card_inter (B x) ((C0.erase x).biUnion B)
    rw [← hsplit, hB_card x] at htot
    have hmul_eq : vol + (C0.erase x).card * vol = C0.card * vol := by
      rw [← hcard_er]
      ring
    nlinarith
  · rintro ⟨C, hC_card, hsep⟩
    have hdisj : (C : Set W).PairwiseDisjoint B := by
      intro x hx y hy hne
      change Disjoint (B x) (B y)
      rw [Finset.disjoint_left]
      intro z hzx hzy
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hzx hzy
      have htri := distAux_triangle n q x z y
      rw [distAux_comm n q z y] at htri
      have hgt := hsep x hx y hy hne
      omega
    have hcard_eq : (C.biUnion B).card = d * vol := by
      rw [Finset.card_biUnion hdisj]
      trans (∑ _x ∈ C, vol)
      · exact Finset.sum_congr rfl (fun x _ => hB_card x)
      · rw [Finset.sum_const, hC_card, smul_eq_mul]
    rw [← hcard_eq, ← hbiU C]
    unfold MAux
    apply Finset.le_sup (f := fun D =>
      ((Finset.univ : Finset W).filter (fun z => ∃ x ∈ D, distAux n q x z ≤ r)).card)
    simp [hC_card]

end PEqualNP.Outside.L_meta_66169_aux

theorem PEqualNP.Outside.L_meta_66169 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ∀ (n q r d : Nat), 2 ≤ q → r < n →
        let W := Fin n → Fin q
        let I := W
        let V := Sum (Fin q) (Fin n)
        let anchored := fun (G : SimpleGraph V) =>
          ∀ a b : Fin q, a ≠ b → G.Adj (Sum.inl a) (Sum.inl b)
        let words := fun (G : SimpleGraph V) =>
          (Finset.univ : Finset W).filter (fun z =>
            ∀ u v, G.Adj u v → Sum.elim (id : Fin q → Fin q) z u ≠ Sum.elim id z v)
        let dist := fun (x z : W) => ((Finset.univ : Finset (Fin n)).filter (fun v => x v ≠ z v)).card
        let score := fun (G : SimpleGraph V) (x : W) => (words G).sum (fun z => (2:ℚ)^(n-dist x z))
        let err := fun (_ : I) => (2:ℚ)^(n-r-1)/2
        let H := List (I × ℚ)
        let win := fun (p : ℚ) =>
          ∃ S : Nat, 0 < S ∧ ∃ (ask : Fin S → H → I) (accept : Fin S → H → Bool),
            ∀ (G : SimpleGraph V), anchored G → ∀ ans : H → I → ℚ,
              (∀ h i, |ans h i - score G i| ≤ err i) →
              let hist := fun s : Fin S => (List.range d).foldl
                (fun (h : H) _ => h ++ [(ask s h, ans h (ask s h))]) ([] : H)
              p*(S : ℚ) ≤ (((Finset.univ : Finset (Fin S)).filter (fun s =>
                accept s (hist s) = decide (words G).Nonempty)).card : ℚ)
        let N := q^n
        let vol := (Finset.range (r+1)).sum (fun j => Nat.choose n j * (q-1)^j)
        let M := ((Finset.univ : Finset (Finset W)).filter (fun C => C.card ≤ d)).sup (fun C =>
          ((Finset.univ : Finset W).filter (fun z => ∃ x ∈ C, dist x z ≤ r)).card)
        (∀ p : ℚ, 0 ≤ p → p ≤ 1 → (win p ↔ p*(2*(N : ℚ)-(M : ℚ)) ≤ (N : ℚ))) ∧
        (d*vol ≤ N → (win ((N : ℚ)/(2*(N : ℚ)-(d*vol : Nat))) ↔
          ∃ C : Finset W, C.card = d ∧ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2*r < dist x y)) := by
  intro n q r d hq hr W I V anchored words dist score err H win N vol M
  have hdist : ∀ x z : W, dist x z = PEqualNP.Outside.L_meta_66169_aux.distAux n q x z := by
    intro x z
    exact congrArg Finset.card (PEqualNP.Outside.L_meta_66169_aux.univ_filter_eq (fun _ => Iff.rfl))
  have hwords : ∀ G : SimpleGraph V,
      words G = PEqualNP.Outside.L_meta_66169_aux.wordsAux n q G := by
    intro G
    exact PEqualNP.Outside.L_meta_66169_aux.univ_filter_eq (fun _ => Iff.rfl)
  have hscore : ∀ (G : SimpleGraph V) (x : W),
      score G x = PEqualNP.Outside.L_meta_66169_aux.scoreAux n q G x := by
    intro G x
    exact PEqualNP.Outside.L_meta_66169_aux.sum_congr_eq (hwords G)
      (fun z _ => by rw [hdist x z])
  have hwin : ∀ p : ℚ, win p ↔ PEqualNP.Outside.L_meta_66169_aux.winAux n q r d p := by
    intro p
    dsimp only [win, PEqualNP.Outside.L_meta_66169_aux.winAux]
    refine exists_congr (fun S => and_congr_right (fun _ =>
      exists_congr (fun ask => exists_congr (fun accept =>
        forall_congr' (fun G => imp_congr Iff.rfl (forall_congr' (fun ans => ?_)))))))
    refine imp_congr ?_ ?_
    · exact forall_congr' (fun h => forall_congr' (fun i => by rw [hscore G i]))
    · exact iff_of_eq (congrArg (p * (S : ℚ) ≤ ·) (congrArg Nat.cast (congrArg Finset.card
        (PEqualNP.Outside.L_meta_66169_aux.univ_filter_eq (fun _ => by
          rw [hwords G, PEqualNP.Outside.L_meta_66169_aux.decide_inst_eq])))))
  have hM : M = PEqualNP.Outside.L_meta_66169_aux.MAux n q r d := by
    refine PEqualNP.Outside.L_meta_66169_aux.sup_congr_eq
      (PEqualNP.Outside.L_meta_66169_aux.univ_filter_eq (fun _ => Iff.rfl)) (fun C _ => ?_)
    exact congrArg Finset.card (PEqualNP.Outside.L_meta_66169_aux.univ_filter_eq
      (fun z => exists_congr (fun x => and_congr_right (fun _ => by rw [hdist x z]))))
  refine ⟨fun p hp0 hp1 => ?_, fun hdvol => ?_⟩
  · rw [hwin p, hM]
    exact ⟨PEqualNP.Outside.L_meta_66169_aux.bound_of_winAux n q r d hq hr p hp0 hp1,
      PEqualNP.Outside.L_meta_66169_aux.winAux_of_bound n q r d hq hr p⟩
  · rw [hwin]
    refine Iff.trans (PEqualNP.Outside.L_meta_66169_aux.part2_aux n q r d hq hr hdvol) ?_
    exact exists_congr (fun C => and_congr_right (fun _ =>
      forall_congr' (fun x => imp_congr_right (fun _ =>
        forall_congr' (fun y => imp_congr_right (fun _ =>
          imp_congr_right (fun _ => by rw [hdist x y])))))))
