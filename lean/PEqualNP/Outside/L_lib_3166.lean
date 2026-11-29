import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3166

/-! ### Section 1: Fiber-Matching Permutations and Balanced Maps -/

/-- Number of permutations `π : Perm (Fin N)` satisfying `f2 ∘ π = f1`, when `f1` and `f2` have
matching fiber cardinalities at every `a : Fin R`. -/
lemma card_perms_fiber_match {N R : ℕ} (f1 f2 : Fin N → Fin R)
    (hcard : ∀ a : Fin R,
      (Finset.univ.filter (fun x : Fin N => f1 x = a)).card =
      (Finset.univ.filter (fun y : Fin N => f2 y = a)).card) :
    (Finset.univ.filter (fun π : Equiv.Perm (Fin N) => ∀ x, f2 (π x) = f1 x)).card =
      ∏ a : Fin R, ((Finset.univ.filter (fun x : Fin N => f1 x = a)).card).factorial := by
  let Fib1 : Fin R → Type := fun a => {x : Fin N // f1 x = a}
  let Fib2 : Fin R → Type := fun a => {y : Fin N // f2 y = a}
  have hfeq : ∀ a : Fin R, Fintype.card (Fib1 a) = Fintype.card (Fib2 a) := by
    intro a
    rw [Fintype.card_subtype, Fintype.card_subtype, hcard a]
  have hequiv_ex : ∀ a : Fin R, Nonempty (Fib1 a ≃ Fib2 a) := fun a =>
    Fintype.card_eq.mp (hfeq a)
  let Target := ∀ a : Fin R, Fib1 a ≃ Fib2 a
  let SubPerm := {π : Equiv.Perm (Fin N) // ∀ x, f2 (π x) = f1 x}
  let toTarget : SubPerm → Target := fun ⟨π, hπ⟩ a =>
    { toFun := fun x => ⟨π x.1, by rw [hπ x.1, x.2]⟩
      invFun := fun y => ⟨π.symm y.1, by
        have h1 := hπ (π.symm y.1)
        rw [π.apply_symm_apply] at h1
        rw [← h1, y.2]⟩
      left_inv := fun x => Subtype.ext (π.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (π.apply_symm_apply y.1) }
  have hinv_aux : ∀ (φ : Target) (a : Fin R) (y : Fin N) (hy : f2 y = a),
      ((φ (f2 y)).symm ⟨y, rfl⟩).1 = ((φ a).symm ⟨y, hy⟩).1 := by
    rintro φ a y rfl; rfl
  have hfwd_aux : ∀ (φ : Target) (a : Fin R) (x : Fin N) (hx : f1 x = a),
      (φ (f1 x) ⟨x, rfl⟩).1 = (φ a ⟨x, hx⟩).1 := by
    rintro φ a x rfl; rfl
  let fromTarget : Target → SubPerm := fun φ =>
    ⟨{ toFun := fun x => (φ (f1 x) ⟨x, rfl⟩).1
       invFun := fun y => ((φ (f2 y)).symm ⟨y, rfl⟩).1
       left_inv := fun x => by
         dsimp only
         rw [hinv_aux φ (f1 x) (φ (f1 x) ⟨x, rfl⟩).1 (φ (f1 x) ⟨x, rfl⟩).2]
         have h1 : (⟨(φ (f1 x) ⟨x, rfl⟩).1, (φ (f1 x) ⟨x, rfl⟩).2⟩ : Fib2 (f1 x)) =
             φ (f1 x) ⟨x, rfl⟩ := Subtype.ext rfl
         rw [h1, Equiv.symm_apply_apply]
       right_inv := fun y => by
         dsimp only
         rw [hfwd_aux φ (f2 y) (((φ (f2 y)).symm ⟨y, rfl⟩).1) (((φ (f2 y)).symm ⟨y, rfl⟩).2)]
         have h1 : (⟨((φ (f2 y)).symm ⟨y, rfl⟩).1, ((φ (f2 y)).symm ⟨y, rfl⟩).2⟩ : Fib1 (f2 y)) =
             (φ (f2 y)).symm ⟨y, rfl⟩ := Subtype.ext rfl
         rw [h1, Equiv.apply_symm_apply] },
     fun x => (φ (f1 x) ⟨x, rfl⟩).2⟩
  have hbij : SubPerm ≃ Target :=
    { toFun := toTarget
      invFun := fromTarget
      left_inv := fun ⟨π, hπ⟩ => by
        ext x
        rfl
      right_inv := fun φ => by
        funext a
        ext ⟨x, hx⟩
        dsimp only [toTarget, fromTarget]
        exact congrArg Fin.val (hfwd_aux φ a x hx) }
  have hcard_sub : (Finset.univ.filter (fun π : Equiv.Perm (Fin N) => ∀ x, f2 (π x) = f1 x)).card =
      Fintype.card SubPerm := (Fintype.card_subtype _).symm
  rw [hcard_sub, Fintype.card_congr hbij, Fintype.card_pi]
  refine Finset.prod_congr rfl fun a _ => ?_
  obtain ⟨ea⟩ := hequiv_ex a
  rw [Fintype.card_equiv ea, Fintype.card_subtype]

/-- Canonical `M`-balanced map `Fin N → Fin R` when `N = R * M` and `0 < M`. -/
def canonBal {N R M : ℕ} (hN : N = R * M) (hM : 0 < M) (v : Fin N) : Fin R :=
  ⟨v.val / M, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← hN]; exact v.isLt)⟩

lemma canonBal_fiber_card {N R M : ℕ} (hN : N = R * M) (hM : 0 < M) (a : Fin R) :
    (Finset.univ.filter (fun v : Fin N => canonBal hN hM v = a)).card = M := by
  let emb : Fin M → Fin N := fun j =>
    ⟨a.val * M + j.val, by
      have h1 : (a.val + 1) * M ≤ R * M := Nat.mul_le_mul_right M a.isLt
      have h2 : a.val * M + M = (a.val + 1) * M := by ring
      have hj := j.isLt
      omega⟩
  have hemb_inj : Function.Injective emb := by
    intro j1 j2 h
    have hv := congrArg Fin.val h
    dsimp only [emb] at hv
    exact Fin.ext (by omega)
  have hEq : Finset.univ.filter (fun v : Fin N => canonBal hN hM v = a) =
      Finset.univ.image emb := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hv
      have hdiv : v.val / M = a.val := congrArg Fin.val hv
      have hmod_lt : v.val % M < M := Nat.mod_lt v.val hM
      refine ⟨⟨v.val % M, hmod_lt⟩, ?_⟩
      ext
      dsimp only [emb]
      have hd := Nat.div_add_mod v.val M
      rw [Nat.mul_comm] at hd
      rw [← hdiv]
      exact hd
    · rintro ⟨j, rfl⟩
      ext
      dsimp only [canonBal, emb]
      rw [Nat.mul_comm a.val M, Nat.mul_add_div hM, Nat.div_eq_of_lt j.isLt, add_zero]
  rw [hEq, Finset.card_image_of_injective _ hemb_inj, Finset.card_univ, Fintype.card_fin]

/-- Exact count of `M`-balanced maps `Fin N → Fin R` when `N = R * M` and `0 < M`. -/
lemma card_balanced_mul_eq_factorial {N R M : ℕ} (hN : N = R * M) (hM : 0 < M) :
    let Bal := Finset.univ.filter (fun x : Fin N → Fin R =>
      ∀ a : Fin R, (Finset.univ.filter (fun v : Fin N => x v = a)).card = M)
    (M.factorial ^ R) * Bal.card = N.factorial := by
  let Bal := Finset.univ.filter (fun x : Fin N → Fin R =>
    ∀ a : Fin R, (Finset.univ.filter (fun v : Fin N => x v = a)).card = M)
  let x0 := canonBal hN hM
  have hx0_card : ∀ a : Fin R, (Finset.univ.filter (fun v : Fin N => x0 v = a)).card = M :=
    canonBal_fiber_card hN hM
  have hmaps : ∀ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin N))), (fun v => x0 (π v)) ∈ Bal := by
    intro π _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a => ?_⟩
    rw [← hx0_card a]
    refine Finset.card_bij (fun v _ => π v) ?_ ?_ ?_
    · intro v hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩
    · intro v1 _ v2 _ h; exact π.injective h
    · intro u hu
      refine ⟨π.symm u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, π.apply_symm_apply u⟩
      simpa using (Finset.mem_filter.mp hu).2
  have hfib := Finset.sum_fiberwise_of_maps_to hmaps (fun _ => (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin] at hfib
  have hfib_each : ∀ x ∈ Bal,
      (Finset.univ.filter (fun π : Equiv.Perm (Fin N) => (fun v => x0 (π v)) = x)).card =
      M.factorial ^ R := by
    intro x hx
    have hx_bal := (Finset.mem_filter.mp hx).2
    have hfun : ∀ π : Equiv.Perm (Fin N), ((fun v => x0 (π v)) = x) ↔ (∀ v, x0 (π v) = x v) :=
      fun _ => funext_iff
    simp_rw [hfun]
    rw [card_perms_fiber_match x x0 (fun a => by rw [hx_bal a, hx0_card a])]
    simp_rw [hx_bal]
    simp
  rw [Finset.sum_congr rfl hfib_each, Finset.sum_const, smul_eq_mul, mul_comm] at hfib
  exact hfib

/-! ### Section 2: Splitting Empty Fibers into `q` Nonempty Fibers -/

lemma exists_surjective_refinement {n q : ℕ} (hqn : q ≤ n) (g : Fin n → Fin q) :
    ∃ g' : Fin n → Fin q, Function.Surjective g' ∧ ∀ u v : Fin n, g' u = g' v → g u = g v := by
  let emptySet : (Fin n → Fin q) → Finset (Fin q) := fun f =>
    Finset.univ.filter (fun c : Fin q => ¬ ∃ v : Fin n, f v = c)
  suffices ∀ k : ℕ, ∀ f : Fin n → Fin q, (emptySet f).card = k →
      ∃ g' : Fin n → Fin q, Function.Surjective g' ∧ ∀ u v : Fin n, g' u = g' v → f u = f v by
    exact this (emptySet g).card g rfl
  intro k
  induction k with
  | zero =>
      intro f hf0
      refine ⟨f, ?_, fun _ _ h => h⟩
      intro c
      by_contra hne
      have hc : c ∈ emptySet f := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
      rw [Finset.card_eq_zero.mp hf0] at hc
      exact Finset.notMem_empty _ hc
  | succ k ih =>
      intro f hfk
      have hne_emp : (emptySet f).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨c0, hc0⟩ := hne_emp
      have hc0_no : ∀ v : Fin n, f v ≠ c0 := by
        intro v hv
        exact (Finset.mem_filter.mp hc0).2 ⟨v, hv⟩
      -- By pigeonhole, f cannot be injective since its image misses c0 and q ≤ n
      have hnot_inj : ¬ Function.Injective f := by
        intro hinj
        have hsub : Finset.univ.image f ⊆ Finset.univ.erase c0 := by
          intro c hc
          rcases Finset.mem_image.mp hc with ⟨v, _, rfl⟩
          exact Finset.mem_erase.mpr ⟨hc0_no v, Finset.mem_univ _⟩
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ hinj,
            Finset.card_erase_of_mem (Finset.mem_univ c0)] at hcard
        simp only [Finset.card_univ, Fintype.card_fin] at hcard
        have hqpos : 0 < q := by
          have := c0.isLt; omega
        omega
      have hex_pair : ∃ v1 v2 : Fin n, v1 ≠ v2 ∧ f v1 = f v2 := by
        by_contra hall
        push_neg at hall
        exact hnot_inj fun v1 v2 h => by by_contra hne; exact hall v1 v2 hne h
      obtain ⟨v1, v2, hv12, hfv12⟩ := hex_pair
      let f1 : Fin n → Fin q := fun v => if v = v1 then c0 else f v
      have href1 : ∀ u v : Fin n, f1 u = f1 v → f u = f v := by
        intro u v heq
        dsimp only [f1] at heq
        by_cases hu : u = v1 <;> by_cases hv : v = v1
        · rw [hu, hv]
        · subst hu; simp only [↓reduceIte, hv] at heq; exact False.elim (hc0_no v heq.symm)
        · subst hv; simp only [hu, ↓reduceIte] at heq; exact False.elim (hc0_no u heq)
        · simp only [hu, hv, ↓reduceIte] at heq; exact heq
      have hemp_eq : emptySet f1 = (emptySet f).erase c0 := by
        ext c
        simp only [emptySet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        constructor
        · intro hno
          refine ⟨?_, ?_⟩
          · rintro rfl
            apply hno
            exact ⟨v1, by simp [f1]⟩
          · rintro ⟨v, rfl⟩
            by_cases hv : v = v1
            · subst hv
              exact hno ⟨v2, by simp [f1, hv12.symm, hfv12.symm]⟩
            · exact hno ⟨v, by simp [f1, hv]⟩
        · rintro ⟨hne_c0, hno⟩ ⟨v, hv⟩
          dsimp only [f1] at hv
          by_cases hv1 : v = v1
          · subst hv1; simp at hv; exact hne_c0 hv.symm
          · simp [hv1] at hv; exact hno ⟨v, hv⟩
      have hcard1 : (emptySet f1).card = k := by
        rw [hemp_eq, Finset.card_erase_of_mem hc0, hfk]
        omega
      obtain ⟨g', hsurj, href2⟩ := ih f1 hcard1
      exact ⟨g', hsurj, fun u v h => href1 u v (href2 u v h)⟩

/-- Factoring balanced coarsenings of a surjective `g : Fin n → Fin q` through maps `h : Fin q → Fin r`. -/
lemma hits_eq_block_groupings {n r q m : ℕ} (hm : m = n / r)
    (g : Fin n → Fin q) (hsurj : Function.Surjective g) :
    let sz : Fin q → ℕ := fun c => (Finset.univ.filter (fun v : Fin n => g v = c)).card
    let Bal := Finset.univ.filter (fun x : Fin n → Fin r =>
      ∀ a : Fin r, (Finset.univ.filter (fun v : Fin n => x v = a)).card = m)
    (Bal.filter (fun x => ∀ u v : Fin n, g u = g v → x u = x v)).card =
      (Finset.univ.filter (fun h : Fin q → Fin r =>
        ∀ a : Fin r, ∑ c ∈ Finset.univ.filter (fun c : Fin q => h c = a), sz c = m)).card := by
  let sz : Fin q → ℕ := fun c => (Finset.univ.filter (fun v : Fin n => g v = c)).card
  let Bal := Finset.univ.filter (fun x : Fin n → Fin r =>
    ∀ a : Fin r, (Finset.univ.filter (fun v : Fin n => x v = a)).card = m)
  let H := Finset.univ.filter (fun h : Fin q → Fin r =>
    ∀ a : Fin r, ∑ c ∈ Finset.univ.filter (fun c : Fin q => h c = a), sz c = m)
  have hfib_sum : ∀ (h : Fin q → Fin r) (a : Fin r),
      (Finset.univ.filter (fun v : Fin n => h (g v) = a)).card =
        ∑ c ∈ Finset.univ.filter (fun c : Fin q => h c = a), sz c := by
    intro h a
    have hEq : Finset.univ.filter (fun v : Fin n => h (g v) = a) =
        (Finset.univ.filter (fun c : Fin q => h c = a)).biUnion
          (fun c => Finset.univ.filter (fun v : Fin n => g v = c)) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      exact ⟨fun hv => ⟨g v, hv, rfl⟩, fun ⟨c, hc, hgv⟩ => by rw [hgv]; exact hc⟩
    rw [hEq, Finset.card_biUnion]
    intro c1 _ c2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have e1 := (Finset.mem_filter.mp hv1).2
    have e2 := (Finset.mem_filter.mp hv2).2
    exact hne (e1.symm.trans e2)
  dsimp only
  symm
  refine Finset.card_bij (fun h _ => h ∘ g) ?_ ?_ ?_
  · intro h hh
    have hh_prop := (Finset.mem_filter.mp hh).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a => ?_⟩, ?_⟩
    · dsimp only [Function.comp_apply]
      rw [hfib_sum h a, hh_prop a]
    · intro u v huv; simp [huv]
  · intro h1 _ h2 _ heq
    funext c
    obtain ⟨v, rfl⟩ := hsurj c
    exact congrFun heq v
  · intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hx_bal, hcompat⟩
    have hx_card := (Finset.mem_filter.mp hx_bal).2
    choose inv hinv using hsurj
    let h : Fin q → Fin r := fun c => x (inv c)
    have hcomp : h ∘ g = x := by
      funext v
      exact hcompat (inv (g v)) v (hinv (g v))
    refine ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a => ?_⟩, hcomp⟩
    rw [← hfib_sum h a]
    have hcomp_v : ∀ v : Fin n, h (g v) = x v := congrFun hcomp
    simp_rw [hcomp_v]
    exact hx_card a

/-! ### Section 3: Case 1 (`q = r + 1`) Grouping Bound and Attainment -/

lemma case1_grouping_bound {r m : ℕ} (hr : 2 ≤ r) (hm : 2 ≤ m)
    (sz : Fin (r + 1) → ℕ) (hpos : ∀ c, 1 ≤ sz c) :
    let H := Finset.univ.filter (fun h : Fin (r + 1) → Fin r =>
      ∀ a : Fin r, ∑ c ∈ Finset.univ.filter (fun c : Fin (r + 1) => h c = a), sz c = m)
    H.card ≤ r.factorial := by
  let H := Finset.univ.filter (fun h : Fin (r + 1) → Fin r =>
    ∀ a : Fin r, ∑ c ∈ Finset.univ.filter (fun c : Fin (r + 1) => h c = a), sz c = m)
  by_cases hHne : H.Nonempty
  · obtain ⟨h0, hh0⟩ := hHne
    have hh0_sum := (Finset.mem_filter.mp hh0).2
    have hh0_surj : Function.Surjective h0 := by
      intro a
      by_contra hno
      have hemp : Finset.univ.filter (fun c : Fin (r + 1) => h0 c = a) = ∅ := by
        ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hc; exact hno ⟨c, hc⟩
      have h0m := hh0_sum a
      rw [hemp, Finset.sum_empty] at h0m
      omega
    -- Every valid h ∈ H has the exact same kernel as h0 (`h c1 = h c2 ↔ h0 c1 = h0 c2`)
    -- Proof: any singleton fiber {c} of h0 has sz c = m, so in any h ∈ H, {c} must also be a singleton fiber!
    -- Wait: let's prove `h0 u ≠ h0 v → sz u = m ∨ sz v = m`!
    -- Since ∑_{a : Fin r} |h0⁻¹(a)| = r + 1 and each |h0⁻¹(a)| ≥ 1, at most ONE fiber of h0 has size ≥ 2!
    have hat_most_one_pair : ∀ a1 a2 : Fin r, a1 ≠ a2 →
        (Finset.univ.filter (fun c => h0 c = a1)).card ≤ 1 ∨
        (Finset.univ.filter (fun c => h0 c = a2)).card ≤ 1 := by
      intro a1 a2 hne12
      by_contra hboth
      push_neg at hboth
      have hge1 : ∀ a : Fin r, 1 ≤ (Finset.univ.filter (fun c => h0 c = a)).card := by
        intro a
        obtain ⟨c, hc⟩ := hh0_surj a
        exact Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩⟩
      have htot : ∑ a : Fin r, (Finset.univ.filter (fun c => h0 c = a)).card = r + 1 := by
        have h := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin (r + 1))))
          (t := (Finset.univ : Finset (Fin r))) (g := h0) (fun _ _ => Finset.mem_univ _) (fun _ => 1)
        simpa using h
      have hrest : ∑ a ∈ (Finset.univ.erase a1).erase a2,
          (Finset.univ.filter (fun c => h0 c = a)).card ≥ r - 2 := by
        calc _ ≥ ∑ _a ∈ (Finset.univ.erase a1).erase a2, 1 :=
              Finset.sum_le_sum fun a _ => hge1 a
          _ = ((Finset.univ.erase a1).erase a2).card := by simp
          _ = r - 2 := by
              rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne12.symm, Finset.mem_univ _⟩),
                  Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
              omega
      have hdecomp : ∑ a : Fin r, (Finset.univ.filter (fun c => h0 c = a)).card =
          (Finset.univ.filter (fun c => h0 c = a1)).card +
          (Finset.univ.filter (fun c => h0 c = a2)).card +
          ∑ a ∈ (Finset.univ.erase a1).erase a2, (Finset.univ.filter (fun c => h0 c = a)).card := by
        have h1 := Finset.add_sum_erase Finset.univ
          (fun a => (Finset.univ.filter (fun c => h0 c = a)).card) (Finset.mem_univ a1)
        have h2 := Finset.add_sum_erase (Finset.univ.erase a1)
          (fun a => (Finset.univ.filter (fun c => h0 c = a)).card)
          (Finset.mem_erase.mpr ⟨hne12.symm, Finset.mem_univ a2⟩)
        omega
      omega
    have hsing_sz : ∀ c : Fin (r + 1),
        (Finset.univ.filter (fun x => h0 x = h0 c)).card ≤ 1 → sz c = m := by
      intro c hle1
      have hmem : c ∈ Finset.univ.filter (fun x => h0 x = h0 c) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      have hEq : Finset.univ.filter (fun x => h0 x = h0 c) = {c} := by
        refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hmem, fun x hx => ?_⟩
        by_contra hne
        have hpair : {x, c} ⊆ Finset.univ.filter (fun y => h0 y = h0 c) := by
          intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hy2
          · exact hx
          · rw [Finset.mem_singleton.mp hy2]; exact hmem
        have hc2 := Finset.card_le_card hpair
        rw [Finset.card_pair hne] at hc2
        omega
      have hs := hh0_sum (h0 c)
      rw [hEq, Finset.sum_singleton] at hs
      exact hs
    have hno_merge_diff : ∀ h ∈ H, ∀ u v : Fin (r + 1), h0 u ≠ h0 v → h u ≠ h v := by
      intro h hh u v hne0 heqh
      have hh_sum := (Finset.mem_filter.mp hh).2
      have hne_uv : u ≠ v := fun huv => hne0 (congrArg h0 huv)
      have hsz_m : sz u = m ∨ sz v = m := by
        rcases hat_most_one_pair (h0 u) (h0 v) hne0 with h1 | h2
        · left; exact hsing_sz u h1
        · right; exact hsing_sz v h2
      have hsub : {u, v} ⊆ Finset.univ.filter (fun x => h x = h u) := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx2
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        · rw [Finset.mem_singleton.mp hx2]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heqh.symm⟩
      have hle := Finset.sum_le_sum_of_subset hsub (f := sz)
      rw [Finset.sum_pair hne_uv, hh_sum (h u)] at hle
      have hp1 := hpos u
      have hp2 := hpos v
      rcases hsz_m with hmu | hmv <;> omega
    -- Also every h ∈ H is surjective and maps r+1 elements to r elements, so it MUST merge the unique h0-pair!
    have hsame_ker : ∀ h ∈ H, ∀ u v : Fin (r + 1), h u = h v ↔ h0 u = h0 v := by
      intro h hh u v
      constructor
      · intro heq; by_contra hne0; exact hno_merge_diff h hh u v hne0 heq
      · intro heq0
        by_cases huv : u = v
        · subst huv; rfl
        · -- Since h cannot be injective (r + 1 > r), there exist x ≠ y with h x = h y,
          -- which forces h0 x = h0 y, and since h0 has only r+1 elements and r fibers, {x, y} = {u, v}!
          have hnot_inj : ¬ Function.Injective h := by
            intro hinj
            have hc := Fintype.card_le_of_injective h hinj
            simp only [Fintype.card_fin] at hc; omega
          have hex : ∃ x y : Fin (r + 1), x ≠ y ∧ h x = h y := by
            by_contra hall; push_neg at hall
            exact hnot_inj fun x y hxy => by by_contra hne; exact hall x y hne hxy
          obtain ⟨x, y, hxy, hhxy⟩ := hex
          have hh0xy : h0 x = h0 y := by
            by_contra hne0; exact hno_merge_diff h hh x y hne0 hhxy
          -- Both {u, v} and {x, y} lie in fibers of size ≥ 2 of h0, so h0 x = h0 u
          have h2u : 2 ≤ (Finset.univ.filter (fun z => h0 z = h0 u)).card := by
            have hsub : {u, v} ⊆ Finset.univ.filter (fun z => h0 z = h0 u) := by
              intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz2
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
              · rw [Finset.mem_singleton.mp hz2]
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq0.symm⟩
            have := Finset.card_le_card hsub
            rwa [Finset.card_pair huv] at this
          have h2x : 2 ≤ (Finset.univ.filter (fun z => h0 z = h0 x)).card := by
            have hsub : {x, y} ⊆ Finset.univ.filter (fun z => h0 z = h0 x) := by
              intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz2
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
              · rw [Finset.mem_singleton.mp hz2]
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh0xy.symm⟩
            have := Finset.card_le_card hsub
            rwa [Finset.card_pair hxy] at this
          have ha_eq : h0 x = h0 u := by
            by_contra hnea
            rcases hat_most_one_pair (h0 x) (h0 u) hnea with h1 | h2 <;> omega
          -- Moreover, the fiber of h0 u has cardinality AT MOST 2 (since total is r+1 and other r-1 fibers ≥ 1)!
          have hle2 : (Finset.univ.filter (fun z => h0 z = h0 u)).card ≤ 2 := by
            have hge1 : ∀ a : Fin r, 1 ≤ (Finset.univ.filter (fun c => h0 c = a)).card := by
              intro a; obtain ⟨c, hc⟩ := hh0_surj a
              exact Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩⟩
            have htot : ∑ a : Fin r, (Finset.univ.filter (fun c => h0 c = a)).card = r + 1 := by
              have hs := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin (r + 1))))
                (t := (Finset.univ : Finset (Fin r))) (g := h0) (fun _ _ => Finset.mem_univ _) (fun _ => 1)
              simpa using hs
            have hdecomp := Finset.add_sum_erase Finset.univ
              (fun a => (Finset.univ.filter (fun c => h0 c = a)).card) (Finset.mem_univ (h0 u))
            have hrest : r - 1 ≤ ∑ a ∈ Finset.univ.erase (h0 u),
                (Finset.univ.filter (fun c => h0 c = a)).card := by
              calc r - 1 = (Finset.univ.erase (h0 u)).card := by
                      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
                _ = ∑ _a ∈ Finset.univ.erase (h0 u), 1 := by simp
                _ ≤ _ := Finset.sum_le_sum fun a _ => hge1 a
            omega
          have hEq_pair : ({u, v} : Finset (Fin (r + 1))) = {x, y} := by
            have hsub1 : ({u, v} : Finset _) ⊆ Finset.univ.filter (fun z => h0 z = h0 u) := by
              intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz2
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
              · rw [Finset.mem_singleton.mp hz2]
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq0.symm⟩
            have hsub2 : ({x, y} : Finset _) ⊆ Finset.univ.filter (fun z => h0 z = h0 u) := by
              intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz2
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_eq⟩
              · rw [Finset.mem_singleton.mp hz2]
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh0xy.symm.trans ha_eq⟩
            have e1 := Finset.eq_of_subset_of_card_le hsub1 (by rw [Finset.card_pair huv]; exact hle2)
            have e2 := Finset.eq_of_subset_of_card_le hsub2 (by rw [Finset.card_pair hxy]; exact hle2)
            exact e1.trans e2.symm
          have hu_mem : u ∈ ({x, y} : Finset _) := by rw [← hEq_pair]; simp
          have hv_mem : v ∈ ({x, y} : Finset _) := by rw [← hEq_pair]; simp
          rcases Finset.mem_insert.mp hu_mem with rfl | hu2 <;>
            rcases Finset.mem_insert.mp hv_mem with rfl | hv2
          · rfl
          · rw [Finset.mem_singleton.mp hv2]; exact hhxy
          · rw [Finset.mem_singleton.mp hu2]; exact hhxy.symm
          · rw [Finset.mem_singleton.mp hu2, Finset.mem_singleton.mp hv2]
    -- Now inject H into Equiv.Perm (Fin r)
    choose sec hsec using hh0_surj
    let toPerm : ∀ h ∈ H, Equiv.Perm (Fin r) := fun h hh =>
      Equiv.ofBijective (fun a => h (sec a))
        ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a1 a2 heq => by
          have := (hsame_ker h hh (sec a1) (sec a2)).mp heq
          rwa [hsec a1, hsec a2] at this, rfl⟩)
    have hinj : ∀ h1 (hh1 : h1 ∈ H) h2 (hh2 : h2 ∈ H),
        toPerm h1 hh1 = toPerm h2 hh2 → h1 = h2 := by
      intro h1 hh1 h2 hh2 heq
      funext c
      have hc1 : h1 c = h1 (sec (h0 c)) := (hsame_ker h1 hh1 c (sec (h0 c))).mpr (hsec (h0 c)).symm
      have hc2 : h2 c = h2 (sec (h0 c)) := (hsame_ker h2 hh2 c (sec (h0 c))).mpr (hsec (h0 c)).symm
      have happ := Equiv.congr_fun heq (h0 c)
      dsimp only [toPerm, Equiv.ofBijective] at happ
      rw [hc1, hc2]
      exact happ
    have hle_perm : H.card ≤ (Finset.univ : Finset (Equiv.Perm (Fin r))).card :=
      Finset.card_le_card_of_injOn (fun h => if hh : h ∈ H then toPerm h hh else Equiv.refl _)
        (fun _ _ => Finset.mem_univ _)
        (fun h1 hh1 h2 hh2 heq => by
          have hh1' : h1 ∈ H := hh1
          have hh2' : h2 ∈ H := hh2
          dsimp only at heq
          rw [dif_pos hh1', dif_pos hh2'] at heq
          exact hinj h1 hh1' h2 hh2' heq)
    simpa [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] using hle_perm
  · rw [Finset.not_nonempty_iff_eq_empty] at hHne
    change H.card ≤ r.factorial
    rw [hHne]; simp

lemma case1_template_exists {n r m : ℕ} (hr : 2 ≤ r) (hN : n = r * m) (hqn : r + 1 ≤ n) :
    ∃ g0 : Fin n → Fin (r + 1),
      let Bal := Finset.univ.filter (fun x : Fin n → Fin r =>
        ∀ a : Fin r, (Finset.univ.filter (fun v : Fin n => x v = a)).card = m)
      (Bal.filter (fun x => ∀ u v : Fin n, g0 u = g0 v → x u = x v)).card = r.factorial := by
  have hm2 : 2 ≤ m := by
    by_contra hlt
    have hm1 : m ≤ 1 := by omega
    have : r * m ≤ r * 1 := Nat.mul_le_mul_left r hm1
    omega
  let g0 : Fin n → Fin (r + 1) := fun v =>
    if v.val = n - 1 then ⟨r, by omega⟩
    else ⟨v.val / m, by
      have : v.val / m < r := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← hN]; exact v.isLt)
      omega⟩
  have hsurj : Function.Surjective g0 := by
    intro c
    by_cases hcr : c.val < r
    · refine ⟨⟨c.val * m, by
        have : (c.val + 1) * m ≤ r * m := Nat.mul_le_mul_right m hcr
        have h2 : c.val * m + m = (c.val + 1) * m := by ring
        omega⟩, ?_⟩
      have hne : c.val * m ≠ n - 1 := by
        have : (c.val + 1) * m ≤ r * m := Nat.mul_le_mul_right m hcr
        have h2 : c.val * m + m = (c.val + 1) * m := by ring
        omega
      dsimp only [g0]
      rw [if_neg hne]
      ext; dsimp only
      rw [Nat.mul_div_cancel _ (by omega)]
    · have hceq : c.val = r := by have := c.isLt; omega
      refine ⟨⟨n - 1, by omega⟩, ?_⟩
      dsimp only [g0]
      rw [if_pos rfl]
      ext
      exact hceq.symm
  let sz : Fin (r + 1) → ℕ := fun c => (Finset.univ.filter (fun v : Fin n => g0 v = c)).card
  have hpos : ∀ c, 1 ≤ sz c := by
    intro c
    obtain ⟨v, hv⟩ := hsurj c
    exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
  -- Construct canonical valid grouping h0 merging r - 1 and r into r - 1
  let h0 : Fin (r + 1) → Fin r := fun c =>
    if h : c.val < r then ⟨c.val, h⟩ else ⟨r - 1, by omega⟩
  have hh0_fib : ∀ a : Fin r,
      ∑ c ∈ Finset.univ.filter (fun c : Fin (r + 1) => h0 c = a), sz c = m := by
    intro a
    rw [← (by
      have hEq : Finset.univ.filter (fun v : Fin n => h0 (g0 v) = a) =
          (Finset.univ.filter (fun c : Fin (r + 1) => h0 c = a)).biUnion
            (fun c => Finset.univ.filter (fun v : Fin n => g0 v = c)) := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
        exact ⟨fun hv => ⟨g0 v, hv, rfl⟩, fun ⟨c, hc, hgv⟩ => by rw [hgv]; exact hc⟩
      rw [hEq, Finset.card_biUnion]
      intro c1 _ c2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro v hv1 hv2; exact hne ((Finset.mem_filter.mp hv1).2.symm.trans (Finset.mem_filter.mp hv2).2) :
      (Finset.univ.filter (fun v : Fin n => h0 (g0 v) = a)).card =
        ∑ c ∈ Finset.univ.filter (fun c : Fin (r + 1) => h0 c = a), sz c)]
    have hhg_eq : h0 ∘ g0 = canonBal hN (by omega) := by
      funext v
      dsimp only [Function.comp_apply, g0, h0, canonBal]
      by_cases hv : v.val = n - 1
      · simp only [hv, ↓reduceIte, lt_self_iff_false, ↓reduceDIte]
        ext; dsimp only
        have hn1 : n - 1 = (r - 1) * m + (m - 1) := by
          have : r * m = (r - 1) * m + m := by
            have hr1 : r = (r - 1) + 1 := by omega
            conv_lhs => rw [hr1]
            ring
          omega
        rw [hn1, Nat.mul_comm (r - 1) m, Nat.mul_add_div (by omega),
            Nat.div_eq_of_lt (by omega), add_zero]
      · simp only [hv, ↓reduceIte]
        have hlt : v.val / m < r := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← hN]; exact v.isLt)
        rw [dif_pos hlt]
    have hcomp_v : ∀ v : Fin n, h0 (g0 v) = canonBal hN (by omega) v := congrFun hhg_eq
    simp_rw [hcomp_v]
    exact canonBal_fiber_card hN (by omega) a
  refine ⟨g0, ?_⟩
  have hm_eq : m = n / r := by rw [hN, Nat.mul_div_right _ (by omega)]
  dsimp only
  rw [hits_eq_block_groupings hm_eq g0 hsurj]
  let H := Finset.univ.filter (fun h : Fin (r + 1) → Fin r =>
    ∀ a : Fin r, ∑ c ∈ Finset.univ.filter (fun c : Fin (r + 1) => h c = a), sz c = m)
  have hle : H.card ≤ r.factorial := case1_grouping_bound hr hm2 sz hpos
  have hge : r.factorial ≤ H.card := by
    have hsurj_h0 : Function.Surjective h0 := by
      intro a
      exact ⟨⟨a.val, by omega⟩, by dsimp only [h0]; rw [dif_pos a.isLt]⟩
    have hinj : Function.Injective (fun π : Equiv.Perm (Fin r) => π ∘ h0) := by
      intro π1 π2 heq
      ext a
      obtain ⟨c, rfl⟩ := hsurj_h0 a
      exact congrArg Fin.val (congrFun heq c)
    have hmaps : ∀ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin r))), (π ∘ h0) ∈ H := by
      intro π _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a => ?_⟩
      have hEq : Finset.univ.filter (fun c : Fin (r + 1) => (π ∘ h0) c = a) =
          Finset.univ.filter (fun c : Fin (r + 1) => h0 c = π.symm a) := by
        ext c; simp [Equiv.eq_symm_apply]
      rw [hEq, hh0_fib (π.symm a)]
    have hc := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Equiv.Perm (Fin r))))
      (t := H) (fun π => π ∘ h0) (fun π hπ => hmaps π hπ) (fun _ _ _ _ h => hinj h)
    simpa [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] using hc
  change H.card = r.factorial
  omega

/-! ### Section 4: Case 2 (`r ∣ q ∧ q ∣ n`) Factorial Convexity and Grouping Bound -/

/-- Sorting permutation for any map `h : Fin q → Fin r`. -/
lemma exists_monotone_perm {r : ℕ} (hr : 0 < r) :
    ∀ (q : ℕ) (h : Fin q → Fin r), ∃ π : Equiv.Perm (Fin q), Monotone (h ∘ π)
  | 0, _ => ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
  | q + 1, h => by
      have hne : (Finset.univ : Finset (Fin (q + 1))).Nonempty := ⟨0, Finset.mem_univ 0⟩
      obtain ⟨i0, _, hi0⟩ := Finset.exists_min_image Finset.univ h hne
      let τ : Equiv.Perm (Fin (q + 1)) := Equiv.swap 0 i0
      obtain ⟨π', hmono'⟩ := exists_monotone_perm hr q (fun j : Fin q => h (τ j.succ))
      let liftPerm : Equiv.Perm (Fin (q + 1)) :=
        { toFun := Fin.cases 0 (fun j => (π' j).succ)
          invFun := Fin.cases 0 (fun j => (π'.symm j).succ)
          left_inv := fun i => by cases i using Fin.cases <;> simp
          right_inv := fun i => by cases i using Fin.cases <;> simp }
      refine ⟨liftPerm.trans τ, fun i j hij => ?_⟩
      cases i using Fin.cases with
      | zero =>
          cases j using Fin.cases with
          | zero => exact le_rfl
          | succ j' =>
              have hl0 : liftPerm 0 = 0 := rfl
              have hlj : liftPerm j'.succ = (π' j').succ := rfl
              dsimp only [Function.comp_apply, Equiv.trans_apply]
              rw [hl0, hlj]
              dsimp only [τ]
              rw [Equiv.swap_apply_left]
              exact hi0 _ (Finset.mem_univ _)
      | succ i' =>
          cases j using Fin.cases with
          | zero => exact False.elim (Nat.not_succ_le_zero i'.val hij)
          | succ j' =>
              have hij' : i' ≤ j' := Fin.succ_le_succ_iff.mp hij
              dsimp only [Function.comp_apply, Equiv.trans_apply, liftPerm, Fin.cases_succ]
              exact hmono' hij'

/-- Two monotone maps `Fin q → Fin r` with equal fiber sizes are identical. -/
lemma monotone_eq_of_fiber_card_eq {q r : ℕ} (g1 g2 : Fin q → Fin r)
    (hm1 : Monotone g1) (hm2 : Monotone g2)
    (hcard : ∀ a : Fin r,
      (Finset.univ.filter (fun i : Fin q => g1 i = a)).card =
      (Finset.univ.filter (fun i : Fin q => g2 i = a)).card) :
    g1 = g2 := by
  by_contra hne
  have hex : (Finset.univ.filter (fun i : Fin q => g1 i ≠ g2 i)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hne; funext i
    by_contra hi
    have : i ∈ Finset.univ.filter (fun j : Fin q => g1 j ≠ g2 j) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    rw [hemp] at this
    exact Finset.notMem_empty _ this
  obtain ⟨i0, hi0_mem, hi0_min⟩ :=
    Finset.exists_min_image (Finset.univ.filter (fun i : Fin q => g1 i ≠ g2 i)) id hex
  have hi0_ne : g1 i0 ≠ g2 i0 := (Finset.mem_filter.mp hi0_mem).2
  have hlt_eq : ∀ j : Fin q, j < i0 → g1 j = g2 j := by
    intro j hj
    by_contra hjne
    have hle := hi0_min j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjne⟩)
    exact not_le_of_gt hj hle
  -- Both ≤ a sublevel sets have the same cardinality for every a : Fin r
  have hsub_card : ∀ a : Fin r,
      (Finset.univ.filter (fun i : Fin q => g1 i ≤ a)).card =
      (Finset.univ.filter (fun i : Fin q => g2 i ≤ a)).card := by
    intro a
    have hsplit : ∀ g : Fin q → Fin r,
        (Finset.univ.filter (fun i : Fin q => g i ≤ a)).card =
        ∑ b ∈ Finset.univ.filter (fun b : Fin r => b ≤ a),
          (Finset.univ.filter (fun i : Fin q => g i = b)).card := by
      intro g
      have hEq : Finset.univ.filter (fun i : Fin q => g i ≤ a) =
          (Finset.univ.filter (fun b : Fin r => b ≤ a)).biUnion
            (fun b => Finset.univ.filter (fun i : Fin q => g i = b)) := by
        ext i; simp
      rw [hEq, Finset.card_biUnion]
      intro b1 _ b2 _ hneb
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro i h1 h2
      exact hneb ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hsplit g1, hsplit g2]
    exact Finset.sum_congr rfl fun b _ => hcard b
  rcases lt_or_gt_of_ne hi0_ne with h12 | h21
  · -- g1 i0 < g2 i0: let a = g1 i0
    let a := g1 i0
    have hsub : Insert.insert i0 (Finset.univ.filter (fun j : Fin q => g2 j ≤ a)) ⊆
        Finset.univ.filter (fun j : Fin q => g1 j ≤ a) := by
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj2
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
      · have hg2 : g2 j ≤ a := (Finset.mem_filter.mp hj2).2
        have hj_lt : j < i0 := by
          by_contra hge
          have hle_i0 : i0 ≤ j := not_lt.mp hge
          have := hm2 hle_i0
          exact not_lt_of_ge (hg2.trans (le_refl a)) (lt_of_lt_of_le h12 this)
        rw [← hlt_eq j hj_lt] at hg2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg2⟩
    have hnot : i0 ∉ Finset.univ.filter (fun j : Fin q => g2 j ≤ a) := by
      intro hm; exact not_lt_of_ge (Finset.mem_filter.mp hm).2 h12
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot, hsub_card a] at hc
    omega
  · -- g2 i0 < g1 i0: symmetric with a = g2 i0
    let a := g2 i0
    have hsub : Insert.insert i0 (Finset.univ.filter (fun j : Fin q => g1 j ≤ a)) ⊆
        Finset.univ.filter (fun j : Fin q => g2 j ≤ a) := by
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj1
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
      · have hg1 : g1 j ≤ a := (Finset.mem_filter.mp hj1).2
        have hj_lt : j < i0 := by
          by_contra hge
          have hle_i0 : i0 ≤ j := not_lt.mp hge
          have := hm1 hle_i0
          exact not_lt_of_ge hg1 (lt_of_lt_of_le h21 this)
        rw [hlt_eq j hj_lt] at hg1
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg1⟩
    have hnot : i0 ∉ Finset.univ.filter (fun j : Fin q => g1 j ≤ a) := by
      intro hm; exact not_lt_of_ge (Finset.mem_filter.mp hm).2 h21
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot, ← hsub_card a] at hc
    omega

/-- Product of factorials convexity: if `∑_{a : Fin r} len a = r * c`, then `(c!)^r ≤ ∏_a (len a)!`. -/
lemma prod_factorial_ge_pow {r c : ℕ} (len : Fin r → ℕ) (hsum : ∑ a : Fin r, len a = r * c) :
    (c.factorial) ^ r ≤ ∏ a : Fin r, (len a).factorial := by
  let imb : (Fin r → ℕ) → ℕ := fun f => ∑ a : Fin r, (f a - c)
  suffices ∀ D : ℕ, ∀ f : Fin r → ℕ, ∑ a : Fin r, f a = r * c → imb f = D →
      (c.factorial) ^ r ≤ ∏ a : Fin r, (f a).factorial by
    exact this (imb len) len hsum rfl
  intro D
  induction D with
  | zero =>
      intro f hf_sum himb0
      have hle_c : ∀ a : Fin r, f a ≤ c := by
        intro a
        have h0 : f a - c = 0 := by
          have := Finset.sum_eq_zero_iff.mp himb0 a (Finset.mem_univ a)
          exact this
        omega
      have heq_c : ∀ a : Fin r, f a = c := by
        intro a
        by_contra hne
        have hlt : f a < c := lt_of_le_of_ne (hle_c a) hne
        have hsum_lt : ∑ b : Fin r, f b < ∑ _b : Fin r, c :=
          Finset.sum_lt_sum (fun b _ => hle_c b) ⟨a, Finset.mem_univ a, hlt⟩
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum_lt
        omega
      simp_rw [heq_c]
      simp
  | succ D ih =>
      intro f hf_sum himb
      have hex_gt : ∃ a1 : Fin r, c < f a1 := by
        by_contra hall
        push_neg at hall
        have hz : imb f = 0 := Finset.sum_eq_zero fun a _ => Nat.sub_eq_zero_of_le (hall a)
        omega
      obtain ⟨a1, ha1⟩ := hex_gt
      have hex_lt : ∃ a2 : Fin r, f a2 < c := by
        by_contra hall
        push_neg at hall
        have hsum_gt : ∑ _b : Fin r, c < ∑ b : Fin r, f b :=
          Finset.sum_lt_sum (fun b _ => hall b) ⟨a1, Finset.mem_univ a1, ha1⟩
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum_gt
        omega
      obtain ⟨a2, ha2⟩ := hex_lt
      have hne12 : a1 ≠ a2 := fun h => by subst h; omega
      let f' : Fin r → ℕ := fun a =>
        if a = a1 then f a1 - 1 else if a = a2 then f a2 + 1 else f a
      have hf'_sum : ∑ a : Fin r, f' a = r * c := by
        have h1 := Finset.add_sum_erase Finset.univ f' (Finset.mem_univ a1)
        have h2 := Finset.add_sum_erase (Finset.univ.erase a1) f'
          (Finset.mem_erase.mpr ⟨hne12.symm, Finset.mem_univ a2⟩)
        have h3 := Finset.add_sum_erase Finset.univ f (Finset.mem_univ a1)
        have h4 := Finset.add_sum_erase (Finset.univ.erase a1) f
          (Finset.mem_erase.mpr ⟨hne12.symm, Finset.mem_univ a2⟩)
        have hrest : ∑ a ∈ (Finset.univ.erase a1).erase a2, f' a =
            ∑ a ∈ (Finset.univ.erase a1).erase a2, f a := by
          refine Finset.sum_congr rfl fun a ha => ?_
          have na2 : a ≠ a2 := (Finset.mem_erase.mp ha).1
          have na1 : a ≠ a1 := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
          simp [f', na1, na2]
        have v1 : f' a1 = f a1 - 1 := by simp [f']
        have v2 : f' a2 = f a2 + 1 := by simp [f', hne12.symm]
        omega
      have hf'_imb : imb f' = D := by
        dsimp only [imb] at himb ⊢
        have h1 := Finset.add_sum_erase Finset.univ (fun a => f' a - c) (Finset.mem_univ a1)
        have h2 := Finset.add_sum_erase (Finset.univ.erase a1) (fun a => f' a - c)
          (Finset.mem_erase.mpr ⟨hne12.symm, Finset.mem_univ a2⟩)
        have h3 := Finset.add_sum_erase Finset.univ (fun a => f a - c) (Finset.mem_univ a1)
        have h4 := Finset.add_sum_erase (Finset.univ.erase a1) (fun a => f a - c)
          (Finset.mem_erase.mpr ⟨hne12.symm, Finset.mem_univ a2⟩)
        have hrest : ∑ a ∈ (Finset.univ.erase a1).erase a2, (f' a - c) =
            ∑ a ∈ (Finset.univ.erase a1).erase a2, (f a - c) := by
          refine Finset.sum_congr rfl fun a ha => ?_
          have na2 : a ≠ a2 := (Finset.mem_erase.mp ha).1
          have na1 : a ≠ a1 := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
          simp [f', na1, na2]
        have v1 : f' a1 - c = (f a1 - c) - 1 := by dsimp only [f']; simp; omega
        have v2 : f' a2 - c = 0 := by dsimp only [f']; simp [hne12.symm]; omega
        have u2 : f a2 - c = 0 := by omega
        omega
      have hstep_le : ∏ a : Fin r, (f' a).factorial ≤ ∏ a : Fin r, (f a).factorial := by
        have p1 := Finset.mul_prod_erase Finset.univ (fun a => (f' a).factorial) (Finset.mem_univ a1)
        have p2 := Finset.mul_prod_erase (Finset.univ.erase a1) (fun a => (f' a).factorial)
          (Finset.mem_erase.mpr ⟨hne12.symm, Finset.mem_univ a2⟩)
        have q1 := Finset.mul_prod_erase Finset.univ (fun a => (f a).factorial) (Finset.mem_univ a1)
        have q2 := Finset.mul_prod_erase (Finset.univ.erase a1) (fun a => (f a).factorial)
          (Finset.mem_erase.mpr ⟨hne12.symm, Finset.mem_univ a2⟩)
        have hrest : ∏ a ∈ (Finset.univ.erase a1).erase a2, (f' a).factorial =
            ∏ a ∈ (Finset.univ.erase a1).erase a2, (f a).factorial := by
          refine Finset.prod_congr rfl fun a ha => ?_
          have na2 : a ≠ a2 := (Finset.mem_erase.mp ha).1
          have na1 : a ≠ a1 := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
          simp [f', na1, na2]
        rw [← p1, ← p2, ← q1, ← q2, hrest, ← mul_assoc, ← mul_assoc]
        refine Nat.mul_le_mul_right _ ?_
        have v1 : f' a1 = f a1 - 1 := by simp [f']
        have v2 : f' a2 = f a2 + 1 := by simp [f', hne12.symm]
        rw [v1, v2, Nat.factorial_succ]
        have hfa1 : (f a1).factorial = f a1 * (f a1 - 1).factorial := by
          conv_lhs => rw [show f a1 = (f a1 - 1) + 1 by omega]
          rw [Nat.factorial_succ, show f a1 - 1 + 1 = f a1 by omega]
        rw [hfa1]
        have hle_num : f a2 + 1 ≤ f a1 := by omega
        calc (f a1 - 1).factorial * ((f a2 + 1) * (f a2).factorial)
            = (f a2 + 1) * ((f a1 - 1).factorial * (f a2).factorial) := by ring
          _ ≤ f a1 * ((f a1 - 1).factorial * (f a2).factorial) := Nat.mul_le_mul_right _ hle_num
          _ = f a1 * (f a1 - 1).factorial * (f a2).factorial := by ring
      exact (ih f' hf'_sum hf'_imb).trans hstep_le

/-- Case 2 grouping bound: `((q / r)!)^r * |H| ≤ q!`. -/
lemma case2_grouping_bound {r q m : ℕ} (hr : 2 ≤ r) (hrq : r ∣ q)
    (sz : Fin q → ℕ) (hpos : ∀ k : Fin q, 1 ≤ sz k) :
    let H := Finset.univ.filter (fun h : Fin q → Fin r =>
      ∀ a : Fin r, ∑ k ∈ Finset.univ.filter (fun k : Fin q => h k = a), sz k = m)
    ((q / r).factorial ^ r) * H.card ≤ q.factorial := by
  let c := q / r
  have hq_eq : q = r * c := (Nat.mul_div_cancel' hrq).symm
  let H := Finset.univ.filter (fun h : Fin q → Fin r =>
    ∀ a : Fin r, ∑ k ∈ Finset.univ.filter (fun k : Fin q => h k = a), sz k = m)
  -- Compatibility relation `Monotone (h ∘ π)` between `h ∈ H` and `π : Perm (Fin q)`
  -- 1) For each π, at most one h ∈ H satisfies Monotone (h ∘ π)
  have huniq_h : ∀ (π : Equiv.Perm (Fin q)) (h1 : Fin q → Fin r), h1 ∈ H →
      ∀ (h2 : Fin q → Fin r), h2 ∈ H → Monotone (h1 ∘ π) → Monotone (h2 ∘ π) → h1 = h2 := by
    intro π h1 hh1 h2 hh2 hm1 hm2
    have hs1 := (Finset.mem_filter.mp hh1).2
    have hs2 := (Finset.mem_filter.mp hh2).2
    suffices h1 ∘ π = h2 ∘ π by
      funext k
      have := congrFun this (π.symm k)
      simpa using this
    by_contra hne
    have hex : (Finset.univ.filter (fun i : Fin q => h1 (π i) ≠ h2 (π i))).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      apply hne; funext i
      by_contra hi
      have : i ∈ Finset.univ.filter (fun j : Fin q => h1 (π j) ≠ h2 (π j)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      rw [hemp] at this; exact Finset.notMem_empty _ this
    obtain ⟨i0, hi0_mem, hi0_min⟩ :=
      Finset.exists_min_image (Finset.univ.filter (fun i : Fin q => h1 (π i) ≠ h2 (π i))) id hex
    have hi0_ne : h1 (π i0) ≠ h2 (π i0) := (Finset.mem_filter.mp hi0_mem).2
    have hlt_eq : ∀ j : Fin q, j < i0 → h1 (π j) = h2 (π j) := by
      intro j hj; by_contra hjne
      exact not_le_of_gt hj (hi0_min j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjne⟩))
    have hsub_sum : ∀ h ∈ H, ∀ a : Fin r,
        ∑ i ∈ Finset.univ.filter (fun i : Fin q => h (π i) ≤ a), sz (π i) = (a.val + 1) * m := by
      intro h hh a
      have hhs := (Finset.mem_filter.mp hh).2
      have hbij_pi : ∑ i ∈ Finset.univ.filter (fun i : Fin q => h (π i) ≤ a), sz (π i) =
          ∑ k ∈ Finset.univ.filter (fun k : Fin q => h k ≤ a), sz k := by
        refine Finset.sum_bij (fun i _ => π i) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
        · intro i1 _ i2 _ heq; exact π.injective heq
        · intro k hk
          refine ⟨π.symm k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, π.apply_symm_apply k⟩
          simpa using (Finset.mem_filter.mp hk).2
      rw [hbij_pi]
      have hEq : Finset.univ.filter (fun k : Fin q => h k ≤ a) =
          (Finset.univ.filter (fun b : Fin r => b ≤ a)).biUnion
            (fun b => Finset.univ.filter (fun k : Fin q => h k = b)) := by
        ext k; simp
      rw [hEq, Finset.sum_biUnion]
      · simp_rw [hhs]
        rw [Finset.sum_const, smul_eq_mul]
        have hcard_le : (Finset.univ.filter (fun b : Fin r => b ≤ a)).card = a.val + 1 := by
          have hbij_fin : Finset.univ.filter (fun b : Fin r => b ≤ a) =
              (Finset.range (a.val + 1)).attach.image
                (fun x => ⟨x.1, by have := Finset.mem_range.mp x.2; have := a.isLt; omega⟩) := by
            ext b
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_attach]
            constructor
            · intro hba
              refine ⟨⟨b.val, Finset.mem_range.mpr (Nat.lt_succ_of_le hba)⟩, rfl⟩
            · rintro ⟨⟨x, hx⟩, rfl⟩
              exact Nat.le_of_lt_succ (Finset.mem_range.mp hx)
          rw [hbij_fin, Finset.card_image_of_injective]
          · rw [Finset.card_attach, Finset.card_range]
          · intro x1 x2 h; ext; exact congrArg Fin.val h
        rw [hcard_le]
      · intro b1 _ b2 _ hneb
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        exact hneb ((Finset.mem_filter.mp hk1).2.symm.trans (Finset.mem_filter.mp hk2).2)
    rcases lt_or_gt_of_ne hi0_ne with h12 | h21
    · let a := h1 (π i0)
      have hsub : Insert.insert i0 (Finset.univ.filter (fun j : Fin q => h2 (π j) ≤ a)) ⊆
          Finset.univ.filter (fun j : Fin q => h1 (π j) ≤ a) := by
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj2
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
        · have hg2 : h2 (π j) ≤ a := (Finset.mem_filter.mp hj2).2
          have hj_lt : j < i0 := by
            by_contra hge
            have := hm2 (not_lt.mp hge)
            exact not_lt_of_ge hg2 (lt_of_lt_of_le h12 this)
          rw [← hlt_eq j hj_lt] at hg2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg2⟩
      have hnot : i0 ∉ Finset.univ.filter (fun j : Fin q => h2 (π j) ≤ a) := by
        intro hm; exact not_lt_of_ge (Finset.mem_filter.mp hm).2 h12
      have hle := Finset.sum_le_sum_of_subset hsub (f := fun j => sz (π j))
      rw [Finset.sum_insert hnot, hsub_sum h1 hh1 a, hsub_sum h2 hh2 a] at hle
      have hp0 := hpos (π i0)
      omega
    · let a := h2 (π i0)
      have hsub : Insert.insert i0 (Finset.univ.filter (fun j : Fin q => h1 (π j) ≤ a)) ⊆
          Finset.univ.filter (fun j : Fin q => h2 (π j) ≤ a) := by
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj1
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
        · have hg1 : h1 (π j) ≤ a := (Finset.mem_filter.mp hj1).2
          have hj_lt : j < i0 := by
            by_contra hge
            have := hm1 (not_lt.mp hge)
            exact not_lt_of_ge hg1 (lt_of_lt_of_le h21 this)
          rw [hlt_eq j hj_lt] at hg1
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg1⟩
      have hnot : i0 ∉ Finset.univ.filter (fun j : Fin q => h1 (π j) ≤ a) := by
        intro hm; exact not_lt_of_ge (Finset.mem_filter.mp hm).2 h21
      have hle := Finset.sum_le_sum_of_subset hsub (f := fun j => sz (π j))
      rw [Finset.sum_insert hnot, hsub_sum h1 hh1 a, hsub_sum h2 hh2 a] at hle
      have hp0 := hpos (π i0)
      omega
  -- 2) For each h ∈ H, |{π : Perm (Fin q) | Monotone (h ∘ π)}| ≥ (c!)^r
  have hcount_pi : ∀ h : Fin q → Fin r,
      c.factorial ^ r ≤ (Finset.univ.filter (fun π : Equiv.Perm (Fin q) => Monotone (h ∘ π))).card := by
    intro h
    obtain ⟨π0, hmono0⟩ := exists_monotone_perm (by omega) q h
    let hsort := h ∘ π0
    have hfib_eq : ∀ a : Fin r,
        (Finset.univ.filter (fun i : Fin q => hsort i = a)).card =
        (Finset.univ.filter (fun k : Fin q => h k = a)).card := by
      intro a
      refine Finset.card_bij (fun i _ => π0 i) ?_ ?_ ?_
      · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
      · intro i1 _ i2 _ heq; exact π0.injective heq
      · intro k hk
        refine ⟨π0.symm k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, π0.apply_symm_apply k⟩
        simpa [hsort] using (Finset.mem_filter.mp hk).2
    have hiff_mono : ∀ π : Equiv.Perm (Fin q), Monotone (h ∘ π) ↔ (∀ i, h (π i) = hsort i) := by
      intro π
      constructor
      · intro hm
        have heq := monotone_eq_of_fiber_card_eq (h ∘ π) hsort hm hmono0 (fun a => by
          rw [hfib_eq a]
          refine Finset.card_bij (fun i _ => π i) ?_ ?_ ?_
          · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
          · intro i1 _ i2 _ heq; exact π.injective heq
          · intro k hk
            refine ⟨π.symm k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, π.apply_symm_apply k⟩
            simpa using (Finset.mem_filter.mp hk).2)
        exact congrFun heq
      · intro hall
        have heq : h ∘ π = hsort := funext hall
        rw [heq]; exact hmono0
    simp_rw [hiff_mono]
    rw [card_perms_fiber_match hsort h hfib_eq]
    simp_rw [hfib_eq]
    refine prod_factorial_ge_pow (fun a => (Finset.univ.filter (fun k : Fin q => h k = a)).card) ?_
    have htot := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin q)))
      (t := (Finset.univ : Finset (Fin r))) (g := h) (fun _ _ => Finset.mem_univ _) (fun _ => 1)
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at htot
    rw [htot, hq_eq]
  -- 3) Double-count pairs (h, π) ∈ H × Perm(Fin q) with Monotone (h ∘ π)
  calc c.factorial ^ r * H.card
      = ∑ _h ∈ H, c.factorial ^ r := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ h ∈ H, (Finset.univ.filter (fun π : Equiv.Perm (Fin q) => Monotone (h ∘ π))).card :=
        Finset.sum_le_sum fun h _ => hcount_pi h
    _ = ∑ π : Equiv.Perm (Fin q), (H.filter (fun h => Monotone (h ∘ π))).card := by
        simp_rw [Finset.card_filter]
        exact Finset.sum_comm
    _ ≤ ∑ _π : Equiv.Perm (Fin q), 1 := by
        refine Finset.sum_le_sum fun π _ => ?_
        exact Finset.card_le_one.mpr fun h1 hh1 h2 hh2 =>
          huniq_h π h1 (Finset.mem_filter.mp hh1).1 h2 (Finset.mem_filter.mp hh2).1
            (Finset.mem_filter.mp hh1).2 (Finset.mem_filter.mp hh2).2
    _ = q.factorial := by
        simp [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

lemma case2_template_exists {n r q m : ℕ} (hr : 2 ≤ r) (hrq_le : r ≤ q) (hN : n = r * m)
    (hrq : r ∣ q) (hqn_div : q ∣ n) (hqn : q ≤ n) :
    ∃ g0 : Fin n → Fin q,
      let Bal := Finset.univ.filter (fun x : Fin n → Fin r =>
        ∀ a : Fin r, (Finset.univ.filter (fun v : Fin n => x v = a)).card = m)
      ((q / r).factorial ^ r) *
        (Bal.filter (fun x => ∀ u v : Fin n, g0 u = g0 v → x u = x v)).card = q.factorial := by
  let s := n / q
  let c := q / r
  have hqpos : 0 < q := by omega
  have hn_eq : n = q * s := (Nat.mul_div_cancel' hqn_div).symm
  have hq_eq : q = r * c := (Nat.mul_div_cancel' hrq).symm
  have hs_pos : 0 < s := by
    rcases Nat.eq_zero_or_pos s with hs0 | hpos
    · dsimp only [s] at hn_eq hs0; rw [hs0, mul_zero] at hn_eq; omega
    · exact hpos
  have hc_pos : 0 < c := by
    rcases Nat.eq_zero_or_pos c with hc0 | hpos
    · dsimp only [c] at hq_eq hc0; rw [hc0, mul_zero] at hq_eq; omega
    · exact hpos
  have hm_cs : m = c * s := by
    have : r * m = r * (c * s) := by rw [← hN, hn_eq, hq_eq, mul_assoc]
    exact Nat.eq_of_mul_eq_mul_left (by omega) this
  let g0 : Fin n → Fin q := canonBal hn_eq hs_pos
  have hg0_card : ∀ k : Fin q, (Finset.univ.filter (fun v : Fin n => g0 v = k)).card = s :=
    canonBal_fiber_card hn_eq hs_pos
  have hg0_surj : Function.Surjective g0 := by
    intro k
    have hc_k := hg0_card k
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter (fun v => g0 v = k)).card)
    exact ⟨v, (Finset.mem_filter.mp hv).2⟩
  refine ⟨g0, ?_⟩
  have hm_eq : m = n / r := by rw [hN, Nat.mul_div_right _ (by omega)]
  dsimp only
  rw [hits_eq_block_groupings hm_eq g0 hg0_surj]
  simp_rw [hg0_card]
  have hiff_c : ∀ h : Fin q → Fin r,
      (∀ a : Fin r, ∑ _k ∈ Finset.univ.filter (fun k : Fin q => h k = a), s = m) ↔
      (∀ a : Fin r, (Finset.univ.filter (fun k : Fin q => h k = a)).card = c) := by
    intro h
    simp only [Finset.sum_const, smul_eq_mul]
    constructor
    · intro hs a
      have ha := hs a
      rw [hm_cs] at ha
      exact Nat.eq_of_mul_eq_mul_right hs_pos ha
    · intro hc a
      rw [hc a, hm_cs]
  simp_rw [hiff_c]
  exact card_balanced_mul_eq_factorial hq_eq hc_pos

/-! ### Section 5: Unified Single-Guess Bound, Averaging, and Symmetry Equalization -/

lemma single_guess_bound {n r q : ℕ} (hr : 2 ≤ r) (hrq_le : r ≤ q) (hqn : q ≤ n)
    (hrn : r ∣ n) (hcase : q = r + 1 ∨ (r ∣ q ∧ q ∣ n)) (g : Fin n → Fin q) :
    let m := n / r
    let b := if q = r + 1 then r else q
    let Bal := Finset.univ.filter (fun x : Fin n → Fin r =>
      ∀ a : Fin r, (Finset.univ.filter (fun v : Fin n => x v = a)).card = m)
    ((b / r).factorial ^ r) *
      (Bal.filter (fun x => ∀ u v : Fin n, g u = g v → x u = x v)).card ≤ b.factorial := by
  let m := n / r
  have hN : n = r * m := (Nat.mul_div_cancel' hrn).symm
  obtain ⟨g', hsurj, href⟩ := exists_surjective_refinement hqn g
  let Bal := Finset.univ.filter (fun x : Fin n → Fin r =>
    ∀ a : Fin r, (Finset.univ.filter (fun v : Fin n => x v = a)).card = m)
  have hmono_hits : (Bal.filter (fun x => ∀ u v, g u = g v → x u = x v)).card ≤
      (Bal.filter (fun x => ∀ u v, g' u = g' v → x u = x v)).card := by
    refine Finset.card_le_card fun x hx => ?_
    rcases Finset.mem_filter.mp hx with ⟨hxb, hxc⟩
    exact Finset.mem_filter.mpr ⟨hxb, fun u v huv => hxc u v (href u v huv)⟩
  let sz : Fin q → ℕ := fun k => (Finset.univ.filter (fun v : Fin n => g' v = k)).card
  have hpos : ∀ k : Fin q, 1 ≤ sz k := by
    intro k; obtain ⟨v, hv⟩ := hsurj k
    exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
  rcases hcase with rfl | ⟨hrq_div, hqn_div⟩
  · -- Case 1: q = r + 1
    dsimp only
    rw [if_pos rfl, Nat.div_self (by omega)]
    simp only [Nat.factorial_one, one_pow, one_mul]
    have hm2 : 2 ≤ m := by
      by_contra hlt
      have : r * m ≤ r * 1 := Nat.mul_le_mul_left r (by omega)
      omega
    refine hmono_hits.trans ?_
    rw [hits_eq_block_groupings rfl g' hsurj]
    exact case1_grouping_bound hr hm2 sz hpos
  · -- Case 2: r ∣ q ∧ q ∣ n (note q ≠ r + 1 since 2 ≤ r and r ∣ q)
    have hne_r1 : q ≠ r + 1 := by
      rintro rfl
      rcases hrq_div with ⟨k, hk⟩
      have hk1 : k ≤ 1 ∨ 2 ≤ k := by omega
      rcases hk1 with hk1 | hk2
      · have : r * k ≤ r * 1 := Nat.mul_le_mul_left r hk1
        omega
      · have : r * 2 ≤ r * k := Nat.mul_le_mul_left r hk2
        omega
    dsimp only
    rw [if_neg hne_r1]
    refine (Nat.mul_le_mul_left _ hmono_hits).trans ?_
    rw [hits_eq_block_groupings rfl g' hsurj]
    exact case2_grouping_bound hr hrq_div sz hpos

lemma optimal_template_exists {n r q : ℕ} (hr : 2 ≤ r) (hrq_le : r ≤ q) (hqn : q ≤ n)
    (hrn : r ∣ n) (hcase : q = r + 1 ∨ (r ∣ q ∧ q ∣ n)) :
    let m := n / r
    let b := if q = r + 1 then r else q
    let Bal := Finset.univ.filter (fun x : Fin n → Fin r =>
      ∀ a : Fin r, (Finset.univ.filter (fun v : Fin n => x v = a)).card = m)
    ∃ g0 : Fin n → Fin q,
      ((b / r).factorial ^ r) *
        (Bal.filter (fun x => ∀ u v : Fin n, g0 u = g0 v → x u = x v)).card = b.factorial := by
  let m := n / r
  have hN : n = r * m := (Nat.mul_div_cancel' hrn).symm
  rcases hcase with rfl | ⟨hrq_div, hqn_div⟩
  · obtain ⟨g0, hg0⟩ := case1_template_exists hr hN hqn
    refine ⟨g0, ?_⟩
    dsimp only at hg0 ⊢
    rw [if_pos rfl, Nat.div_self (by omega)]
    simp only [Nat.factorial_one, one_pow, one_mul]
    exact hg0
  · have hne_r1 : q ≠ r + 1 := by
      rintro rfl
      rcases hrq_div with ⟨k, hk⟩
      have hk1 : k ≤ 1 ∨ 2 ≤ k := by omega
      rcases hk1 with hk1 | hk2
      · have : r * k ≤ r * 1 := Nat.mul_le_mul_left r hk1; omega
      · have : r * 2 ≤ r * k := Nat.mul_le_mul_left r hk2; omega
    obtain ⟨g0, hg0⟩ := case2_template_exists hr hrq_le hN hrq_div hqn_div hqn
    refine ⟨g0, ?_⟩
    dsimp only at hg0 ⊢
    rw [if_neg hne_r1]
    exact hg0

end PEqualNP.Outside.L_lib_3166

open PEqualNP.Outside.L_lib_3166 in
theorem PEqualNP.Outside.L_lib_3166 :
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ n r q : Nat, 2 ≤ r → r ≤ q → q ≤ n → r ∣ n →
  (q = r+1 ∨ (r ∣ q ∧ q ∣ n)) →
  let V := Fin n
  let balanced := fun (x : V → Fin r) =>
    ∀ a, (Finset.univ.filter (fun v => x v = a)).card = n/r
  let score := fun {K : Nat} (A : Fin K → V → Fin q) (x : V → Fin r) =>
    (Finset.univ.filter (fun i => ∀ u v, A i u = A i v → x u = x v)).card
  let b := if q = r+1 then r else q
  let num := b.factorial * ((n/r).factorial)^r
  let den := n.factorial * ((b/r).factorial)^r
  (∀ (K : Nat) (A : Fin K → V → Fin q), 0 < K →
    ∃ x, balanced x ∧ den * score A x ≤ K * num) ∧
  (∃ (K : Nat) (A : Fin K → V → Fin q), 0 < K ∧
    ∀ x, balanced x → den * score A x = K * num) := by
  dsimp only
  intro n r q hr hrq hqn hrn hcase
  let m := n / r
  have hN : n = r * m := (Nat.mul_div_cancel' hrn).symm
  have hm_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with hm0 | hpos
    · dsimp only [m] at hN hm0; rw [hm0, mul_zero] at hN; omega
    · exact hpos
  let b := if q = r + 1 then r else q
  let num := b.factorial * (m.factorial) ^ r
  let den := n.factorial * ((b / r).factorial) ^ r
  let Bal := Finset.univ.filter (fun x : Fin n → Fin r =>
    ∀ a : Fin r, (Finset.univ.filter (fun v : Fin n => x v = a)).card = m)
  have hbal_eq : ∀ x : Fin n → Fin r,
      (∀ a : Fin r, (@Finset.filter (Fin n) (fun v => x v = a) (fun _ => Classical.propDecidable _) Finset.univ).card = m) ↔
      x ∈ Bal := by
    intro x
    simp only [Bal, Finset.mem_filter, Finset.mem_univ, true_and]
    refine forall_congr' fun a => ?_
    have hfeq : (@Finset.filter (Fin n) (fun v => x v = a) (fun _ => Classical.propDecidable _) Finset.univ) =
        Finset.univ.filter (fun v => x v = a) := by
      ext v; simp
    rw [hfeq]
  have hscore_eq : ∀ {K : ℕ} (A : Fin K → Fin n → Fin q) (x : Fin n → Fin r),
      (@Finset.filter (Fin K) (fun i => ∀ u v, A i u = A i v → x u = x v)
        (fun _ => Classical.propDecidable _) Finset.univ).card =
      (Finset.univ.filter (fun i : Fin K => ∀ u v, A i u = A i v → x u = x v)).card := by
    intro K A x; congr 1; ext i; simp
  have hb_eq : @ite ℕ (q = r + 1) (Classical.propDecidable _) r q = b := by
    dsimp only [b]; by_cases h : q = r + 1 <;> simp [h]
  have hBal_fact : (m.factorial ^ r) * Bal.card = n.factorial :=
    card_balanced_mul_eq_factorial hN hm_pos
  have hBal_ne : Bal.Nonempty := ⟨canonBal hN hm_pos,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, canonBal_fiber_card hN hm_pos⟩⟩
  constructor
  · -- Part 1: Averaging over x ∈ Bal
    intro K A _hK
    simp_rw [hb_eq, hscore_eq]
    have hsum_score : ∑ x ∈ Bal,
        (Finset.univ.filter (fun i : Fin K => ∀ u v, A i u = A i v → x u = x v)).card =
      ∑ i : Fin K, (Bal.filter (fun x => ∀ u v, A i u = A i v → x u = x v)).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    have hsum_bound : ∑ x ∈ Bal, den *
        (Finset.univ.filter (fun i : Fin K => ∀ u v, A i u = A i v → x u = x v)).card ≤
      ∑ _x ∈ Bal, K * num := by
      rw [← Finset.mul_sum, hsum_score, Finset.sum_const, smul_eq_mul]
      have h1 : ((b / r).factorial ^ r) *
          (∑ i : Fin K, (Bal.filter (fun x => ∀ u v, A i u = A i v → x u = x v)).card) ≤
        K * b.factorial := by
        rw [Finset.mul_sum]
        calc ∑ i : Fin K, ((b / r).factorial ^ r) *
                (Bal.filter (fun x => ∀ u v, A i u = A i v → x u = x v)).card
            ≤ ∑ _i : Fin K, b.factorial :=
              Finset.sum_le_sum fun i _ => single_guess_bound hr hrq hqn hrn hcase (A i)
          _ = K * b.factorial := by simp [Finset.sum_const, smul_eq_mul]
      calc den * ∑ i : Fin K, (Bal.filter (fun x => ∀ u v, A i u = A i v → x u = x v)).card
          = (m.factorial ^ r * Bal.card) * ((b / r).factorial ^ r) *
              (∑ i : Fin K, (Bal.filter (fun x => ∀ u v, A i u = A i v → x u = x v)).card) := by
            dsimp only [den]; rw [← hBal_fact]
        _ = Bal.card * (m.factorial ^ r) *
              (((b / r).factorial ^ r) *
                (∑ i : Fin K, (Bal.filter (fun x => ∀ u v, A i u = A i v → x u = x v)).card)) := by
            ring
        _ ≤ Bal.card * (m.factorial ^ r) * (K * b.factorial) :=
            Nat.mul_le_mul_left _ h1
        _ = Bal.card * (K * num) := by dsimp only [num]; ring
    obtain ⟨x, hxBal, hxle⟩ := Finset.exists_le_of_sum_le hBal_ne hsum_bound
    exact ⟨x, (hbal_eq x).mpr hxBal, hxle⟩
  · -- Part 2: Permuting vertex labels over K = n! equalizes score across all x ∈ Bal
    obtain ⟨g0, hg0⟩ := optimal_template_exists hr hrq hqn hrn hcase
    let K := n.factorial
    have hK_pos : 0 < K := Nat.factorial_pos n
    have hcard_perm : Fintype.card (Equiv.Perm (Fin n)) = K := by
      rw [Fintype.card_perm, Fintype.card_fin]
    let ePerm : Fin K ≃ Equiv.Perm (Fin n) := (Fintype.equivFinOfCardEq hcard_perm).symm
    let A : Fin K → Fin n → Fin q := fun i v => g0 (ePerm i v)
    refine ⟨K, A, hK_pos, fun x hx_raw => ?_⟩
    simp_rw [hb_eq, hscore_eq]
    have hxBal : x ∈ Bal := (hbal_eq x).mp hx_raw
    -- Show score A x = score A x0 for canonical x0 ∈ Bal (transitivity of Perm (Fin n))
    let x0 := canonBal hN hm_pos
    have hx0_card := canonBal_fiber_card hN hm_pos
    have hx_card := (Finset.mem_filter.mp hxBal).2
    have hscore_const : ∀ y ∈ Bal,
        (Finset.univ.filter (fun i : Fin K => ∀ u v, A i u = A i v → y u = y v)).card =
        (Finset.univ.filter (fun i : Fin K => ∀ u v, A i u = A i v → x0 u = x0 v)).card := by
      intro y hyBal
      have hy_card := (Finset.mem_filter.mp hyBal).2
      have hperm_pos : 0 < (Finset.univ.filter (fun τ : Equiv.Perm (Fin n) => ∀ v, x0 (τ v) = y v)).card := by
        rw [card_perms_fiber_match y x0 (fun a => by rw [hy_card a, hx0_card a])]
        simp_rw [hy_card]
        simp [Nat.factorial_pos]
      obtain ⟨τ, hτ_mem⟩ := Finset.card_pos.mp hperm_pos
      have hτ : ∀ v, x0 (τ v) = y v := (Finset.mem_filter.mp hτ_mem).2
      -- Bijection i ↦ ePerm.symm (ePerm i * τ.symm)
      refine Finset.card_bij (fun i _ => ePerm.symm (τ.symm.trans (ePerm i))) ?_ ?_ ?_
      · intro i hi
        have hi_c := (Finset.mem_filter.mp hi).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u v huv => ?_⟩
        dsimp only [A] at huv
        rw [Equiv.apply_symm_apply] at huv
        have hy_eq := hi_c (τ.symm u) (τ.symm v) huv
        rw [← hτ (τ.symm u), ← hτ (τ.symm v), τ.apply_symm_apply, τ.apply_symm_apply] at hy_eq
        exact hy_eq
      · intro i1 _ i2 _ heq
        have h1 := ePerm.injective
        have h2 := congrArg ePerm heq
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h2
        have h3 : ePerm i1 = ePerm i2 := by
          ext v
          have := Equiv.congr_fun h2 (τ v)
          simpa using congrArg Fin.val this
        exact ePerm.injective h3
      · intro j hj
        have hj_c := (Finset.mem_filter.mp hj).2
        let i := ePerm.symm (τ.trans (ePerm j))
        refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u v huv => ?_⟩, ?_⟩
        · dsimp only [A, i] at huv
          rw [Equiv.apply_symm_apply] at huv
          have hx0_eq := hj_c (τ u) (τ v) huv
          rwa [hτ u, hτ v] at hx0_eq
        · apply ePerm.injective
          rw [Equiv.apply_symm_apply]
          dsimp only [i]
          rw [Equiv.apply_symm_apply]
          ext v; simp
    -- Also for each i : Fin K, hits(A i) = hits(g0)
    have hhits_perm : ∀ i : Fin K,
        (Bal.filter (fun y => ∀ u v, A i u = A i v → y u = y v)).card =
        (Bal.filter (fun z => ∀ u v, g0 u = g0 v → z u = z v)).card := by
      intro i
      let σ := ePerm i
      refine Finset.card_bij (fun y _ => y ∘ σ.symm) ?_ ?_ ?_
      · intro y hy
        rcases Finset.mem_filter.mp hy with ⟨hyb, hyc⟩
        have hy_c := (Finset.mem_filter.mp hyb).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a => ?_⟩, fun u v huv => ?_⟩
        · rw [← hy_c a]
          refine Finset.card_bij (fun v _ => σ.symm v) ?_ ?_ ?_
          · intro v hv; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩
          · intro v1 _ v2 _ h; exact σ.symm.injective h
          · intro w hw
            refine ⟨σ w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, σ.symm_apply_apply w⟩
            simpa using (Finset.mem_filter.mp hw).2
        · dsimp only [Function.comp_apply]
          apply hyc (σ.symm u) (σ.symm v)
          dsimp only [A, σ]
          simpa using huv
      · intro y1 _ y2 _ heq
        funext v
        have := congrFun heq (σ v)
        simpa using this
      · intro z hz
        rcases Finset.mem_filter.mp hz with ⟨hzb, hzc⟩
        have hz_c := (Finset.mem_filter.mp hzb).2
        refine ⟨z ∘ σ, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a => ?_⟩, fun u v huv => ?_⟩, ?_⟩
        · rw [← hz_c a]
          refine Finset.card_bij (fun v _ => σ v) ?_ ?_ ?_
          · intro v hv; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩
          · intro v1 _ v2 _ h; exact σ.injective h
          · intro w hw
            refine ⟨σ.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, σ.apply_symm_apply w⟩
            simpa using (Finset.mem_filter.mp hw).2
        · exact hzc (σ u) (σ v) huv
        · funext v; simp
    let S0 := (Finset.univ.filter (fun i : Fin K => ∀ u v, A i u = A i v → x0 u = x0 v)).card
    rw [hscore_const x hxBal]
    have hsum_eq : Bal.card * S0 = K * (Bal.filter (fun z => ∀ u v, g0 u = g0 v → z u = z v)).card := by
      calc Bal.card * S0
          = ∑ _y ∈ Bal, S0 := by rw [Finset.sum_const, smul_eq_mul]
        _ = ∑ y ∈ Bal, (Finset.univ.filter (fun i : Fin K => ∀ u v, A i u = A i v → y u = y v)).card :=
            Finset.sum_congr rfl fun y hy => (hscore_const y hy).symm
        _ = ∑ i : Fin K, (Bal.filter (fun y => ∀ u v, A i u = A i v → y u = y v)).card := by
            simp_rw [Finset.card_filter]; exact Finset.sum_comm
        _ = ∑ _i : Fin K, (Bal.filter (fun z => ∀ u v, g0 u = g0 v → z u = z v)).card :=
            Finset.sum_congr rfl fun i _ => hhits_perm i
        _ = K * (Bal.filter (fun z => ∀ u v, g0 u = g0 v → z u = z v)).card := by
            simp [Finset.sum_const, smul_eq_mul]
    calc den * S0
        = (m.factorial ^ r) * ((b / r).factorial ^ r) * (Bal.card * S0) := by
          dsimp only [den]; rw [← hBal_fact]; ring
      _ = (m.factorial ^ r) * ((b / r).factorial ^ r) *
            (K * (Bal.filter (fun z => ∀ u v, g0 u = g0 v → z u = z v)).card) := by
          rw [hsum_eq]
      _ = K * (((b / r).factorial ^ r) *
            (Bal.filter (fun z => ∀ u v, g0 u = g0 v → z u = z v)).card) * (m.factorial ^ r) := by
          ring
      _ = K * b.factorial * (m.factorial ^ r) := by
          rw [hg0]
      _ = K * num := by dsimp only [num]; ring
