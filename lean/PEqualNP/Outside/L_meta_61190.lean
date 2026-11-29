import PEqualNP.Defs
import Mathlib

namespace PEqualNP.Outside.L_meta_61190_aux

private lemma med_clamp {α : Type*} [LinearOrder α] {lo hi x : α}
    (h1 : lo ≤ x) (h2 : x ≤ hi) :
    max (min lo hi) (min (max lo hi) x) = x := by
  have hle : lo ≤ hi := le_trans h1 h2
  rw [min_eq_left hle, max_eq_right hle, min_eq_right h2, max_eq_right h1]

private lemma med_eq_left_right {α : Type*} [LinearOrder α] (a b : α) :
    max (min a b) (min (max a b) a) = a := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h, min_eq_right h, max_self]
  · rw [min_eq_right h, max_eq_left h, min_self, max_eq_right h]

private lemma med_eq_mid_right {α : Type*} [LinearOrder α] (a b : α) :
    max (min a b) (min (max a b) b) = b := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h, min_self, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, min_eq_right h, max_self]

private lemma med_in_interval_12 {α : Type*} [LinearOrder α] {lo hi a b e : α}
    (ha1 : lo ≤ a) (ha2 : a ≤ hi) (hb1 : lo ≤ b) (hb2 : b ≤ hi) :
    lo ≤ max (min a b) (min (max a b) e) ∧ max (min a b) (min (max a b) e) ≤ hi := by
  refine ⟨le_max_of_le_left (le_min ha1 hb1), max_le (le_trans (min_le_left a b) ha2)
    (le_trans (min_le_left _ e) (max_le ha2 hb2))⟩

private lemma med_in_interval_13 {α : Type*} [LinearOrder α] {lo hi a b e : α}
    (ha1 : lo ≤ a) (ha2 : a ≤ hi) (he1 : lo ≤ e) (he2 : e ≤ hi) :
    lo ≤ max (min a b) (min (max a b) e) ∧ max (min a b) (min (max a b) e) ≤ hi := by
  refine ⟨le_max_of_le_right (le_min (le_trans ha1 (le_max_left a b)) he1), ?_⟩
  apply max_le
  · exact le_trans (min_le_left a b) ha2
  · exact le_trans (min_le_right _ e) he2

private lemma med_in_interval_23 {α : Type*} [LinearOrder α] {lo hi a b e : α}
    (hb1 : lo ≤ b) (hb2 : b ≤ hi) (he1 : lo ≤ e) (he2 : e ≤ hi) :
    lo ≤ max (min a b) (min (max a b) e) ∧ max (min a b) (min (max a b) e) ≤ hi := by
  refine ⟨le_max_of_le_right (le_min (le_trans hb1 (le_max_right a b)) he1), ?_⟩
  apply max_le
  · exact le_trans (min_le_right a b) hb2
  · exact le_trans (min_le_right _ e) he2

private lemma bm_two_eq (x y z v : Bool)
    (h : ((x && y) || (x && z) || (y && z)) = v) :
    (x = v ∧ y = v) ∨ (x = v ∧ z = v) ∨ (y = v ∧ z = v) := by
  cases x <;> cases y <;> cases z <;> cases v <;> simp_all

private lemma bm_maj_12 (v z : Bool) : ((v && v) || (v && z) || (v && z)) = v := by
  cases v <;> cases z <;> rfl

private lemma bool_ne_eq_not {a b : Bool} (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

private lemma main_thm (n c k : Nat) (d : Fin c → Nat)
    (s : Fin n → (j : Fin c) → Fin (d j)) (g : Fin n → Fin k → Bool) :
    let N := Fin n
    let C := Fin c
    let I := Fin k
    let S := (j : C) → Fin (d j)
    let W := I → Bool
    let sm := fun (a b e : S) (j : C) => max (min (a j) (b j)) (min (max (a j) (b j)) (e j))
    let wm := fun (x y z : W) i => (x i && y i) || (x i && z i) || (y i && z i)
    let stable := fun (R : S → W → Prop) => ∀ a b e x y z,
      R a x → R b y → R e z → R (sm a b e) (wm x y z)
    let box := fun (i : I) (v : Bool) (t : S) =>
      (∃ a, g a i = v) ∧ ∀ j, ∃ a b, g a i = v ∧ g b i = v ∧ s a j ≤ t j ∧ t j ≤ s b j
    let canonical := fun (t : S) (y : W) => ∀ i, box i (y i) t
    stable canonical ∧ (∀ a, canonical (s a) (g a)) ∧
    (∀ a i v, box i v (s a) ↔ ∀ R, stable R → (∀ u, R (s u) (g u)) →
      ∃ y, R (s a) y ∧ y i = v) ∧
    ((∃ R, stable R ∧ ∀ a y, R (s a) y ↔ y = g a) ↔
      ∀ a i, ¬ box i (!(g a i)) (s a)) := by
  dsimp only
  let N := Fin n
  let C := Fin c
  let I := Fin k
  let S := (j : C) → Fin (d j)
  let W := I → Bool
  let sm : S → S → S → S := fun a b e j => max (min (a j) (b j)) (min (max (a j) (b j)) (e j))
  let wm : W → W → W → W := fun x y z i => (x i && y i) || (x i && z i) || (y i && z i)
  let stable : (S → W → Prop) → Prop := fun R => ∀ a b e x y z,
    R a x → R b y → R e z → R (sm a b e) (wm x y z)
  let box : I → Bool → S → Prop := fun i v t =>
    (∃ a, g a i = v) ∧ ∀ j, ∃ a b, g a i = v ∧ g b i = v ∧ s a j ≤ t j ∧ t j ≤ s b j
  let canonical : S → W → Prop := fun t y => ∀ i, box i (y i) t
  have hstab_can : stable canonical := by
    intro a b e x y z hax hby hez i
    set v := wm x y z i
    have htwo := bm_two_eq (x i) (y i) (z i) v rfl
    have hcombine : ∀ {t1 t2 : S}, box i v t1 → box i v t2 →
        ∀ (P : ∀ j : C, Fin (d j) → Fin (d j) → Prop),
        (∀ j lo hi, lo ≤ t1 j → t1 j ≤ hi → lo ≤ t2 j → t2 j ≤ hi → P j lo hi) →
        (∃ u, g u i = v) ∧ ∀ j, ∃ u1 u2, g u1 i = v ∧ g u2 i = v ∧ P j (s u1 j) (s u2 j) := by
      intro t1 t2 ht1 ht2 P hP
      refine ⟨ht1.1, fun j => ?_⟩
      obtain ⟨u1, v1, hgu1, hgv1, hlo1, hhi1⟩ := ht1.2 j
      obtain ⟨u2, v2, hgu2, hgv2, hlo2, hhi2⟩ := ht2.2 j
      let u := if s u1 j ≤ s u2 j then u1 else u2
      let w := if s v1 j ≤ s v2 j then v2 else v1
      have hgu : g u i = v := by dsimp only [u]; split_ifs <;> assumption
      have hgw : g w i = v := by dsimp only [w]; split_ifs <;> assumption
      have hu1 : s u j ≤ t1 j := by
        dsimp only [u]; split_ifs with h
        · exact hlo1
        · exact le_trans (le_of_not_ge h) hlo1
      have hu2 : s u j ≤ t2 j := by
        dsimp only [u]; split_ifs with h
        · exact le_trans h hlo2
        · exact hlo2
      have hw1 : t1 j ≤ s w j := by
        dsimp only [w]; split_ifs with h
        · exact le_trans hhi1 h
        · exact hhi1
      have hw2 : t2 j ≤ s w j := by
        dsimp only [w]; split_ifs with h
        · exact hhi2
        · exact le_trans hhi2 (le_of_not_ge h)
      exact ⟨u, w, hgu, hgw, hP j (s u j) (s w j) hu1 hw1 hu2 hw2⟩
    rcases htwo with ⟨hxv, hyv⟩ | ⟨hxv, hzv⟩ | ⟨hyv, hzv⟩
    · have ha' : box i v a := hxv ▸ hax i
      have hb' : box i v b := hyv ▸ hby i
      exact hcombine ha' hb' (fun j lo hi => lo ≤ sm a b e j ∧ sm a b e j ≤ hi)
        (fun j lo hi h1 h2 h3 h4 => med_in_interval_12 h1 h2 h3 h4)
    · have ha' : box i v a := hxv ▸ hax i
      have he' : box i v e := hzv ▸ hez i
      exact hcombine ha' he' (fun j lo hi => lo ≤ sm a b e j ∧ sm a b e j ≤ hi)
        (fun j lo hi h1 h2 h3 h4 => med_in_interval_13 h1 h2 h3 h4)
    · have hb' : box i v b := hyv ▸ hby i
      have he' : box i v e := hzv ▸ hez i
      exact hcombine hb' he' (fun j lo hi => lo ≤ sm a b e j ∧ sm a b e j ≤ hi)
        (fun j lo hi h1 h2 h3 h4 => med_in_interval_23 h1 h2 h3 h4)
  have hcan_init : ∀ a, canonical (s a) (g a) := by
    intro a i
    exact ⟨⟨a, rfl⟩, fun j => ⟨a, a, rfl, rfl, le_rfl, le_rfl⟩⟩
  have hbox_iff : ∀ a i v, box i v (s a) ↔ ∀ R, stable R → (∀ u, R (s u) (g u)) →
      ∃ y, R (s a) y ∧ y i = v := by
    intro a i v
    constructor
    · intro hbox R hstab hinit
      have hglue : ∀ U : Finset C,
          ∃ (t : S) (y : W), R t y ∧ y i = v ∧ ∀ j ∈ U, t j = s a j := by
        intro U
        refine Finset.induction_on U ?_ ?_
        · obtain ⟨u, hgu⟩ := hbox.1
          exact ⟨s u, g u, hinit u, hgu, fun j hj => absurd hj (Finset.notMem_empty j)⟩
        · intro j0 U _ ih
          obtain ⟨t1, y1, ht1, hy1, hU⟩ := ih
          obtain ⟨u1, u2, hgu1, hgu2, hlo, hhi⟩ := hbox.2 j0
          let t2 : S := sm (s u1) (s u2) (s a)
          let y2 : W := wm (g u1) (g u2) (g a)
          have ht2 : R t2 y2 := hstab _ _ _ _ _ _ (hinit u1) (hinit u2) (hinit a)
          have hy2 : y2 i = v := by
            dsimp only [y2, wm]
            rw [hgu1, hgu2]
            exact bm_maj_12 v (g a i)
          have ht2j0 : t2 j0 = s a j0 := med_clamp hlo hhi
          refine ⟨sm t1 t2 (s a), wm y1 y2 (g a), hstab _ _ _ _ _ _ ht1 ht2 (hinit a), ?_, ?_⟩
          · dsimp only [wm]
            rw [hy1, hy2]
            exact bm_maj_12 v (g a i)
          · intro j hj
            rcases Finset.mem_insert.mp hj with rfl | hjU
            · dsimp only [sm]
              rw [ht2j0]
              exact med_eq_mid_right (t1 j) (s a j)
            · dsimp only [sm]
              rw [hU j hjU]
              exact med_eq_left_right (s a j) (t2 j)
      obtain ⟨t, y, hRty, hyi, hall⟩ := hglue Finset.univ
      have ht_eq : t = s a := funext fun j => hall j (Finset.mem_univ j)
      rw [ht_eq] at hRty
      exact ⟨y, hRty, hyi⟩
    · intro hall
      obtain ⟨y, hycan, hyi⟩ := hall canonical hstab_can hcan_init
      rw [← hyi]
      exact hycan i
  refine ⟨hstab_can, hcan_init, hbox_iff, ?_⟩
  constructor
  · rintro ⟨R, hstab, hR⟩ a i hbox
    have hinit : ∀ u, R (s u) (g u) := fun u => (hR u (g u)).mpr rfl
    obtain ⟨y, hRy, hyi⟩ := (hbox_iff a i (!(g a i))).mp hbox R hstab hinit
    have hy : y = g a := (hR a y).mp hRy
    rw [hy] at hyi
    cases h : g a i <;> simp [h] at hyi
  · intro hnobox
    refine ⟨canonical, hstab_can, fun a y => ⟨?_, fun hy => hy ▸ hcan_init a⟩⟩
    intro hcan
    funext i
    by_contra hne
    have hnot : y i = !(g a i) := bool_ne_eq_not hne
    have hbox : box i (!(g a i)) (s a) := hnot ▸ hcan i
    exact hnobox a i hbox

end PEqualNP.Outside.L_meta_61190_aux

theorem PEqualNP.Outside.L_meta_61190 : ∀ n c k : Nat, let N := Fin n
  let C := Fin c
  let I := Fin k
  ∀ d : C → Nat, let S := (j : C) → Fin (d j)
  let W := I → Bool
  let sm := fun (a b e : S) (j : C) => max (min (a j) (b j)) (min (max (a j) (b j)) (e j))
  let wm := fun (x y z : W) i => (x i && y i) || (x i && z i) || (y i && z i)
  let stable := fun (R : S → W → Prop) => ∀ a b e x y z,
    R a x → R b y → R e z → R (sm a b e) (wm x y z)
  ∀ (s : N → S) (g : N → W),
    let box := fun (i : I) (v : Bool) (t : S) =>
      (∃ a, g a i = v) ∧ ∀ j, ∃ a b, g a i = v ∧ g b i = v ∧ s a j ≤ t j ∧ t j ≤ s b j
    let canonical := fun (t : S) (y : W) => ∀ i, box i (y i) t
    stable canonical ∧ (∀ a, canonical (s a) (g a)) ∧
    (∀ a i v, box i v (s a) ↔ ∀ R, stable R → (∀ u, R (s u) (g u)) →
      ∃ y, R (s a) y ∧ y i = v) ∧
    ((∃ R, stable R ∧ ∀ a y, R (s a) y ↔ y = g a) ↔
      ∀ a i, ¬ box i (!(g a i)) (s a)) := by
  intro n c k
  dsimp only
  intro d s g
  exact PEqualNP.Outside.L_meta_61190_aux.main_thm n c k d s g
