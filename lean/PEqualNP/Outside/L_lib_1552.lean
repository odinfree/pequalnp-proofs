import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1552_aux

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover
open PEqualNP.NotBracket

private abbrev wireStep (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private lemma foldl_wireStep_length (gs : List Gate) (w : List Bool) :
    (gs.foldl wireStep w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g rest ih =>
    simp only [List.foldl_cons, ih, wireStep, List.length_append, List.length_cons, List.length_nil]
    omega

private lemma foldl_wireStep_getD_lt (gs : List Gate) (w : List Bool) (k : ℕ)
    (hk : k < w.length) :
    (gs.foldl wireStep w).getD k false = w.getD k false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g rest ih =>
    simp only [List.foldl_cons]
    have hlen : k < (wireStep w g).length := by
      simp only [wireStep, List.length_append, List.length_cons, List.length_nil]
      omega
    rw [ih (wireStep w g) hlen]
    simp only [wireStep, List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

private lemma wires_getD_input (C : Circuit) (x : List Bool) (k : ℕ) (hk : k < x.length) :
    (C.wires x).getD k false = x.getD k false :=
  foldl_wireStep_getD_lt C.gates x k hk

private lemma wires_getD_gate (C : Circuit) (x : List Bool) (hRB : ReadsBack x.length C)
    (j : ℕ) (hj : j < C.gates.length) :
    (C.wires x).getD (x.length + j) false =
      (gateAt C j).op.eval ((gateAt C j).inputs.map fun u => (C.wires x).getD u false) := by
  unfold Circuit.wires
  have hsplit : C.gates = C.gates.take j ++ C.gates[j] :: C.gates.drop (j + 1) := by
    rw [List.cons_getElem_drop_succ (h := hj), List.take_append_drop]
  have hgate : gateAt C j = C.gates[j] := by
    simp [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  rw [hgate]
  conv_lhs => rw [hsplit, List.foldl_append, List.foldl_cons]
  set wj := (C.gates.take j).foldl wireStep x
  have hwj_len : wj.length = x.length + j := by
    rw [foldl_wireStep_length, List.length_take_of_le (le_of_lt hj)]
  have hstep_len : x.length + j < (wireStep wj C.gates[j]).length := by
    simp only [wireStep, List.length_append, List.length_cons, List.length_nil, hwj_len]
    omega
  rw [foldl_wireStep_getD_lt _ _ _ hstep_len]
  have hlast : (wireStep wj C.gates[j]).getD (x.length + j) false =
      C.gates[j].op.eval (C.gates[j].inputs.map fun u => wj.getD u false) := by
    simp only [wireStep, List.getD_eq_getElem?_getD, ← hwj_len, List.getElem?_append_right le_rfl,
      Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  rw [hlast]
  congr 1
  apply List.map_congr_left
  intro u hu
  have hu_lt : u < x.length + j := by
    have := hRB j hj u
    rw [hgate] at this
    exact this hu
  have hu_wj : u < wj.length := by omega
  conv_rhs => unfold Circuit.wires; rw [hsplit, List.foldl_append]
  rw [foldl_wireStep_getD_lt _ _ _ hu_wj]

private def inpVec {m : ℕ} (x y : Fin m → Bool) : List Bool :=
  List.ofFn x ++ List.ofFn y ++ [false, true]

private lemma inpVec_length {m : ℕ} (x y : Fin m → Bool) :
    (inpVec x y).length = 2 * m + 2 := by
  simp [inpVec]
  omega

private lemma inpVec_getD_x {m : ℕ} (x y : Fin m → Bool) (i : ℕ) (hi : i < m) :
    (inpVec x y).getD i false = x ⟨i, hi⟩ := by
  have hi1 : i < (List.ofFn x).length := by simp [hi]
  have hi2 : i < (List.ofFn x ++ List.ofFn y).length := by simp; omega
  simp only [inpVec, List.getD_eq_getElem?_getD, List.getElem?_append_left hi2,
    List.getElem?_append_left hi1, List.getElem?_ofFn, hi, ↓reduceDIte, Option.getD_some]

private lemma inpVec_getD_y {m : ℕ} (x y : Fin m → Bool) (i : ℕ) (hi : i < m) :
    (inpVec x y).getD (m + i) false = y ⟨i, hi⟩ := by
  have hlenx : (List.ofFn x).length = m := List.length_ofFn
  have h1 : m + i < (List.ofFn x ++ List.ofFn y).length := by simp; omega
  have h2 : (List.ofFn x).length ≤ m + i := by omega
  simp only [inpVec, List.getD_eq_getElem?_getD, List.getElem?_append_left h1,
    List.getElem?_append_right h2, hlenx, Nat.add_sub_cancel_left, List.getElem?_ofFn, hi,
    ↓reduceDIte, Option.getD_some]

private lemma inpVec_getD_false {m : ℕ} (x y : Fin m → Bool) :
    (inpVec x y).getD (2 * m) false = false := by
  have hlen : (List.ofFn x ++ List.ofFn y).length = 2 * m := by simp; omega
  have hle : (List.ofFn x ++ List.ofFn y).length ≤ 2 * m := le_of_eq hlen
  simp only [inpVec, List.getD_eq_getElem?_getD, List.getElem?_append_right hle, hlen,
    Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

private lemma inpVec_getD_true {m : ℕ} (x y : Fin m → Bool) :
    (inpVec x y).getD (2 * m + 1) false = true := by
  have hlen : (List.ofFn x ++ List.ofFn y).length = 2 * m := by simp; omega
  have hle : (List.ofFn x ++ List.ofFn y).length ≤ 2 * m + 1 := by omega
  simp only [inpVec, List.getD_eq_getElem?_getD, List.getElem?_append_right hle, hlen,
    Nat.add_sub_cancel_left, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]

-- Abstract DAG reachability sweep and double-count lemma

private def reachSweep (ch : ℕ → Finset ℕ) : ℕ → Finset ℕ → Finset ℕ
  | 0, S => S
  | k + 1, S => reachSweep ch k (if k ∈ S then S ∪ ch k else S)

private lemma subset_reachSweep (ch : ℕ → Finset ℕ) (n : ℕ) (S : Finset ℕ) :
    S ⊆ reachSweep ch n S := by
  induction n generalizing S with
  | zero => exact Finset.Subset.refl S
  | succ k ih =>
    simp only [reachSweep]
    split_ifs
    · exact Finset.Subset.trans Finset.subset_union_left (ih _)
    · exact ih _

private lemma reachSweep_ge_mem (ch : ℕ → Finset ℕ) (hdec : ∀ w u, u ∈ ch w → u < w)
    (n : ℕ) (S : Finset ℕ) (x : ℕ) (hx : x ∈ reachSweep ch n S) (hge : n ≤ x) :
    x ∈ S := by
  induction n generalizing S with
  | zero => exact hx
  | succ k ih =>
    simp only [reachSweep] at hx
    have hxk : k ≤ x := by omega
    have hmem := ih _ hx hxk
    split_ifs at hmem with hk
    · rcases Finset.mem_union.mp hmem with hS | hch
      · exact hS
      · exfalso
        have := hdec k x hch
        omega
    · exact hmem

private lemma reachSweep_closed (ch : ℕ → Finset ℕ) (hdec : ∀ w u, u ∈ ch w → u < w)
    (n : ℕ) (S : Finset ℕ) :
    ∀ w ∈ reachSweep ch n S, w < n → ch w ⊆ reachSweep ch n S := by
  induction n generalizing S with
  | zero =>
    intro w _ hw
    omega
  | succ k ih =>
    intro w hw hwn
    simp only [reachSweep] at hw ⊢
    by_cases hwk : w < k
    · exact ih _ w hw hwk
    · have hweq : w = k := by omega
      rw [hweq] at hw ⊢
      have hmem' := reachSweep_ge_mem ch hdec k _ k hw le_rfl
      split_ifs at hmem' ⊢ with hkS
      · exact Finset.Subset.trans Finset.subset_union_right (subset_reachSweep ch k _)
      · exfalso
        exact hkS hmem'

private lemma reachSweep_parent (ch : ℕ → Finset ℕ) (n : ℕ) (S : Finset ℕ) :
    ∀ x ∈ reachSweep ch n S, x ∈ S ∨ ∃ w ∈ reachSweep ch n S, x ∈ ch w := by
  induction n generalizing S with
  | zero =>
    intro x hx
    exact Or.inl hx
  | succ k ih =>
    intro x hx
    simp only [reachSweep] at hx ⊢
    rcases ih _ x hx with hS' | ⟨w, hw, hxw⟩
    · split_ifs at hS' with hk
      · rcases Finset.mem_union.mp hS' with hS | hch
        · exact Or.inl hS
        · refine Or.inr ⟨k, ?_, hch⟩
          have hkS' : k ∈ (if k ∈ S then S ∪ ch k else S) := by
            rw [if_pos hk]
            exact Finset.mem_union_left _ hk
          exact subset_reachSweep ch k _ hkS'
      · exact Or.inl hS'
    · exact Or.inr ⟨w, hw, hxw⟩

private lemma reachSweep_prop (ch : ℕ → Finset ℕ) (P : ℕ → Prop)
    (hstep : ∀ w, P w → ∀ u ∈ ch w, P u) (n : ℕ) (S : Finset ℕ)
    (hS : ∀ x ∈ S, P x) :
    ∀ x ∈ reachSweep ch n S, P x := by
  induction n generalizing S with
  | zero => exact hS
  | succ k ih =>
    simp only [reachSweep]
    apply ih
    intro x hx
    split_ifs at hx with hk
    · rcases Finset.mem_union.mp hx with h1 | h2
      · exact hS x h1
      · exact hstep k (hS k hk) x h2
    · exact hS x hx

private lemma reach_leaves_le_branch (ch : ℕ → Finset ℕ)
    (hdec : ∀ w u, u ∈ ch w → u < w)
    (hdeg : ∀ w, (ch w).card ≤ 2) (r : ℕ) :
    let V := reachSweep ch (r + 1) {r}
    (V.filter (fun w => ch w = ∅)).card ≤
      (V.filter (fun w => (ch w).card = 2)).card + 1 := by
  intro V
  have hrV : r ∈ V := subset_reachSweep ch (r + 1) {r} (Finset.mem_singleton_self r)
  have hsub : V.erase r ⊆ V.biUnion ch := by
    intro x hx
    have hxV : x ∈ V := Finset.mem_of_mem_erase hx
    have hxne : x ≠ r := Finset.ne_of_mem_erase hx
    rcases reachSweep_parent ch (r + 1) {r} x hxV with hsing | ⟨w, hw, hxw⟩
    · exact absurd (Finset.mem_singleton.mp hsing) hxne
    · exact Finset.mem_biUnion.mpr ⟨w, hw, hxw⟩
  have hcard1 : V.card - 1 ≤ ∑ w ∈ V, (ch w).card := by
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hrV] at h1
    exact le_trans h1 Finset.card_biUnion_le
  have hVpos : 1 ≤ V.card := Finset.card_pos.mpr ⟨r, hrV⟩
  have hpt : ∀ w ∈ V,
      (ch w).card + (if ch w = ∅ then 1 else 0) ≤
        1 + (if (ch w).card = 2 then 1 else 0) := by
    intro w _
    have hle := hdeg w
    by_cases h0 : ch w = ∅
    · simp [h0]
    · have hpos : 1 ≤ (ch w).card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
      by_cases h2 : (ch w).card = 2
      · simp [h0, h2]
      · simp [h0, h2]
        omega
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole,
    Finset.sum_const, smul_eq_mul, mul_one] at hsum
  simp only [Nat.cast_id] at hsum
  omega

-- Counting disjoint gate categories

private lemma filter_three_disj_le {α : Type*} (l : List α) (p1 p2 p3 : α → Bool)
    (h12 : ∀ a, ¬(p1 a = true ∧ p2 a = true))
    (h13 : ∀ a, ¬(p1 a = true ∧ p3 a = true))
    (h23 : ∀ a, ¬(p2 a = true ∧ p3 a = true)) :
    (l.filter p1).length + (l.filter p2).length + (l.filter p3).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.filter_cons, List.length_cons]
    cases hp1 : p1 a <;> cases hp2 : p2 a <;> cases hp3 : p3 a
    · simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
    · simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
    · exact absurd ⟨hp2, hp3⟩ (h23 a)
    · simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
    · exact absurd ⟨hp1, hp3⟩ (h13 a)
    · exact absurd ⟨hp1, hp2⟩ (h12 a)
    · exact absurd ⟨hp1, hp2⟩ (h12 a)

private lemma filter_length_eq_finset_card (gs : List Gate) (p : Gate → Bool) :
    (gs.filter p).length =
      ((Finset.range gs.length).filter (fun j => p (gs.getD j ⟨GateOp.or, []⟩) = true)).card := by
  induction gs using List.reverseRecOn with
  | nil => simp
  | append_singleton l g ih =>
    rw [List.filter_append, List.length_append, ih, List.length_append, List.length_singleton,
      Finset.range_add_one, Finset.filter_insert]
    have hnotmem : l.length ∉ (Finset.range l.length).filter
        (fun j => p ((l ++ [g]).getD j ⟨GateOp.or, []⟩) = true) := by
      simp
    have hcongr : (Finset.range l.length).filter (fun j => p (l.getD j ⟨GateOp.or, []⟩) = true) =
        (Finset.range l.length).filter
          (fun j => p ((l ++ [g]).getD j ⟨GateOp.or, []⟩) = true) := by
      apply Finset.filter_congr
      intro j hj
      have hjlt : j < l.length := Finset.mem_range.mp hj
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hjlt]
    rw [hcongr]
    have hlast : (l ++ [g]).getD l.length ⟨GateOp.or, []⟩ = g := by
      simp [List.getD_eq_getElem?_getD]
    rw [hlast]
    cases hp : p g
    · simp [List.filter_cons, hp]
    · simp [List.filter_cons, hp, Finset.card_insert_of_notMem hnotmem]

-- Monotonicity before the unique NOT gate and anti-monotonicity at the unique NOT gate

private def leIn {m : ℕ} (x1 y1 x2 y2 : Fin m → Bool) : Prop :=
  (∀ i, x1 i ≤ x2 i) ∧ (∀ i, y1 i ≤ y2 i)

private lemma eval_and_mono {l1 l2 : List Bool} (h : List.Forall₂ (· ≤ ·) l1 l2) :
    GateOp.and.eval l1 ≤ GateOp.and.eval l2 := by
  induction h with
  | nil => simp [GateOp.eval]
  | @cons a b l1 l2 hab _ ih =>
    simp only [GateOp.eval, List.all_cons, id_eq] at ih ⊢
    cases a <;> cases b <;> first | (exfalso; exact absurd hab (by decide)) | simp_all

private lemma eval_or_mono {l1 l2 : List Bool} (h : List.Forall₂ (· ≤ ·) l1 l2) :
    GateOp.or.eval l1 ≤ GateOp.or.eval l2 := by
  induction h with
  | nil => simp [GateOp.eval]
  | @cons a b l1 l2 hab _ ih =>
    simp only [GateOp.eval, List.any_cons, id_eq] at ih ⊢
    cases a <;> cases b <;> first | (exfalso; exact absurd hab (by decide)) | simp_all

private lemma forall₂_map_le {α : Type*} (l : List α) (f g : α → Bool)
    (h : ∀ a ∈ l, f a ≤ g a) :
    List.Forall₂ (· ≤ ·) (l.map f) (l.map g) := by
  induction l with
  | nil => exact List.Forall₂.nil
  | cons a rest ih =>
    exact List.Forall₂.cons (h a List.mem_cons_self)
      (ih (fun b hb => h b (List.mem_cons_of_mem a hb)))

private lemma unique_not_gate (C : Circuit) (hNot : notCount C ≤ 1)
    {j1 j2 : ℕ} (hj1 : j1 < C.gates.length) (hj2 : j2 < C.gates.length)
    (hn1 : (gateAt C j1).op = GateOp.not) (hn2 : (gateAt C j2).op = GateOp.not) :
    j1 = j2 := by
  letI : DecidableEq GateOp := PEqualNP.CircuitLowerBounds.lineDegreeGateOpDecEq
  by_contra hne
  have hcard : 2 ≤ notCount C := by
    unfold notCount
    rw [filter_length_eq_finset_card]
    have hsub : ({j1, j2} : Finset ℕ) ⊆
        (Finset.range C.gates.length).filter
          (fun j => decide ((gateAt C j).op = GateOp.not) = true) := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · simp [Finset.mem_filter, Finset.mem_range, hj1, hn1]
      · simp [Finset.mem_filter, Finset.mem_range, hj2, hn2]
    have := Finset.card_le_card hsub
    rw [Finset.card_pair hne] at this
    exact this
  omega

private lemma wire_mono_before_not {m : ℕ} (C : Circuit)
    (hF2 : FanInTwo C) (hRB : ReadsBack (2 * m + 2) C)
    (j0 : ℕ) (hno : ∀ j < j0, j < C.gates.length → (gateAt C j).op ≠ GateOp.not)
    {x1 y1 x2 y2 : Fin m → Bool} (hle : leIn x1 y1 x2 y2) :
    ∀ w < 2 * m + 2 + j0, w < 2 * m + 2 + C.gates.length →
      (C.wires (inpVec x1 y1)).getD w false ≤ (C.wires (inpVec x2 y2)).getD w false := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hwlt hwbd
    by_cases hwN : w < 2 * m + 2
    · rw [wires_getD_input C (inpVec x1 y1) w (by rw [inpVec_length]; exact hwN)]
      rw [wires_getD_input C (inpVec x2 y2) w (by rw [inpVec_length]; exact hwN)]
      by_cases h1 : w < m
      · rw [inpVec_getD_x x1 y1 w h1, inpVec_getD_x x2 y2 w h1]
        exact hle.1 ⟨w, h1⟩
      · by_cases h2 : w < 2 * m
        · have hsub : w - m < m := by omega
          have heq : m + (w - m) = w := by omega
          rw [← heq, inpVec_getD_y x1 y1 (w - m) hsub, inpVec_getD_y x2 y2 (w - m) hsub]
          exact hle.2 ⟨w - m, hsub⟩
        · by_cases h3 : w = 2 * m
          · subst h3
            rw [inpVec_getD_false, inpVec_getD_false]
          · have h4 : w = 2 * m + 1 := by omega
            subst h4
            rw [inpVec_getD_true, inpVec_getD_true]
    · set j := w - (2 * m + 2)
      have hj : j < C.gates.length := by omega
      have hjj0 : j < j0 := by omega
      have hw_eq : 2 * m + 2 + j = w := by omega
      have hRB1 : ReadsBack (inpVec x1 y1).length C := by rw [inpVec_length]; exact hRB
      have hRB2 : ReadsBack (inpVec x2 y2).length C := by rw [inpVec_length]; exact hRB
      rw [← hw_eq, ← inpVec_length x1 y1, wires_getD_gate C (inpVec x1 y1) hRB1 j hj]
      rw [inpVec_length x1 y1, ← inpVec_length x2 y2, wires_getD_gate C (inpVec x2 y2) hRB2 j hj]
      have hgmem : gateAt C j ∈ C.gates := by
        simp only [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
        exact List.getElem_mem hj
      have hop := (hF2 (gateAt C j) hgmem).1
      have hne : (gateAt C j).op ≠ GateOp.not := hno j hjj0 hj
      have hall : List.Forall₂ (· ≤ ·)
          ((gateAt C j).inputs.map fun u => (C.wires (inpVec x1 y1)).getD u false)
          ((gateAt C j).inputs.map fun u => (C.wires (inpVec x2 y2)).getD u false) := by
        apply forall₂_map_le
        intro u hu
        have hu_lt : u < 2 * m + 2 + j := hRB j hj u hu
        exact ih u (by omega) (by omega) (by omega)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
      rcases hop with hand | hor | hnot
      · rw [hand]; exact eval_and_mono hall
      · rw [hor]; exact eval_or_mono hall
      · exact absurd hnot hne

private lemma not_gate_antimono {m : ℕ} (C : Circuit)
    (hF2 : FanInTwo C) (hRB : ReadsBack (2 * m + 2) C) (hNot : notCount C ≤ 1)
    {j0 : ℕ} (hj0 : j0 < C.gates.length) (hjn : (gateAt C j0).op = GateOp.not)
    {x1 y1 x2 y2 : Fin m → Bool} (hle : leIn x1 y1 x2 y2) :
    (C.wires (inpVec x2 y2)).getD (2 * m + 2 + j0) false ≤
      (C.wires (inpVec x1 y1)).getD (2 * m + 2 + j0) false := by
  have hRB1 : ReadsBack (inpVec x1 y1).length C := by rw [inpVec_length]; exact hRB
  have hRB2 : ReadsBack (inpVec x2 y2).length C := by rw [inpVec_length]; exact hRB
  rw [← inpVec_length x2 y2, wires_getD_gate C (inpVec x2 y2) hRB2 j0 hj0]
  rw [inpVec_length x2 y2, ← inpVec_length x1 y1, wires_getD_gate C (inpVec x1 y1) hRB1 j0 hj0]
  rw [hjn]
  cases hins : (gateAt C j0).inputs with
  | nil => simp [GateOp.eval]
  | cons u rest =>
    simp only [List.map_cons, GateOp.eval, List.headD_cons]
    have hu_lt : u < 2 * m + 2 + j0 := hRB j0 hj0 u (by rw [hins]; exact List.mem_cons_self)
    have hno : ∀ j < j0, j < C.gates.length → (gateAt C j).op ≠ GateOp.not := by
      intro j hlt hj hcontr
      have := unique_not_gate C hNot hj hj0 hcontr hjn
      omega
    have hmono := wire_mono_before_not C hF2 hRB j0 hno hle u hu_lt (by omega)
    cases h1 : (C.wires (inpVec x1 y1)).getD u false <;>
      cases h2 : (C.wires (inpVec x2 y2)).getD u false <;> simp_all

-- Lower bound on binary AND gates via 1-certificate at all-ones

private lemma lower_nAnd {m : ℕ} (hm : 2 ≤ m) (C : Circuit)
    (hF2 : FanInTwo C) (hRB : ReadsBack (2 * m + 2) C) (hNot : notCount C ≤ 1)
    (p : Fin (2 * m + 2 + C.size))
    (hp : ∀ x y : Fin m → Bool,
      (C.wires (inpVec x y)).getD p.val false = decide (∀ i, x i = true ∧ y i = true)) :
    2 * m - 1 ≤ (C.gates.filter (fun g => match g.op with
      | .and => g.inputs.length == 2
      | _ => false)).length := by
  let all1x : Fin m → Bool := fun _ => true
  let all1y : Fin m → Bool := fun _ => true
  let v1 : ℕ → Bool := fun w => (C.wires (inpVec all1x all1y)).getD w false
  let ch1 : ℕ → Finset ℕ := fun w =>
    if 2 * m + 2 ≤ w ∧ w < 2 * m + 2 + C.gates.length then
      let g := gateAt C (w - (2 * m + 2))
      match g.op with
      | .and =>
        match g.inputs with
        | [u1, u2] => {u1, u2}
        | [u] => {u}
        | _ => ∅
      | .or =>
        match g.inputs.find? (fun u => v1 u) with
        | some u => {u}
        | none => ∅
      | _ => ∅
    else ∅
  have hdec : ∀ w u, u ∈ ch1 w → u < w := by
    intro w u hu
    simp only [ch1] at hu
    split_ifs at hu with h1
    · set j := w - (2 * m + 2)
      have hj : j < C.gates.length := by omega
      cases hop : (gateAt C j).op with
      | and =>
        simp only [hop] at hu
        cases hins : (gateAt C j).inputs with
        | nil => simp [hins] at hu
        | cons a l1 =>
          cases l1 with
          | nil =>
            simp only [hins, Finset.mem_singleton] at hu
            subst hu
            have := hRB j hj u (by rw [hins]; simp)
            omega
          | cons b l2 =>
            cases l2 with
            | nil =>
              simp only [hins, Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl
              · have := hRB j hj u (by rw [hins]; simp); omega
              · have := hRB j hj u (by rw [hins]; simp); omega
            | cons c l3 => simp [hins] at hu
      | or =>
        simp only [hop] at hu
        cases hfind : (gateAt C j).inputs.find? (fun u => v1 u) with
        | none => simp [hfind] at hu
        | some a =>
          simp only [hfind, Finset.mem_singleton] at hu
          subst hu
          have hmem := List.mem_of_find?_eq_some hfind
          have := hRB j hj u hmem
          omega
      | not => simp [hop] at hu
      | mod k => simp [hop] at hu
      | maj => simp [hop] at hu
    · exact absurd hu (Finset.notMem_empty u)
  have hdeg : ∀ w, (ch1 w).card ≤ 2 := by
    intro w
    simp only [ch1]
    split_ifs
    · cases (gateAt C (w - (2 * m + 2))).op <;> simp
      · cases (gateAt C (w - (2 * m + 2))).inputs with
        | nil => simp
        | cons a l1 =>
          cases l1 with
          | nil => simp
          | cons b l2 =>
            cases l2 with
            | nil => exact Finset.card_le_two
            | cons c l3 => simp
      · cases (gateAt C (w - (2 * m + 2))).inputs.find? (fun u => v1 u) <;> simp
    · simp
  set V := reachSweep ch1 (p.val + 1) {p.val}
  have hV_true : ∀ w ∈ V, w < 2 * m + 2 + C.gates.length ∧ v1 w = true := by
    apply reachSweep_prop ch1 (fun w => w < 2 * m + 2 + C.gates.length ∧ v1 w = true)
    · intro w ⟨hwbd, hw1⟩ u hu
      refine ⟨lt_trans (hdec w u hu) hwbd, ?_⟩
      simp only [ch1] at hu
      split_ifs at hu with h1
      · set j := w - (2 * m + 2)
        have hj : j < C.gates.length := by omega
        have hw : 2 * m + 2 + j = w := by omega
        have hRB1 : ReadsBack (inpVec all1x all1y).length C := by rw [inpVec_length]; exact hRB
        have hval : v1 w = (gateAt C j).op.eval ((gateAt C j).inputs.map v1) := by
          simp only [v1]
          rw [← hw, ← inpVec_length all1x all1y, wires_getD_gate C (inpVec all1x all1y) hRB1 j hj]
        rw [hval] at hw1
        cases hop : (gateAt C j).op with
        | and =>
          simp only [hop] at hu hw1
          cases hins : (gateAt C j).inputs with
          | nil => simp [hins] at hu
          | cons a l1 =>
            cases l1 with
            | nil =>
              simp only [hins, Finset.mem_singleton] at hu
              subst hu
              simp [hins, GateOp.eval] at hw1
              exact hw1
            | cons b l2 =>
              cases l2 with
              | nil =>
                simp only [hins, GateOp.eval, List.map_cons, List.map_nil, List.all_cons,
                  List.all_nil, id_eq, Bool.and_true, Bool.and_eq_true] at hw1
                simp only [hins, Finset.mem_insert, Finset.mem_singleton] at hu
                rcases hu with rfl | rfl
                · exact hw1.1
                · exact hw1.2
              | cons c l3 => simp [hins] at hu
        | or =>
          simp only [hop] at hu
          cases hfind : (gateAt C j).inputs.find? (fun u => v1 u) with
          | none => simp [hfind] at hu
          | some a =>
            simp only [hfind, Finset.mem_singleton] at hu
            subst hu
            exact List.find?_some hfind
        | not => simp [hop] at hu
        | mod k => simp [hop] at hu
        | maj => simp [hop] at hu
      · exact absurd hu (Finset.notMem_empty u)
    · intro x hx
      rw [Finset.mem_singleton.mp hx]
      refine ⟨p.isLt, ?_⟩
      change (C.wires (inpVec all1x all1y)).getD p.val false = true
      rw [hp all1x all1y]
      simp [all1x, all1y]
  have hraw : ∀ r0 < 2 * m, r0 ∈ V := by
    intro r0 hr0
    by_contra hr0_not
    let x' : Fin m → Bool := fun i => decide (i.val ≠ r0)
    let y' : Fin m → Bool := fun i => decide (m + i.val ≠ r0)
    have hstay : ∀ w ∈ V, (C.wires (inpVec x' y')).getD w false = true := by
      intro w
      induction w using Nat.strong_induction_on with
      | _ w ih =>
        intro hwV
        have ⟨hwbd, hw1⟩ := hV_true w hwV
        have hwp : w < p.val + 1 := by
          by_contra hge
          have hmem := reachSweep_ge_mem ch1 hdec (p.val + 1) {p.val} w hwV (by omega)
          rw [Finset.mem_singleton.mp hmem] at hge
          omega
        have hch_sub : ch1 w ⊆ V := reachSweep_closed ch1 hdec (p.val + 1) {p.val} w hwV hwp
        by_cases hwN : w < 2 * m + 2
        · rw [wires_getD_input C (inpVec x' y') w (by rw [inpVec_length]; exact hwN)]
          by_cases h1 : w < m
          · rw [inpVec_getD_x x' y' w h1]
            have hne : w ≠ r0 := fun heq => hr0_not (heq ▸ hwV)
            simp [x', hne]
          · by_cases h2 : w < 2 * m
            · have hsub : w - m < m := by omega
              have heq : m + (w - m) = w := by omega
              rw [← heq, inpVec_getD_y x' y' (w - m) hsub]
              have hne : w ≠ r0 := fun heq2 => hr0_not (heq2 ▸ hwV)
              simp [y', heq, hne]
            · by_cases h3 : w = 2 * m
              · exfalso
                subst h3
                simp only [v1] at hw1
                rw [wires_getD_input C (inpVec all1x all1y) (2 * m) (by rw [inpVec_length]; omega),
                  inpVec_getD_false] at hw1
                exact Bool.false_ne_true hw1
              · have h4 : w = 2 * m + 1 := by omega
                subst h4
                exact inpVec_getD_true x' y'
        · set j := w - (2 * m + 2)
          have hj : j < C.gates.length := by omega
          have hw_eq : 2 * m + 2 + j = w := by omega
          have hRB' : ReadsBack (inpVec x' y').length C := by rw [inpVec_length]; exact hRB
          have hRB1 : ReadsBack (inpVec all1x all1y).length C := by rw [inpVec_length]; exact hRB
          rw [← hw_eq, ← inpVec_length x' y', wires_getD_gate C (inpVec x' y') hRB' j hj]
          have hgmem : gateAt C j ∈ C.gates := by
            simp only [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
              Option.getD_some]
            exact List.getElem_mem hj
          have ⟨hop, hlen2⟩ := hF2 (gateAt C j) hgmem
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
          rcases hop with hand | hor | hnot
          · rw [hand]
            cases hins : (gateAt C j).inputs with
            | nil => simp [GateOp.eval]
            | cons a l1 =>
              cases l1 with
              | nil =>
                have haV : a ∈ V := by
                  apply hch_sub
                  simp [ch1, show 2 * m + 2 ≤ w ∧ w < 2 * m + 2 + C.gates.length by omega,
                    j, hand, hins]
                have ha_lt : a < w := by
                  have := hRB j hj a (by rw [hins]; simp); omega
                simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
                  id_eq, Bool.and_true, ih a ha_lt haV]
              | cons b l2 =>
                cases l2 with
                | nil =>
                  have haV : a ∈ V := by
                    apply hch_sub
                    simp [ch1, show 2 * m + 2 ≤ w ∧ w < 2 * m + 2 + C.gates.length by omega,
                      j, hand, hins]
                  have hbV : b ∈ V := by
                    apply hch_sub
                    simp [ch1, show 2 * m + 2 ≤ w ∧ w < 2 * m + 2 + C.gates.length by omega,
                      j, hand, hins]
                  have ha_lt : a < w := by
                    have := hRB j hj a (by rw [hins]; simp); omega
                  have hb_lt : b < w := by
                    have := hRB j hj b (by rw [hins]; simp); omega
                  simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
                    id_eq, Bool.and_true, ih a ha_lt haV, ih b hb_lt hbV]
                | cons c l3 =>
                  rw [hins] at hlen2
                  simp at hlen2
          · rw [hor]
            have hval1 : (gateAt C j).inputs.any v1 = true := by
              have h1 := hw1
              simp only [v1] at h1
              rw [← hw_eq, ← inpVec_length all1x all1y,
                wires_getD_gate C (inpVec all1x all1y) hRB1 j hj, hor] at h1
              simpa [GateOp.eval, List.any_map, Function.comp_def, v1] using h1
            rcases List.any_eq_true.mp hval1 with ⟨u0, hu0_mem, hu0_v1⟩
            have hne_none : (gateAt C j).inputs.find? (fun u => v1 u) ≠ none := by
              rw [ne_eq, List.find?_eq_none]
              push_neg
              exact ⟨u0, hu0_mem, hu0_v1⟩
            cases hfind : (gateAt C j).inputs.find? (fun u => v1 u) with
            | none => exact absurd hfind hne_none
            | some a =>
              have ha_mem : a ∈ (gateAt C j).inputs := List.mem_of_find?_eq_some hfind
              have haV : a ∈ V := by
                apply hch_sub
                simp [ch1, show 2 * m + 2 ≤ w ∧ w < 2 * m + 2 + C.gates.length by omega,
                  j, hor, hfind]
              have ha_lt : a < w := by
                have := hRB j hj a ha_mem; omega
              have ha' := ih a ha_lt haV
              simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]
              exact ⟨true, ⟨a, ha_mem, ha'⟩, rfl⟩
          · rw [← wires_getD_gate C (inpVec x' y') hRB' j hj, inpVec_length x' y']
            have hle : leIn x' y' all1x all1y := ⟨fun _ => by simp [all1x], fun _ => by simp [all1y]⟩
            have hanti := not_gate_antimono C hF2 hRB hNot hj hnot hle
            have hw1' : (C.wires (inpVec all1x all1y)).getD (2 * m + 2 + j) false = true := by
              simpa [v1, hw_eq] using hw1
            rw [hw1'] at hanti
            exact Bool.eq_true_of_true_le hanti
    have hpV : p.val ∈ V := subset_reachSweep ch1 (p.val + 1) {p.val} (Finset.mem_singleton_self _)
    have hp_true := hstay p.val hpV
    rw [hp x' y'] at hp_true
    have hall : ∀ i : Fin m, x' i = true ∧ y' i = true := of_decide_eq_true hp_true
    by_cases h1 : r0 < m
    · have := (hall ⟨r0, h1⟩).1
      simp [x'] at this
    · have h2 : r0 - m < m := by omega
      have := (hall ⟨r0 - m, h2⟩).2
      have heq : m + (r0 - m) = r0 := by omega
      simp [y', heq] at this
  have hleaves_sub : Finset.range (2 * m) ⊆ V.filter (fun w => ch1 w = ∅) := by
    intro r0 hr0
    have hr0_lt : r0 < 2 * m := Finset.mem_range.mp hr0
    refine Finset.mem_filter.mpr ⟨hraw r0 hr0_lt, ?_⟩
    simp [ch1, show ¬(2 * m + 2 ≤ r0 ∧ r0 < 2 * m + 2 + C.gates.length) by omega]
  have hbranch_le :
      (V.filter (fun w => (ch1 w).card = 2)).card ≤
        (C.gates.filter (fun g => match g.op with
          | .and => g.inputs.length == 2
          | _ => false)).length := by
    rw [filter_length_eq_finset_card]
    refine Finset.card_le_card_of_injOn (fun w => w - (2 * m + 2)) ?_ ?_
    · intro w hw
      have hcard2 : (ch1 w).card = 2 := (Finset.mem_filter.mp hw).2
      by_cases h1 : 2 * m + 2 ≤ w ∧ w < 2 * m + 2 + C.gates.length
      · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega), ?_⟩
        simp only [ch1, h1, ↓reduceIte] at hcard2
        change (match (gateAt C (w - (2 * m + 2))).op with
          | .and => (gateAt C (w - (2 * m + 2))).inputs.length == 2
          | _ => false) = true
        cases hop : (gateAt C (w - (2 * m + 2))).op with
        | and =>
          simp only [hop] at hcard2 ⊢
          cases hins : (gateAt C (w - (2 * m + 2))).inputs with
          | nil => simp [hins] at hcard2
          | cons a l1 =>
            cases l1 with
            | nil => simp [hins] at hcard2
            | cons b l2 =>
              cases l2 with
              | nil => simp [hins]
              | cons c l3 => simp [hins] at hcard2
        | or =>
          simp only [hop] at hcard2
          cases hfind : (gateAt C (w - (2 * m + 2))).inputs.find? (fun u => v1 u) with
          | none => simp [hfind] at hcard2
          | some a => simp [hfind] at hcard2
        | not => simp [hop] at hcard2
        | mod k => simp [hop] at hcard2
        | maj => simp [hop] at hcard2
      · simp [ch1, h1] at hcard2
    · intro w1 hw1 w2 hw2 heq
      dsimp only at heq
      have hc1 : (ch1 w1).card = 2 := (Finset.mem_filter.mp hw1).2
      have hc2 : (ch1 w2).card = 2 := (Finset.mem_filter.mp hw2).2
      have h1 : 2 * m + 2 ≤ w1 := by
        by_contra hlt
        simp [ch1, show ¬(2 * m + 2 ≤ w1 ∧ w1 < 2 * m + 2 + C.gates.length) by omega] at hc1
      have h2 : 2 * m + 2 ≤ w2 := by
        by_contra hlt
        simp [ch1, show ¬(2 * m + 2 ≤ w2 ∧ w2 < 2 * m + 2 + C.gates.length) by omega] at hc2
      omega
  have h1 := Finset.card_le_card hleaves_sub
  rw [Finset.card_range] at h1
  have h2 : (V.filter (fun w => ch1 w = ∅)).card ≤
      (V.filter (fun w => (ch1 w).card = 2)).card + 1 :=
    reach_leaves_le_branch ch1 hdec hdeg p.val
  omega

-- Lower bound on binary OR gates via 0-certificate at all-zeros

private lemma lower_nOr {m : ℕ} (hm : 2 ≤ m) (C : Circuit)
    (hF2 : FanInTwo C) (hRB : ReadsBack (2 * m + 2) C) (hNot : notCount C ≤ 1)
    (q : Fin (2 * m + 2 + C.size))
    (hq : ∀ x y : Fin m → Bool,
      (C.wires (inpVec x y)).getD q.val false = decide (∃ i, x i = true ∧ y i = true)) :
    m - 1 ≤ (C.gates.filter (fun g => match g.op with
      | .or => g.inputs.length == 2
      | _ => false)).length := by
  let all0x : Fin m → Bool := fun _ => false
  let all0y : Fin m → Bool := fun _ => false
  let v0 : ℕ → Bool := fun w => (C.wires (inpVec all0x all0y)).getD w false
  let ch0 : ℕ → Finset ℕ := fun w =>
    if 2 * m + 2 ≤ w ∧ w < 2 * m + 2 + C.gates.length then
      let g := gateAt C (w - (2 * m + 2))
      match g.op with
      | .or =>
        match g.inputs with
        | [u1, u2] => {u1, u2}
        | [u] => {u}
        | _ => ∅
      | .and =>
        match g.inputs.find? (fun u => !(v0 u)) with
        | some u => {u}
        | none => ∅
      | _ => ∅
    else ∅
  have hdec : ∀ w u, u ∈ ch0 w → u < w := by
    intro w u hu
    simp only [ch0] at hu
    split_ifs at hu with h1
    · set j := w - (2 * m + 2)
      have hj : j < C.gates.length := by omega
      cases hop : (gateAt C j).op with
      | or =>
        simp only [hop] at hu
        cases hins : (gateAt C j).inputs with
        | nil => simp [hins] at hu
        | cons a l1 =>
          cases l1 with
          | nil =>
            simp only [hins, Finset.mem_singleton] at hu
            subst hu
            have := hRB j hj u (by rw [hins]; simp); omega
          | cons b l2 =>
            cases l2 with
            | nil =>
              simp only [hins, Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl
              · have := hRB j hj u (by rw [hins]; simp); omega
              · have := hRB j hj u (by rw [hins]; simp); omega
            | cons c l3 => simp [hins] at hu
      | and =>
        simp only [hop] at hu
        cases hfind : (gateAt C j).inputs.find? (fun u => !(v0 u)) with
        | none => simp [hfind] at hu
        | some a =>
          simp only [hfind, Finset.mem_singleton] at hu
          subst hu
          have hmem := List.mem_of_find?_eq_some hfind
          have := hRB j hj u hmem; omega
      | not => simp [hop] at hu
      | mod k => simp [hop] at hu
      | maj => simp [hop] at hu
    · exact absurd hu (Finset.notMem_empty u)
  have hdeg : ∀ w, (ch0 w).card ≤ 2 := by
    intro w
    simp only [ch0]
    split_ifs
    · cases (gateAt C (w - (2 * m + 2))).op <;> simp
      · cases (gateAt C (w - (2 * m + 2))).inputs.find? (fun u => !(v0 u)) <;> simp
      · cases (gateAt C (w - (2 * m + 2))).inputs with
        | nil => simp
        | cons a l1 =>
          cases l1 with
          | nil => simp
          | cons b l2 =>
            cases l2 with
            | nil => exact Finset.card_le_two
            | cons c l3 => simp
    · simp
  set V := reachSweep ch0 (q.val + 1) {q.val}
  have hV_false : ∀ w ∈ V, w < 2 * m + 2 + C.gates.length ∧ v0 w = false := by
    apply reachSweep_prop ch0 (fun w => w < 2 * m + 2 + C.gates.length ∧ v0 w = false)
    · intro w ⟨hwbd, hw0⟩ u hu
      refine ⟨lt_trans (hdec w u hu) hwbd, ?_⟩
      simp only [ch0] at hu
      split_ifs at hu with h1
      · set j := w - (2 * m + 2)
        have hj : j < C.gates.length := by omega
        have hw : 2 * m + 2 + j = w := by omega
        have hRB0 : ReadsBack (inpVec all0x all0y).length C := by rw [inpVec_length]; exact hRB
        have hval : v0 w = (gateAt C j).op.eval ((gateAt C j).inputs.map v0) := by
          simp only [v0]
          rw [← hw, ← inpVec_length all0x all0y, wires_getD_gate C (inpVec all0x all0y) hRB0 j hj]
        rw [hval] at hw0
        cases hop : (gateAt C j).op with
        | or =>
          simp only [hop] at hu hw0
          cases hins : (gateAt C j).inputs with
          | nil => simp [hins] at hu
          | cons a l1 =>
            cases l1 with
            | nil =>
              simp only [hins, Finset.mem_singleton] at hu
              subst hu
              simp [hins, GateOp.eval] at hw0
              exact hw0
            | cons b l2 =>
              cases l2 with
              | nil =>
                simp only [hins, GateOp.eval, List.map_cons, List.map_nil, List.any_cons,
                  List.any_nil, id_eq, Bool.or_false, Bool.or_eq_false_iff] at hw0
                simp only [hins, Finset.mem_insert, Finset.mem_singleton] at hu
                rcases hu with rfl | rfl
                · exact hw0.1
                · exact hw0.2
              | cons c l3 => simp [hins] at hu
        | and =>
          simp only [hop] at hu
          cases hfind : (gateAt C j).inputs.find? (fun u => !(v0 u)) with
          | none => simp [hfind] at hu
          | some a =>
            simp only [hfind, Finset.mem_singleton] at hu
            subst hu
            have := List.find?_some hfind
            simpa using this
        | not => simp [hop] at hu
        | mod k => simp [hop] at hu
        | maj => simp [hop] at hu
      · exact absurd hu (Finset.notMem_empty u)
    · intro x hx
      rw [Finset.mem_singleton.mp hx]
      refine ⟨q.isLt, ?_⟩
      change (C.wires (inpVec all0x all0y)).getD q.val false = false
      rw [hq all0x all0y]
      simp [all0x, all0y]
  have hpair : ∀ i : Fin m, i.val ∈ V ∨ m + i.val ∈ V := by
    intro i
    by_contra hboth
    push_neg at hboth
    rcases hboth with ⟨hi_not, hmi_not⟩
    let x' : Fin m → Bool := fun k => decide (k = i)
    let y' : Fin m → Bool := fun k => decide (k = i)
    have hstay : ∀ w ∈ V, (C.wires (inpVec x' y')).getD w false = false := by
      intro w
      induction w using Nat.strong_induction_on with
      | _ w ih =>
        intro hwV
        have ⟨hwbd, hw0⟩ := hV_false w hwV
        have hwq : w < q.val + 1 := by
          by_contra hge
          have hmem := reachSweep_ge_mem ch0 hdec (q.val + 1) {q.val} w hwV (by omega)
          rw [Finset.mem_singleton.mp hmem] at hge
          omega
        have hch_sub : ch0 w ⊆ V := reachSweep_closed ch0 hdec (q.val + 1) {q.val} w hwV hwq
        by_cases hwN : w < 2 * m + 2
        · rw [wires_getD_input C (inpVec x' y') w (by rw [inpVec_length]; exact hwN)]
          by_cases h1 : w < m
          · rw [inpVec_getD_x x' y' w h1]
            have hne : (⟨w, h1⟩ : Fin m) ≠ i := by
              intro heq
              apply hi_not
              have : i.val = w := congrArg Fin.val heq.symm
              exact this ▸ hwV
            simp [x', hne]
          · by_cases h2 : w < 2 * m
            · have hsub : w - m < m := by omega
              have heq : m + (w - m) = w := by omega
              rw [← heq, inpVec_getD_y x' y' (w - m) hsub]
              have hne : (⟨w - m, hsub⟩ : Fin m) ≠ i := by
                intro heq2
                apply hmi_not
                have : m + i.val = w := by
                  have hval : w - m = i.val := congrArg Fin.val heq2
                  omega
                exact this ▸ hwV
              simp [y', hne]
            · by_cases h3 : w = 2 * m
              · subst h3
                exact inpVec_getD_false x' y'
              · exfalso
                have h4 : w = 2 * m + 1 := by omega
                subst h4
                simp only [v0] at hw0
                rw [wires_getD_input C (inpVec all0x all0y) (2 * m + 1)
                  (by rw [inpVec_length]; omega), inpVec_getD_true] at hw0
                simp at hw0
        · set j := w - (2 * m + 2)
          have hj : j < C.gates.length := by omega
          have hw_eq : 2 * m + 2 + j = w := by omega
          have hRB' : ReadsBack (inpVec x' y').length C := by rw [inpVec_length]; exact hRB
          have hRB0 : ReadsBack (inpVec all0x all0y).length C := by rw [inpVec_length]; exact hRB
          rw [← hw_eq, ← inpVec_length x' y', wires_getD_gate C (inpVec x' y') hRB' j hj]
          have hgmem : gateAt C j ∈ C.gates := by
            simp only [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
              Option.getD_some]
            exact List.getElem_mem hj
          have ⟨hop, hlen2⟩ := hF2 (gateAt C j) hgmem
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
          rcases hop with hand | hor | hnot
          · rw [hand]
            have hval0 : (gateAt C j).inputs.all v0 = false := by
              have h0 := hw0
              simp only [v0] at h0
              rw [← hw_eq, ← inpVec_length all0x all0y,
                wires_getD_gate C (inpVec all0x all0y) hRB0 j hj, hand] at h0
              simpa [GateOp.eval, List.all_map, Function.comp_def, v0] using h0
            have hex : ∃ u0 ∈ (gateAt C j).inputs, !(v0 u0) = true := by
              rw [Bool.eq_false_iff] at hval0
              have : ¬ ∀ u ∈ (gateAt C j).inputs, v0 u = true := by
                simpa [List.all_eq_true] using hval0
              push_neg at this
              rcases this with ⟨u0, hu0, hne⟩
              exact ⟨u0, hu0, by cases h : v0 u0 <;> simp_all⟩
            rcases hex with ⟨u0, hu0_mem, hu0_nv⟩
            have hne_none : (gateAt C j).inputs.find? (fun u => !(v0 u)) ≠ none := by
              rw [ne_eq, List.find?_eq_none]
              push_neg
              exact ⟨u0, hu0_mem, hu0_nv⟩
            cases hfind : (gateAt C j).inputs.find? (fun u => !(v0 u)) with
            | none => exact absurd hfind hne_none
            | some a =>
              have ha_mem : a ∈ (gateAt C j).inputs := List.mem_of_find?_eq_some hfind
              have haV : a ∈ V := by
                apply hch_sub
                simp [ch0, show 2 * m + 2 ≤ w ∧ w < 2 * m + 2 + C.gates.length by omega,
                  j, hand, hfind]
              have ha_lt : a < w := by
                have := hRB j hj a ha_mem; omega
              have ha' := ih a ha_lt haV
              simp only [GateOp.eval, Bool.eq_false_iff, ne_eq, List.all_eq_true, List.mem_map,
                id_eq]
              intro hall
              have := hall false ⟨a, ha_mem, ha'⟩
              exact Bool.false_ne_true this
          · rw [hor]
            cases hins : (gateAt C j).inputs with
            | nil => simp [GateOp.eval]
            | cons a l1 =>
              cases l1 with
              | nil =>
                have haV : a ∈ V := by
                  apply hch_sub
                  simp [ch0, show 2 * m + 2 ≤ w ∧ w < 2 * m + 2 + C.gates.length by omega,
                    j, hor, hins]
                have ha_lt : a < w := by
                  have := hRB j hj a (by rw [hins]; simp); omega
                simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil,
                  id_eq, Bool.or_false, ih a ha_lt haV]
              | cons b l2 =>
                cases l2 with
                | nil =>
                  have haV : a ∈ V := by
                    apply hch_sub
                    simp [ch0, show 2 * m + 2 ≤ w ∧ w < 2 * m + 2 + C.gates.length by omega,
                      j, hor, hins]
                  have hbV : b ∈ V := by
                    apply hch_sub
                    simp [ch0, show 2 * m + 2 ≤ w ∧ w < 2 * m + 2 + C.gates.length by omega,
                      j, hor, hins]
                  have ha_lt : a < w := by
                    have := hRB j hj a (by rw [hins]; simp); omega
                  have hb_lt : b < w := by
                    have := hRB j hj b (by rw [hins]; simp); omega
                  simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil,
                    id_eq, Bool.or_false, ih a ha_lt haV, ih b hb_lt hbV]
                | cons c l3 =>
                  rw [hins] at hlen2
                  simp at hlen2
          · rw [← wires_getD_gate C (inpVec x' y') hRB' j hj, inpVec_length x' y']
            have hle : leIn all0x all0y x' y' := ⟨fun _ => by simp [all0x], fun _ => by simp [all0y]⟩
            have hanti := not_gate_antimono C hF2 hRB hNot hj hnot hle
            have hw0' : (C.wires (inpVec all0x all0y)).getD (2 * m + 2 + j) false = false := by
              simpa [v0, hw_eq] using hw0
            rw [hw0'] at hanti
            cases hval : (C.wires (inpVec x' y')).getD (2 * m + 2 + j) false
            · rfl
            · rw [hval] at hanti; exact absurd hanti (by decide)
    have hqV : q.val ∈ V := subset_reachSweep ch0 (q.val + 1) {q.val} (Finset.mem_singleton_self _)
    have hq_false := hstay q.val hqV
    rw [hq x' y'] at hq_false
    have hhex : ∃ k : Fin m, x' k = true ∧ y' k = true := ⟨i, by simp [x'], by simp [y']⟩
    rw [decide_eq_true hhex] at hq_false
    simp at hq_false
  let pick : Fin m → ℕ := fun i => if i.val ∈ V then i.val else m + i.val
  have hm_le_leaves : m ≤ (V.filter (fun w => ch0 w = ∅)).card := by
    have hcard_univ : (Finset.univ : Finset (Fin m)).card = m := by simp
    rw [← hcard_univ]
    refine Finset.card_le_card_of_injOn pick ?_ ?_
    · intro i _
      simp only [Finset.mem_coe, Finset.mem_filter, pick]
      split_ifs with hi
      · refine ⟨hi, ?_⟩
        simp [ch0, show ¬(2 * m + 2 ≤ i.val ∧ i.val < 2 * m + 2 + C.gates.length) by omega]
      · have hmi : m + i.val ∈ V := (hpair i).resolve_left hi
        refine ⟨hmi, ?_⟩
        simp [ch0, show ¬(2 * m + 2 ≤ m + i.val ∧ m + i.val < 2 * m + 2 + C.gates.length) by omega]
    · intro i _ j _ heq
      simp only [pick] at heq
      split_ifs at heq <;> apply Fin.ext <;> omega
  have hbranch_le :
      (V.filter (fun w => (ch0 w).card = 2)).card ≤
        (C.gates.filter (fun g => match g.op with
          | .or => g.inputs.length == 2
          | _ => false)).length := by
    rw [filter_length_eq_finset_card]
    refine Finset.card_le_card_of_injOn (fun w => w - (2 * m + 2)) ?_ ?_
    · intro w hw
      have hcard2 : (ch0 w).card = 2 := (Finset.mem_filter.mp hw).2
      by_cases h1 : 2 * m + 2 ≤ w ∧ w < 2 * m + 2 + C.gates.length
      · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega), ?_⟩
        simp only [ch0, h1, ↓reduceIte] at hcard2
        change (match (gateAt C (w - (2 * m + 2))).op with
          | .or => (gateAt C (w - (2 * m + 2))).inputs.length == 2
          | _ => false) = true
        cases hop : (gateAt C (w - (2 * m + 2))).op with
        | or =>
          simp only [hop] at hcard2 ⊢
          cases hins : (gateAt C (w - (2 * m + 2))).inputs with
          | nil => simp [hins] at hcard2
          | cons a l1 =>
            cases l1 with
            | nil => simp [hins] at hcard2
            | cons b l2 =>
              cases l2 with
              | nil => simp [hins]
              | cons c l3 => simp [hins] at hcard2
        | and =>
          simp only [hop] at hcard2
          cases hfind : (gateAt C (w - (2 * m + 2))).inputs.find? (fun u => !(v0 u)) with
          | none => simp [hfind] at hcard2
          | some a => simp [hfind] at hcard2
        | not => simp [hop] at hcard2
        | mod k => simp [hop] at hcard2
        | maj => simp [hop] at hcard2
      · simp [ch0, h1] at hcard2
    · intro w1 hw1 w2 hw2 heq
      dsimp only at heq
      have hc1 : (ch0 w1).card = 2 := (Finset.mem_filter.mp hw1).2
      have hc2 : (ch0 w2).card = 2 := (Finset.mem_filter.mp hw2).2
      have h1 : 2 * m + 2 ≤ w1 := by
        by_contra hlt
        simp [ch0, show ¬(2 * m + 2 ≤ w1 ∧ w1 < 2 * m + 2 + C.gates.length) by omega] at hc1
      have h2 : 2 * m + 2 ≤ w2 := by
        by_contra hlt
        simp [ch0, show ¬(2 * m + 2 ≤ w2 ∧ w2 < 2 * m + 2 + C.gates.length) by omega] at hc2
      omega
  have h2 : (V.filter (fun w => ch0 w = ∅)).card ≤
      (V.filter (fun w => (ch0 w).card = 2)).card + 1 :=
    reach_leaves_le_branch ch0 hdec hdeg q.val
  omega

-- Explicit monotone circuit of size 3*m - 2 with 0 NOT gates

private def buildCircuit (m : ℕ) : Circuit :=
  let N := 2 * m + 2
  let g1 : List Gate := List.ofFn (fun i : Fin m => ⟨GateOp.and, [i.val, m + i.val]⟩)
  let g2 : List Gate := List.ofFn (fun k : Fin (m - 1) =>
    ⟨GateOp.and, [if k.val = 0 then N else N + m + k.val - 1, N + k.val + 1]⟩)
  let g3 : List Gate := List.ofFn (fun k : Fin (m - 1) =>
    ⟨GateOp.or, [if k.val = 0 then N else N + (2 * m - 1) + k.val - 1, N + k.val + 1]⟩)
  ⟨g1 ++ g2 ++ g3, 0⟩

private lemma buildCircuit_size (m : ℕ) (hm : 2 ≤ m) :
    (buildCircuit m).size = 3 * m - 2 := by
  simp [buildCircuit, Circuit.size]
  omega

private lemma buildCircuit_notCount (m : ℕ) :
    notCount (buildCircuit m) = 0 := by
  letI : DecidableEq GateOp := PEqualNP.CircuitLowerBounds.lineDegreeGateOpDecEq
  unfold notCount buildCircuit
  simp only [List.filter_append, List.length_append]
  have hnil : ∀ (l : List Gate), (∀ g ∈ l, g.op ≠ GateOp.not) →
      (l.filter fun g => decide (g.op = GateOp.not)).length = 0 := by
    intro l hl
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro g hg
    simp [hl g hg]
  rw [hnil, hnil, hnil]
  · intro g hg
    simp only [List.mem_ofFn] at hg
    rcases hg with ⟨_, rfl⟩
    intro h; cases h
  · intro g hg
    simp only [List.mem_ofFn] at hg
    rcases hg with ⟨_, rfl⟩
    intro h; cases h
  · intro g hg
    simp only [List.mem_ofFn] at hg
    rcases hg with ⟨_, rfl⟩
    intro h; cases h

private lemma buildCircuit_fanInTwo (m : ℕ) :
    FanInTwo (buildCircuit m) := by
  intro g hg
  simp only [buildCircuit, List.mem_append, List.mem_ofFn] at hg
  rcases hg with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> simp

private lemma buildCircuit_gateAt_stage1 (m : ℕ) (j : ℕ) (hj : j < m) :
    gateAt (buildCircuit m) j = ⟨GateOp.and, [j, m + j]⟩ := by
  have hj1 : j < (List.ofFn (fun i : Fin m =>
      (⟨GateOp.and, [i.val, m + i.val]⟩ : Gate))).length := by simp [hj]
  have hj12 : j < (List.ofFn (fun i : Fin m =>
      (⟨GateOp.and, [i.val, m + i.val]⟩ : Gate)) ++
    List.ofFn (fun k : Fin (m - 1) =>
      (⟨GateOp.and, [if k.val = 0 then 2 * m + 2 else 2 * m + 2 + m + k.val - 1,
        2 * m + 2 + k.val + 1]⟩ : Gate))).length := by simp; omega
  simp only [gateAt, buildCircuit, List.getD_eq_getElem?_getD,
    List.getElem?_append_left hj12, List.getElem?_append_left hj1, List.getElem?_ofFn, hj,
    ↓reduceDIte, Option.getD_some]

private lemma buildCircuit_gateAt_stage2 (m : ℕ) (k : ℕ) (hk : k < m - 1) :
    gateAt (buildCircuit m) (m + k) =
      ⟨GateOp.and, [if k = 0 then 2 * m + 2 else 2 * m + 2 + m + k - 1,
        2 * m + 2 + k + 1]⟩ := by
  have h1 : (List.ofFn (fun i : Fin m =>
      (⟨GateOp.and, [i.val, m + i.val]⟩ : Gate))).length = m := List.length_ofFn
  have h12 : m + k < (List.ofFn (fun i : Fin m =>
      (⟨GateOp.and, [i.val, m + i.val]⟩ : Gate)) ++
    List.ofFn (fun k : Fin (m - 1) =>
      (⟨GateOp.and, [if k.val = 0 then 2 * m + 2 else 2 * m + 2 + m + k.val - 1,
        2 * m + 2 + k.val + 1]⟩ : Gate))).length := by simp; omega
  have hge : (List.ofFn (fun i : Fin m =>
      (⟨GateOp.and, [i.val, m + i.val]⟩ : Gate))).length ≤ m + k := by omega
  simp only [gateAt, buildCircuit, List.getD_eq_getElem?_getD,
    List.getElem?_append_left h12, List.getElem?_append_right hge, h1,
    Nat.add_sub_cancel_left, List.getElem?_ofFn, hk, ↓reduceDIte, Option.getD_some]

private lemma buildCircuit_gateAt_stage3 (m : ℕ) (hm : 2 ≤ m) (k : ℕ) (hk : k < m - 1) :
    gateAt (buildCircuit m) (2 * m - 1 + k) =
      ⟨GateOp.or, [if k = 0 then 2 * m + 2 else 2 * m + 2 + (2 * m - 1) + k - 1,
        2 * m + 2 + k + 1]⟩ := by
  have h12_len : (List.ofFn (fun i : Fin m =>
      (⟨GateOp.and, [i.val, m + i.val]⟩ : Gate)) ++
    List.ofFn (fun k : Fin (m - 1) =>
      (⟨GateOp.and, [if k.val = 0 then 2 * m + 2 else 2 * m + 2 + m + k.val - 1,
        2 * m + 2 + k.val + 1]⟩ : Gate))).length = 2 * m - 1 := by simp; omega
  have hge : (List.ofFn (fun i : Fin m =>
      (⟨GateOp.and, [i.val, m + i.val]⟩ : Gate)) ++
    List.ofFn (fun k : Fin (m - 1) =>
      (⟨GateOp.and, [if k.val = 0 then 2 * m + 2 else 2 * m + 2 + m + k.val - 1,
        2 * m + 2 + k.val + 1]⟩ : Gate))).length ≤ 2 * m - 1 + k := by omega
  simp only [gateAt, buildCircuit, List.getD_eq_getElem?_getD,
    List.getElem?_append_right hge, h12_len, Nat.add_sub_cancel_left,
    List.getElem?_ofFn, hk, ↓reduceDIte, Option.getD_some]

private lemma buildCircuit_readsBack (m : ℕ) (hm : 2 ≤ m) :
    ReadsBack (2 * m + 2) (buildCircuit m) := by
  intro j hj u hu
  have hlen : (buildCircuit m).gates.length = 3 * m - 2 := buildCircuit_size m hm
  by_cases h1 : j < m
  · rw [buildCircuit_gateAt_stage1 m j h1] at hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    omega
  · by_cases h2 : j < 2 * m - 1
    · set k := j - m
      have hk : k < m - 1 := by omega
      have hj_eq : m + k = j := by omega
      rw [← hj_eq, buildCircuit_gateAt_stage2 m k hk] at hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · split_ifs <;> omega
      · omega
    · set k := j - (2 * m - 1)
      have hk : k < m - 1 := by omega
      have hj_eq : 2 * m - 1 + k = j := by omega
      rw [← hj_eq, buildCircuit_gateAt_stage3 m hm k hk] at hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · split_ifs <;> omega
      · omega

private lemma buildCircuit_realizes (m : ℕ) (hm : 2 ≤ m) :
    ∃ p q : Fin (2 * m + 2 + (buildCircuit m).size), ∀ x y : Fin m → Bool,
      let z := (buildCircuit m).wires (inpVec x y)
      z.getD p.val false = decide (∀ i, x i = true ∧ y i = true) ∧
      z.getD q.val false = decide (∃ i, x i = true ∧ y i = true) := by
  have hsize : (buildCircuit m).size = 3 * m - 2 := buildCircuit_size m hm
  have hRB := buildCircuit_readsBack m hm
  have hm0 : 0 < m := by omega
  have hm1 : 1 < m := by omega
  refine ⟨⟨2 * m + 2 + (2 * m - 2), by omega⟩, ⟨2 * m + 2 + (3 * m - 3), by omega⟩, ?_⟩
  intro x y
  dsimp only
  set C := buildCircuit m
  have hRB' : ReadsBack (inpVec x y).length C := by rw [inpVec_length]; exact hRB
  have hs1 : ∀ i : ℕ, (hi : i < m) →
      (C.wires (inpVec x y)).getD (2 * m + 2 + i) false = (x ⟨i, hi⟩ && y ⟨i, hi⟩) := by
    intro i hi
    have hj : i < C.gates.length := by change i < C.size; omega
    rw [← inpVec_length x y, wires_getD_gate C (inpVec x y) hRB' i hj,
      buildCircuit_gateAt_stage1 m i hi]
    simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq,
      Bool.and_true]
    rw [wires_getD_input C (inpVec x y) i (by rw [inpVec_length]; omega)]
    rw [wires_getD_input C (inpVec x y) (m + i) (by rw [inpVec_length]; omega)]
    rw [inpVec_getD_x x y i hi, inpVec_getD_y x y i hi]
  have hs2 : ∀ k : ℕ, k < m - 1 →
      (C.wires (inpVec x y)).getD (2 * m + 2 + (m + k)) false =
        decide (∀ i : Fin m, i.val ≤ k + 1 → x i = true ∧ y i = true) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hj : m + 0 < C.gates.length := by change m + 0 < C.size; omega
      rw [← inpVec_length x y, wires_getD_gate C (inpVec x y) hRB' (m + 0) hj,
        buildCircuit_gateAt_stage2 m 0 hk]
      simp only [↓reduceIte, Nat.add_zero, GateOp.eval, List.map_cons, List.map_nil,
        List.all_cons, List.all_nil, id_eq, Bool.and_true]
      have h0 := hs1 0 hm0
      have h1 := hs1 1 hm1
      simp only [Nat.add_zero] at h0
      rw [h0, h1]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · intro ⟨⟨hx0, hy0⟩, ⟨hx1, hy1⟩⟩ i hi
        have hcases : i.val = 0 ∨ i.val = 1 := by omega
        rcases hcases with h | h
        · rw [show i = ⟨0, hm0⟩ from Fin.ext h]; exact ⟨hx0, hy0⟩
        · rw [show i = ⟨1, hm1⟩ from Fin.ext h]; exact ⟨hx1, hy1⟩
      · intro h
        exact ⟨h ⟨0, hm0⟩ (by simp), h ⟨1, hm1⟩ (by simp)⟩
    | succ k ih =>
      intro hk
      have hk2 : k + 2 < m := by omega
      have hj : m + (k + 1) < C.gates.length := by change m + (k + 1) < C.size; omega
      rw [← inpVec_length x y, wires_getD_gate C (inpVec x y) hRB' (m + (k + 1)) hj,
        buildCircuit_gateAt_stage2 m (k + 1) hk]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, GateOp.eval,
        List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq, Bool.and_true]
      have hprev_eq : 2 * m + 2 + m + (k + 1) - 1 = 2 * m + 2 + (m + k) := by omega
      have hcur_eq : 2 * m + 2 + (k + 1) + 1 = 2 * m + 2 + (k + 2) := by omega
      rw [hprev_eq, ih (by omega), hcur_eq, hs1 (k + 2) hk2]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · intro ⟨hprev, hx, hy⟩ i hi
        by_cases hle : i.val ≤ k + 1
        · exact hprev i hle
        · rw [show i = ⟨k + 2, hk2⟩ from Fin.ext (by dsimp only; omega)]
          exact ⟨hx, hy⟩
      · intro h
        exact ⟨fun i hi => h i (by omega), h ⟨k + 2, hk2⟩ (by simp)⟩
  have hs3 : ∀ k : ℕ, k < m - 1 →
      (C.wires (inpVec x y)).getD (2 * m + 2 + (2 * m - 1 + k)) false =
        decide (∃ i : Fin m, i.val ≤ k + 1 ∧ x i = true ∧ y i = true) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hj : 2 * m - 1 + 0 < C.gates.length := by change 2 * m - 1 + 0 < C.size; omega
      rw [← inpVec_length x y, wires_getD_gate C (inpVec x y) hRB' (2 * m - 1 + 0) hj,
        buildCircuit_gateAt_stage3 m hm 0 hk]
      simp only [↓reduceIte, Nat.add_zero, GateOp.eval, List.map_cons, List.map_nil,
        List.any_cons, List.any_nil, id_eq, Bool.or_false]
      have h0 := hs1 0 hm0
      have h1 := hs1 1 hm1
      simp only [Nat.add_zero] at h0
      rw [h0, h1]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro (⟨hx0, hy0⟩ | ⟨hx1, hy1⟩)
        · exact ⟨⟨0, hm0⟩, by simp, hx0, hy0⟩
        · exact ⟨⟨1, hm1⟩, by simp, hx1, hy1⟩
      · rintro ⟨i, hi, hxi, hyi⟩
        have hcases : i.val = 0 ∨ i.val = 1 := by omega
        rcases hcases with h | h
        · left; rw [show i = ⟨0, hm0⟩ from Fin.ext h] at hxi hyi; exact ⟨hxi, hyi⟩
        · right; rw [show i = ⟨1, hm1⟩ from Fin.ext h] at hxi hyi; exact ⟨hxi, hyi⟩
    | succ k ih =>
      intro hk
      have hk2 : k + 2 < m := by omega
      have hj : 2 * m - 1 + (k + 1) < C.gates.length := by
        change 2 * m - 1 + (k + 1) < C.size; omega
      rw [← inpVec_length x y, wires_getD_gate C (inpVec x y) hRB' (2 * m - 1 + (k + 1)) hj,
        buildCircuit_gateAt_stage3 m hm (k + 1) hk]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, GateOp.eval,
        List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq, Bool.or_false]
      have hprev_eq : 2 * m + 2 + (2 * m - 1) + (k + 1) - 1 =
          2 * m + 2 + (2 * m - 1 + k) := by omega
      have hcur_eq : 2 * m + 2 + (k + 1) + 1 = 2 * m + 2 + (k + 2) := by omega
      rw [hprev_eq, ih (by omega), hcur_eq, hs1 (k + 2) hk2]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro (⟨i, hi, hxi, hyi⟩ | ⟨hx, hy⟩)
        · exact ⟨i, by omega, hxi, hyi⟩
        · exact ⟨⟨k + 2, hk2⟩, by simp, hx, hy⟩
      · rintro ⟨i, hi, hxi, hyi⟩
        by_cases hle : i.val ≤ k + 1
        · exact Or.inl ⟨i, hle, hxi, hyi⟩
        · right
          rw [show i = ⟨k + 2, hk2⟩ from Fin.ext (by dsimp only; omega)] at hxi hyi
          exact ⟨hxi, hyi⟩
  constructor
  · have hp_eq : 2 * m + 2 + (2 * m - 2) = 2 * m + 2 + (m + (m - 2)) := by omega
    rw [hp_eq, hs2 (m - 2) (by omega)]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor
    · intro h i
      exact h i (by omega)
    · intro h i _
      exact h i
  · have hq_eq : 2 * m + 2 + (3 * m - 3) = 2 * m + 2 + (2 * m - 1 + (m - 2)) := by omega
    rw [hq_eq, hs3 (m - 2) (by omega)]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨i, _, hxi, hyi⟩
      exact ⟨i, hxi, hyi⟩
    · rintro ⟨i, hxi, hyi⟩
      exact ⟨i, by omega, hxi, hyi⟩

private lemma main_1552 :
∀ m : Nat, 2 ≤ m →
  let realizes := fun (C : PEqualNP.CircuitLowerBounds.Circuit) =>
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (2*m+2) C ∧
    ∃ p q : Fin (2*m+2+C.size), ∀ x y : Fin m → Bool,
      let z := C.wires (List.ofFn x ++ List.ofFn y ++ [false,true])
      z.getD p.val false = decide (∀ i, x i = true ∧ y i = true) ∧
      z.getD q.val false = decide (∃ i, x i = true ∧ y i = true)
  let nAnd := fun (C : PEqualNP.CircuitLowerBounds.Circuit) =>
    (C.gates.filter (fun g => match g.op with
      | .and => g.inputs.length == 2
      | _ => false)).length
  let nOr := fun (C : PEqualNP.CircuitLowerBounds.Circuit) =>
    (C.gates.filter (fun g => match g.op with
      | .or => g.inputs.length == 2
      | _ => false)).length
  (∃ C, realizes C ∧ PEqualNP.NotBracket.notCount C = 0 ∧ C.size = 3*m-2) ∧
  ∀ C, realizes C → PEqualNP.NotBracket.notCount C ≤ 1 →
    2*m-1 ≤ nAnd C ∧ m-1 ≤ nOr C ∧
    3*m-2 + PEqualNP.NotBracket.notCount C ≤ C.size := by
  intro m hm
  dsimp only
  constructor
  · refine ⟨buildCircuit m, ?_, buildCircuit_notCount m, buildCircuit_size m hm⟩
    exact ⟨buildCircuit_fanInTwo m, buildCircuit_readsBack m hm, buildCircuit_realizes m hm⟩
  · intro C ⟨hF2, hRB, p, q, hpq⟩ hNot
    have hA := lower_nAnd hm C hF2 hRB hNot p (fun x y => (hpq x y).1)
    have hO := lower_nOr hm C hF2 hRB hNot q (fun x y => (hpq x y).2)
    refine ⟨hA, hO, ?_⟩
    have hdisj :
        (C.gates.filter (fun g => match g.op with
          | .and => g.inputs.length == 2
          | _ => false)).length +
        (C.gates.filter (fun g => match g.op with
          | .or => g.inputs.length == 2
          | _ => false)).length +
        PEqualNP.NotBracket.notCount C ≤ C.size := by
      unfold PEqualNP.NotBracket.notCount PEqualNP.CircuitLowerBounds.Circuit.size
      apply filter_three_disj_le
      · intro g ⟨h1, h2⟩; cases hg : g.op <;> simp [hg] at h1 h2
      · intro g ⟨h1, h2⟩; cases hg : g.op <;> simp [hg] at h1 h2
      · intro g ⟨h1, h2⟩; cases hg : g.op <;> simp [hg] at h1 h2
    omega

end PEqualNP.Outside.L_lib_1552_aux

theorem PEqualNP.Outside.L_lib_1552 :
∀ m : Nat, 2 ≤ m →
  let realizes := fun (C : PEqualNP.CircuitLowerBounds.Circuit) =>
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (2*m+2) C ∧
    ∃ p q : Fin (2*m+2+C.size), ∀ x y : Fin m → Bool,
      let z := C.wires (List.ofFn x ++ List.ofFn y ++ [false,true])
      z.getD p.val false = decide (∀ i, x i = true ∧ y i = true) ∧
      z.getD q.val false = decide (∃ i, x i = true ∧ y i = true)
  let nAnd := fun (C : PEqualNP.CircuitLowerBounds.Circuit) =>
    (C.gates.filter (fun g => match g.op with
      | .and => g.inputs.length == 2
      | _ => false)).length
  let nOr := fun (C : PEqualNP.CircuitLowerBounds.Circuit) =>
    (C.gates.filter (fun g => match g.op with
      | .or => g.inputs.length == 2
      | _ => false)).length
  (∃ C, realizes C ∧ PEqualNP.NotBracket.notCount C = 0 ∧ C.size = 3*m-2) ∧
  ∀ C, realizes C → PEqualNP.NotBracket.notCount C ≤ 1 →
    2*m-1 ≤ nAnd C ∧ m-1 ≤ nOr C ∧
    3*m-2 + PEqualNP.NotBracket.notCount C ≤ C.size :=
  PEqualNP.Outside.L_lib_1552_aux.main_1552
