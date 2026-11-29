import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_60751_aux.M29768

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents

private def nonlinear (g : Gate) : Bool :=
  (g.inputs.length == 2) &&
  xor (xor (g.op.eval [false, false]) (g.op.eval [false, true]))
      (xor (g.op.eval [true, false]) (g.op.eval [true, true]))

private def depths (width : ℕ) (C : Circuit) : List ℕ :=
  C.gates.foldl (fun (ds : List ℕ) g =>
    ds ++ [(g.inputs.map (fun a => ds.getD a 0)).foldr max 0 + (nonlinear g).toNat])
    (List.replicate width 0)

private def b2z (b : Bool) : ZMod 2 := if b then 1 else 0

private theorem b2z_inj {a b : Bool} (h : b2z a = b2z b) : a = b := by
  cases a <;> cases b <;> revert h <;> decide

private theorem zmod2_add_self (t : ZMod 2) : t + t = 0 := by
  revert t
  decide

private theorem zmod2_cases (t : ZMod 2) : t = 0 ∨ t = 1 := by
  revert t
  decide

private theorem b2z_decide_eq_one (t : ZMod 2) : b2z (decide (t = 1)) = t := by
  revert t
  decide

private theorem gate_eval_one_affine (op : GateOp) :
    ∃ c0 c1 : ZMod 2, ∀ x : Bool, b2z (op.eval [x]) = c0 + c1 * b2z x := by
  refine ⟨b2z (op.eval [false]), b2z (op.eval [true]) + b2z (op.eval [false]), fun x => ?_⟩
  cases x
  · simp [b2z]
  · simp only [b2z, ↓reduceIte, mul_one]
    generalize op.eval [false] = a
    generalize op.eval [true] = b
    cases a <;> cases b <;> decide

private theorem gate_eval_two_poly (op : GateOp) :
    ∃ c0 c1 c2 : ZMod 2, ∀ x y : Bool,
      b2z (op.eval [x, y]) = c0 + c1 * b2z x + c2 * b2z y +
        b2z (xor (xor (op.eval [false, false]) (op.eval [false, true]))
                 (xor (op.eval [true, false]) (op.eval [true, true]))) * (b2z x * b2z y) := by
  refine ⟨b2z (op.eval [false, false]),
    b2z (op.eval [true, false]) + b2z (op.eval [false, false]),
    b2z (op.eval [false, true]) + b2z (op.eval [false, false]), fun x y => ?_⟩
  cases x <;> cases y <;>
  · generalize op.eval [false, false] = a
    generalize op.eval [false, true] = b
    generalize op.eval [true, false] = c
    generalize op.eval [true, true] = d
    cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem foldr_max_le_iff (l : List ℕ) (k : ℕ) :
    l.foldr max 0 ≤ k ↔ ∀ a ∈ l, a ≤ k := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldr_cons, max_le_iff, List.mem_cons, forall_eq_or_imp, ih]

private theorem mem_le_foldr_max {l : List ℕ} {a : ℕ} (ha : a ∈ l) :
    a ≤ l.foldr max 0 :=
  (foldr_max_le_iff l (l.foldr max 0)).1 (le_refl _) a ha

private def runFold {α : Type} (step : List α → Gate → α) (init : List α) (gs : List Gate) : List α :=
  gs.foldl (fun l g => l ++ [step l g]) init

private theorem runFold_length {α : Type} (step : List α → Gate → α) (init : List α) (gs : List Gate) :
    (runFold step init gs).length = init.length + gs.length := by
  unfold runFold
  induction gs generalizing init with
  | nil => simp
  | cons g rest ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih, List.length_append, List.length_singleton]
    omega

private theorem runFold_append {α : Type} (step : List α → Gate → α) (init : List α)
    (gs1 gs2 : List Gate) :
    runFold step init (gs1 ++ gs2) = runFold step (runFold step init gs1) gs2 := by
  unfold runFold
  exact List.foldl_append

private theorem getD_append_left {α : Type} (l1 l2 : List α) (i : ℕ) (d0 : α) (hi : i < l1.length) :
    (l1 ++ l2).getD i d0 = l1.getD i d0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem getD_of_ge {α : Type} (l : List α) (i : ℕ) (d0 : α) (hi : l.length ≤ i) :
    l.getD i d0 = d0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi, Option.getD_none]

private theorem runFold_getD_prefix {α : Type} (step : List α → Gate → α) (init : List α)
    (gs : List Gate) (w : ℕ) (d0 : α) (hw : w < init.length) :
    (runFold step init gs).getD w d0 = init.getD w d0 := by
  unfold runFold
  induction gs generalizing init with
  | nil => rfl
  | cons g rest ih =>
    simp only [List.foldl_cons]
    have hw' : w < (init ++ [step init g]).length := by
      rw [List.length_append, List.length_singleton]; omega
    rw [ih (init ++ [step init g]) hw', getD_append_left _ _ _ _ hw]

private theorem runFold_getD_gate {α : Type} (step : List α → Gate → α) (init : List α)
    (gs : List Gate) (idx : ℕ) (hidx : idx < gs.length) (d0 : α) :
    (runFold step init gs).getD (init.length + idx) d0 =
      step (runFold step init (gs.take idx)) (gs[idx]) := by
  have hsplit : gs = gs.take idx ++ [gs[idx]] ++ gs.drop (idx + 1) := by
    conv_lhs => rw [← List.take_append_drop idx gs]
    rw [List.append_assoc, List.singleton_append]
    congr 1
    exact (List.cons_getElem_drop_succ (h := hidx)).symm
  conv_lhs => rw [hsplit]
  rw [runFold_append, runFold_append]
  have hlen_take : (runFold step init (gs.take idx)).length = init.length + idx := by
    rw [runFold_length, List.length_take, min_eq_left (le_of_lt hidx)]
  have hlen1 : init.length + idx < (runFold step (runFold step init (gs.take idx)) [gs[idx]]).length := by
    rw [runFold_length, hlen_take, List.length_singleton]; omega
  rw [runFold_getD_prefix step _ (gs.drop (idx + 1)) (init.length + idx) d0 hlen1]
  unfold runFold
  simp only [List.foldl_cons, List.foldl_nil, List.getD_eq_getElem?_getD]
  have heq : init.length + idx = (gs.take idx |>.foldl (fun l g => l ++ [step l g]) init).length :=
    hlen_take.symm
  rw [List.getElem?_append_right (le_of_eq heq.symm), Nat.sub_eq_zero_of_le (le_of_eq heq)]
  rfl

private theorem wires_eq_runFold (C : Circuit) (x : List Bool) :
    C.wires x = runFold (fun w g => g.op.eval (g.inputs.map fun i => w.getD i false)) x C.gates :=
  rfl

private theorem depths_eq_runFold (width : ℕ) (C : Circuit) :
    depths width C = runFold (fun ds g =>
      (g.inputs.map fun a => ds.getD a 0).foldr max 0 + (nonlinear g).toNat)
      (List.replicate width 0) C.gates :=
  rfl

private theorem oneEach_length {n m : ℕ} (a : Fin n) (b : Fin m) :
    (oneEach a b).length = n + m := by
  simp [oneEach]

private theorem oneEach_getD_left {n m : ℕ} (a : Fin n) (b : Fin m) (w : ℕ) (hw : w < n) :
    (oneEach a b).getD w false = decide ((⟨w, hw⟩ : Fin n) = a) := by
  unfold oneEach
  rw [getD_append_left _ _ _ _ (by simp [hw])]
  simp [List.getD_eq_getElem?_getD, hw]

private theorem oneEach_getD_right {n m : ℕ} (a : Fin n) (b : Fin m) (w : ℕ)
    (hlo : n ≤ w) (hhi : w < n + m) :
    (oneEach a b).getD w false = decide ((⟨w - n, by omega⟩ : Fin m) = b) := by
  unfold oneEach
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by simp [hlo])]
  simp only [List.length_ofFn]
  have hlt : w - n < m := by omega
  simp [hlt]

private theorem gateAt_eq_getElem (C : Circuit) (idx : ℕ) (hidx : idx < C.gates.length) :
    gateAt C idx = C.gates[idx] := by
  simp [gateAt, List.getD_eq_getElem?_getD, hidx]

private theorem wires_getD_gate {n m : ℕ} (C : Circuit) (hRB : ReadsBack (n + m) C)
    (a : Fin n) (b : Fin m) (idx : ℕ) (hidx : idx < C.gates.length) :
    (C.wires (oneEach a b)).getD (n + m + idx) false =
      C.gates[idx].op.eval (C.gates[idx].inputs.map fun i => (C.wires (oneEach a b)).getD i false) := by
  rw [wires_eq_runFold]
  have hlen : (oneEach a b).length = n + m := oneEach_length a b
  have h1 := runFold_getD_gate (fun w g => g.op.eval (g.inputs.map fun i => w.getD i false))
    (oneEach a b) C.gates idx hidx false
  rw [hlen] at h1
  rw [h1]
  congr 1
  refine List.map_congr_left fun i hi => ?_
  have hlt : i < n + m + idx := by
    have hrb := hRB idx hidx i
    rw [gateAt_eq_getElem C idx hidx] at hrb
    exact hrb hi
  have htake : C.gates = C.gates.take idx ++ C.gates.drop idx := (List.take_append_drop idx C.gates).symm
  conv_rhs => rw [htake, runFold_append]
  have hlt2 : i < (runFold (fun w g => g.op.eval (g.inputs.map fun i => w.getD i false))
      (oneEach a b) (C.gates.take idx)).length := by
    rw [runFold_length, hlen, List.length_take, min_eq_left (le_of_lt hidx)]
    exact hlt
  exact (runFold_getD_prefix _ _ (C.gates.drop idx) i false hlt2).symm

private theorem depths_getD_gate {n m : ℕ} (C : Circuit) (hRB : ReadsBack (n + m) C)
    (idx : ℕ) (hidx : idx < C.gates.length) :
    (depths (n + m) C).getD (n + m + idx) 0 =
      (C.gates[idx].inputs.map fun i => (depths (n + m) C).getD i 0).foldr max 0 +
        (nonlinear C.gates[idx]).toNat := by
  rw [depths_eq_runFold]
  have hlen : (List.replicate (n + m) 0).length = n + m := List.length_replicate
  have h1 := runFold_getD_gate (fun ds g =>
      (g.inputs.map fun a => ds.getD a 0).foldr max 0 + (nonlinear g).toNat)
    (List.replicate (n + m) 0) C.gates idx hidx 0
  rw [hlen] at h1
  rw [h1]
  congr 2
  refine List.map_congr_left fun i hi => ?_
  have hlt : i < n + m + idx := by
    have hrb := hRB idx hidx i
    rw [gateAt_eq_getElem C idx hidx] at hrb
    exact hrb hi
  have htake : C.gates = C.gates.take idx ++ C.gates.drop idx := (List.take_append_drop idx C.gates).symm
  conv_rhs => rw [htake, runFold_append]
  have hlt2 : i < (runFold (fun ds g =>
      (g.inputs.map fun a => ds.getD a 0).foldr max 0 + (nonlinear g).toNat)
      (List.replicate (n + m) 0) (C.gates.take idx)).length := by
    rw [runFold_length, hlen, List.length_take, min_eq_left (le_of_lt hidx)]
    exact hlt
  exact (runFold_getD_prefix _ _ (C.gates.drop idx) i 0 hlt2).symm

private theorem depths_getD_input (width : ℕ) (C : Circuit) (w : ℕ) (hw : w < width) :
    (depths width C).getD w 0 = 0 := by
  rw [depths_eq_runFold, runFold_getD_prefix _ _ _ w 0 (by simp [hw])]
  simp [List.getD_eq_getElem?_getD, hw]

private theorem depths_getD_oob (width : ℕ) (C : Circuit) (w : ℕ) (hw : width + C.gates.length ≤ w) :
    (depths width C).getD w 0 = 0 := by
  rw [depths_eq_runFold, getD_of_ge _ w 0]
  rw [runFold_length, List.length_replicate]
  exact hw

private theorem matrix_rank_zero {n m : ℕ} :
    (0 : Matrix (Fin n) (Fin m) (ZMod 2)).rank = 0 := by
  simp [Matrix.rank]

private theorem matrix_rank_add_le {n m : ℕ} (A B : Matrix (Fin n) (Fin m) (ZMod 2)) :
    (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  have hle : LinearMap.range (A + B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro y ⟨x, rfl⟩
    have hsum : (A + B).mulVecLin x = A.mulVecLin x + B.mulVecLin x := by simp
    rw [hsum]
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)
  have hmono : Module.finrank (ZMod 2) (LinearMap.range (A + B).mulVecLin) ≤
      Module.finrank (ZMod 2) ↥(LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin) :=
    Submodule.finrank_mono hle
  omega

private theorem matrix_rank_sum_le {ι : Type} [DecidableEq ι] {n m : ℕ}
    (S : Finset ι) (f : ι → Matrix (Fin n) (Fin m) (ZMod 2)) :
    (∑ i ∈ S, f i).rank ≤ ∑ i ∈ S, (f i).rank := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (matrix_rank_add_le _ _) (Nat.add_le_add_left ih _)

private theorem matrix_rank_decomp {n m : ℕ} (B : Matrix (Fin n) (Fin m) (ZMod 2)) :
    ∃ (a : Fin B.rank → Fin n → ZMod 2) (b : Fin B.rank → Fin m → ZMod 2),
      B = ∑ k : Fin B.rank, Matrix.vecMulVec (a k) (b k) := by
  let bas := Module.finBasis (ZMod 2) (LinearMap.range B.mulVecLin)
  let a : Fin B.rank → Fin n → ZMod 2 := fun k => (bas k).1
  let b : Fin B.rank → Fin m → ZMod 2 := fun k j =>
    bas.repr ⟨B.mulVecLin (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩ k
  refine ⟨a, b, ?_⟩
  ext i j
  have hcol : B.mulVecLin (Pi.single j 1) = ∑ k : Fin B.rank, (b k j) • (a k) := by
    have h1 := bas.sum_repr ⟨B.mulVecLin (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩
    have h2 := congrArg Subtype.val h1
    rw [Submodule.coe_sum] at h2
    exact h2.symm
  have hi := congrFun hcol i
  have hlhs : B.mulVecLin (Pi.single j 1) i = B i j := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hlhs] at hi
  rw [hi, Matrix.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [Matrix.vecMulVec_apply, mul_comm]

private def anchor {n m : ℕ} (u : Fin n) (v : Fin m)
    (M : Matrix (Fin n) (Fin m) (ZMod 2)) : Matrix (Fin n) (Fin m) (ZMod 2) :=
  fun a b => M a b + M a v + M u b + M u v

private theorem anchor_zero {n m : ℕ} (u : Fin n) (v : Fin m) :
    anchor u v (0 : Matrix (Fin n) (Fin m) (ZMod 2)) = 0 := by
  ext a b; simp [anchor]

private theorem anchor_add {n m : ℕ} (u : Fin n) (v : Fin m)
    (A B : Matrix (Fin n) (Fin m) (ZMod 2)) :
    anchor u v (A + B) = anchor u v A + anchor u v B := by
  ext a b; simp only [anchor, Matrix.add_apply]; ring

private theorem anchor_smul {n m : ℕ} (u : Fin n) (v : Fin m) (c : ZMod 2)
    (A : Matrix (Fin n) (Fin m) (ZMod 2)) :
    anchor u v (c • A) = c • anchor u v A := by
  ext a b; simp only [anchor, Matrix.smul_apply, smul_eq_mul]; ring

private def IsSep {n m : ℕ} (M : Matrix (Fin n) (Fin m) (ZMod 2)) : Prop :=
  ∃ (α : Fin n → ZMod 2) (β : Fin m → ZMod 2), ∀ a b, M a b = α a + β b

private theorem anchor_of_isSep {n m : ℕ} (u : Fin n) (v : Fin m)
    {M : Matrix (Fin n) (Fin m) (ZMod 2)} (hM : IsSep M) :
    anchor u v M = 0 := by
  obtain ⟨α, β, h⟩ := hM
  ext a b
  simp only [anchor, h, Matrix.zero_apply]
  calc α a + β b + (α a + β v) + (α u + β b) + (α u + β v)
      = (α a + α a) + (α u + α u) + (β b + β b) + (β v + β v) := by ring
    _ = 0 := by simp [zmod2_add_self]

private theorem isSep_const {n m : ℕ} (c : ZMod 2) :
    IsSep (Matrix.of (fun (_ : Fin n) (_ : Fin m) => c)) :=
  ⟨fun _ => c, fun _ => 0, fun _ _ => by simp⟩

private theorem isSep_add {n m : ℕ} {A B : Matrix (Fin n) (Fin m) (ZMod 2)}
    (hA : IsSep A) (hB : IsSep B) : IsSep (A + B) := by
  obtain ⟨α1, β1, h1⟩ := hA
  obtain ⟨α2, β2, h2⟩ := hB
  refine ⟨fun a => α1 a + α2 a, fun b => β1 b + β2 b, fun a b => ?_⟩
  simp only [Matrix.add_apply, h1, h2]
  ring

private theorem isSep_smul {n m : ℕ} (c : ZMod 2) {A : Matrix (Fin n) (Fin m) (ZMod 2)}
    (hA : IsSep A) : IsSep (c • A) := by
  obtain ⟨α, β, h⟩ := hA
  refine ⟨fun a => c * α a, fun b => c * β b, fun a b => ?_⟩
  simp only [Matrix.smul_apply, smul_eq_mul, h]
  ring

private theorem anchor_vecMulVec_rank_le_one {n m : ℕ} (u : Fin n) (v : Fin m)
    (α : Fin n → ZMod 2) (β : Fin m → ZMod 2) :
    (anchor u v (Matrix.vecMulVec α β)).rank ≤ 1 := by
  have heq : anchor u v (Matrix.vecMulVec α β) =
      Matrix.vecMulVec (fun a => α a + α u) (fun b => β b + β v) := by
    ext a b
    simp only [anchor, Matrix.vecMulVec_apply]
    ring
  rw [heq]
  exact Matrix.rank_vecMulVec_le _ _

private theorem countP_eq_card_filter {α : Type} (p : α → Bool) (l : List α) :
    l.countP p = ((Finset.univ : Finset (Fin l.length)).filter (fun idx => p l[idx.val] = true)).card := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.countP_cons, ih, Finset.card_filter, Finset.card_filter]
    have hs : ∑ idx : Fin (xs.length + 1), (if p (x :: xs)[idx.val] = true then 1 else 0) =
        (if p x = true then 1 else 0) + ∑ idx : Fin xs.length, (if p xs[idx.val] = true then 1 else 0) :=
      Fin.sum_univ_succ (fun idx : Fin (xs.length + 1) => if p (x :: xs)[idx.val] = true then 1 else 0)
    change (∑ idx : Fin xs.length, if p xs[idx.val] = true then 1 else 0) +
        (if p x = true then 1 else 0) =
      ∑ idx : Fin (xs.length + 1), if p (x :: xs)[idx.val] = true then 1 else 0
    rw [hs, Nat.add_comm]

private theorem forward_aux {n m q : ℕ} (G : Fin q → Fin n → Fin m → Bool)
    (u : Fin n) (v : Fin m) (t : ℕ)
    (C : Circuit) (tap : Fin q → ℕ)
    (hRB : ReadsBack (n + m) C)
    (hfan : ∀ g ∈ C.gates, g.inputs.length ≤ 2)
    (hcnt : C.gates.countP nonlinear ≤ t)
    (htap : ∀ j : Fin q, (depths (n + m) C).getD (tap j) 0 ≤ 1 ∧ Represents (G j) ⟨C.gates, tap j⟩) :
    let F := ZMod 2
    let Mask := Fin q → F
    let Mat := Matrix (Fin n) (Fin m) F
    let entry := fun j a b => if G j a b then (1 : F) else 0
    let anchored : Fin q → Mat := fun j a b =>
      entry j a b + entry j a v + entry j u b + entry j u v
    ∃ blocks : Mask → Mat,
      (∀ j : Fin q, anchored j = ∑ h : Mask, (h j) • blocks h) ∧
      (∑ h : Mask, ((blocks h).rank + 1) / 2) ≤ t := by
  intro F Mask Mat entry anchored
  let N := C.gates.length
  let val : ℕ → Mat := fun w a b => b2z ((C.wires (oneEach a b)).getD w false)
  let dep : ℕ → ℕ := fun w => (depths (n + m) C).getD w 0
  have hval_in_left : ∀ w < n, IsSep (val w) := by
    intro w hw
    refine ⟨fun a => b2z (decide ((⟨w, hw⟩ : Fin n) = a)), fun _ => 0, fun a b => ?_⟩
    simp only [val, wires_eq_runFold]
    rw [runFold_getD_prefix _ _ _ w false (by rw [oneEach_length]; omega),
      oneEach_getD_left a b w hw, add_zero]
  have hval_in_right : ∀ w, n ≤ w → w < n + m → IsSep (val w) := by
    intro w hlo hhi
    refine ⟨fun _ => 0, fun b => b2z (decide ((⟨w - n, by omega⟩ : Fin m) = b)), fun a b => ?_⟩
    simp only [val, wires_eq_runFold]
    rw [runFold_getD_prefix _ _ _ w false (by rw [oneEach_length]; omega),
      oneEach_getD_right a b w hlo hhi, zero_add]
  have hval_oob : ∀ w, n + m + N ≤ w → val w = 0 := by
    intro w hw
    ext a b
    simp only [val, wires_eq_runFold]
    rw [getD_of_ge _ w false (by rw [runFold_length, oneEach_length]; exact hw)]
    rfl
  have hdep0_sep : ∀ w : ℕ, dep w = 0 → IsSep (val w) := by
    intro w
    induction w using Nat.strongRecOn with
    | ind w ih =>
      intro hdep0
      by_cases hlt1 : w < n
      · exact hval_in_left w hlt1
      · by_cases hlt2 : w < n + m
        · exact hval_in_right w (by omega) hlt2
        · by_cases hlt3 : w < n + m + N
          · let idx := w - (n + m)
            have hidx : idx < C.gates.length := by omega
            have hw_eq : w = n + m + idx := by omega
            set g := C.gates[idx]
            have hdep_g : dep w = (g.inputs.map dep).foldr max 0 + (nonlinear g).toNat := by
              rw [hw_eq]
              exact depths_getD_gate C hRB idx hidx
            rw [hdep0] at hdep_g
            have hnl0 : (nonlinear g).toNat = 0 := by omega
            have hnl_false : nonlinear g = false := by
              cases h : nonlinear g
              · rfl
              · simp [h] at hnl0
            have hmax0 : (g.inputs.map dep).foldr max 0 = 0 := by omega
            have hin_dep0 : ∀ i ∈ g.inputs, dep i = 0 := by
              intro i hi
              have hle : dep i ≤ 0 := by
                rw [← hmax0]
                exact mem_le_foldr_max (List.mem_map_of_mem hi)
              exact Nat.eq_zero_of_le_zero hle
            have hin_lt : ∀ i ∈ g.inputs, i < w := by
              intro i hi
              have hrb := hRB idx hidx i
              rw [gateAt_eq_getElem C idx hidx] at hrb
              have := hrb hi
              omega
            have hglen : g.inputs.length ≤ 2 := hfan g (List.getElem_mem hidx)
            have hval_g : ∀ a b, val w a b =
                b2z (g.op.eval (g.inputs.map fun i => (C.wires (oneEach a b)).getD i false)) := by
              intro a b
              simp only [val]
              rw [hw_eq, wires_getD_gate C hRB a b idx hidx]
            rcases hlist : g.inputs with _ | ⟨i1, _ | ⟨i2, rest⟩⟩
            · refine ⟨fun _ => b2z (g.op.eval []), fun _ => 0, fun a b => ?_⟩
              rw [hval_g a b, hlist]; simp
            · obtain ⟨c0, c1, haff⟩ := gate_eval_one_affine g.op
              have hi1_sep : IsSep (val i1) :=
                ih i1 (hin_lt i1 (by simp [hlist])) (hin_dep0 i1 (by simp [hlist]))
              have hcomb : val w = Matrix.of (fun (_ : Fin n) (_ : Fin m) => c0) + c1 • val i1 := by
                ext a b
                rw [hval_g a b, hlist]
                exact haff ((C.wires (oneEach a b)).getD i1 false)
              rw [hcomb]
              exact isSep_add (isSep_const c0) (isSep_smul c1 hi1_sep)
            · have hrest : rest = [] := by
                rw [hlist] at hglen
                cases rest with
                | nil => rfl
                | cons _ _ => simp at hglen
              subst hrest
              obtain ⟨c0, c1, c2, hpoly⟩ := gate_eval_two_poly g.op
              have hxor_false : xor (xor (g.op.eval [false, false]) (g.op.eval [false, true]))
                  (xor (g.op.eval [true, false]) (g.op.eval [true, true])) = false := by
                unfold nonlinear at hnl_false
                rw [hlist] at hnl_false
                simpa using hnl_false
              have hi1_sep : IsSep (val i1) :=
                ih i1 (hin_lt i1 (by simp [hlist])) (hin_dep0 i1 (by simp [hlist]))
              have hi2_sep : IsSep (val i2) :=
                ih i2 (hin_lt i2 (by simp [hlist])) (hin_dep0 i2 (by simp [hlist]))
              have hcomb : val w = Matrix.of (fun (_ : Fin n) (_ : Fin m) => c0) + c1 • val i1 + c2 • val i2 := by
                ext a b
                rw [hval_g a b, hlist]
                have hp := hpoly ((C.wires (oneEach a b)).getD i1 false)
                  ((C.wires (oneEach a b)).getD i2 false)
                rw [hxor_false] at hp
                simp only [b2z, Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero] at hp
                exact hp
              rw [hcomb]
              exact isSep_add (isSep_add (isSep_const c0) (isSep_smul c1 hi1_sep)) (isSep_smul c2 hi2_sep)
          · rw [hval_oob w (by omega)]
            exact isSep_const 0
  let NL1 : Finset (Fin N) :=
    Finset.univ.filter (fun idx => nonlinear C.gates[idx.val] = true ∧ dep (n + m + idx.val) = 1)
  have hNL1_le : NL1.card ≤ t := by
    have hsub : NL1 ⊆ Finset.univ.filter (fun idx : Fin N => nonlinear C.gates[idx.val] = true) := by
      intro idx hidx
      simp only [NL1, Finset.mem_filter, Finset.mem_univ, true_and] at hidx ⊢
      exact hidx.1
    calc NL1.card
        ≤ (Finset.univ.filter (fun idx : Fin N => nonlinear C.gates[idx.val] = true)).card :=
          Finset.card_le_card hsub
      _ = C.gates.countP nonlinear := (countP_eq_card_filter nonlinear C.gates).symm
      _ ≤ t := hcnt
  let Mgate : Fin N → Mat := fun idx => anchor u v (val (n + m + idx.val))
  have hMgate_rank : ∀ idx ∈ NL1, (Mgate idx).rank ≤ 2 := by
    intro idx hidx
    simp only [NL1, Finset.mem_filter, Finset.mem_univ, true_and] at hidx
    obtain ⟨hnl, hdep1⟩ := hidx
    set g := C.gates[idx.val]
    have hlen2 : g.inputs.length = 2 := by
      unfold nonlinear at hnl
      simp only [Bool.and_eq_true, beq_iff_eq] at hnl
      exact hnl.1
    have hxor_true : xor (xor (g.op.eval [false, false]) (g.op.eval [false, true]))
        (xor (g.op.eval [true, false]) (g.op.eval [true, true])) = true := by
      unfold nonlinear at hnl
      simp only [Bool.and_eq_true, beq_iff_eq] at hnl
      exact hnl.2
    rcases hlist : g.inputs with _ | ⟨i1, _ | ⟨i2, _ | ⟨_, _⟩⟩⟩
    · simp [hlist] at hlen2
    · simp [hlist] at hlen2
    · have hdep_g : dep (n + m + idx.val) = (g.inputs.map dep).foldr max 0 + (nonlinear g).toNat :=
        depths_getD_gate C hRB idx.val idx.isLt
      rw [hdep1, hnl, hlist] at hdep_g
      simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Bool.toNat_true] at hdep_g
      have hdi1 : dep i1 = 0 := by omega
      have hdi2 : dep i2 = 0 := by omega
      obtain ⟨α1, β1, h1⟩ := hdep0_sep i1 hdi1
      obtain ⟨α2, β2, h2⟩ := hdep0_sep i2 hdi2
      obtain ⟨c0, c1, c2, hpoly⟩ := gate_eval_two_poly g.op
      have hdecomp : Mgate idx =
          anchor u v (Matrix.vecMulVec α1 β2) + anchor u v (Matrix.vecMulVec α2 β1) := by
        have hsep_part : IsSep (Matrix.of fun (a : Fin n) (b : Fin m) =>
            c0 + c1 * (α1 a + β1 b) + c2 * (α2 a + β2 b) + (α1 a * α2 a + β1 b * β2 b)) := by
          refine ⟨fun a => c0 + c1 * α1 a + c2 * α2 a + α1 a * α2 a,
            fun b => c1 * β1 b + c2 * β2 b + β1 b * β2 b, fun a b => ?_⟩
          simp only [Matrix.of_apply]
          ring
        have hval_eq : val (n + m + idx.val) =
            (Matrix.vecMulVec α1 β2 + Matrix.vecMulVec α2 β1) +
            (Matrix.of fun (a : Fin n) (b : Fin m) =>
              c0 + c1 * (α1 a + β1 b) + c2 * (α2 a + β2 b) + (α1 a * α2 a + β1 b * β2 b)) := by
          ext a b
          have hw := wires_getD_gate C hRB a b idx.val idx.isLt
          have hp := hpoly ((C.wires (oneEach a b)).getD i1 false)
            ((C.wires (oneEach a b)).getD i2 false)
          rw [hxor_true] at hp
          have hv1 : b2z ((C.wires (oneEach a b)).getD i1 false) = α1 a + β1 b := h1 a b
          have hv2 : b2z ((C.wires (oneEach a b)).getD i2 false) = α2 a + β2 b := h2 a b
          change b2z ((C.wires (oneEach a b)).getD (n + m + idx.val) false) = _
          rw [hw, show C.gates[idx.val] = g from rfl, hlist]
          simp only [List.map_cons, List.map_nil]
          rw [hp, hv1, hv2]
          simp only [b2z, ↓reduceIte, one_mul, Matrix.add_apply, Matrix.vecMulVec_apply, Matrix.of_apply]
          ring
        change anchor u v (val (n + m + idx.val)) = _
        rw [hval_eq, anchor_add, anchor_add, anchor_of_isSep u v hsep_part, add_zero]
      rw [hdecomp]
      calc (anchor u v (Matrix.vecMulVec α1 β2) + anchor u v (Matrix.vecMulVec α2 β1)).rank
          ≤ (anchor u v (Matrix.vecMulVec α1 β2)).rank + (anchor u v (Matrix.vecMulVec α2 β1)).rank :=
            matrix_rank_add_le _ _
        _ ≤ 1 + 1 := Nat.add_le_add (anchor_vecMulVec_rank_le_one u v α1 β2)
            (anchor_vecMulVec_rank_le_one u v α2 β1)
        _ = 2 := rfl
    · simp [hlist] at hlen2
  have hdep1_span : ∀ w : ℕ, dep w ≤ 1 →
      ∃ coeff : Fin N → F, anchor u v (val w) = ∑ idx ∈ NL1, coeff idx • Mgate idx := by
    intro w
    induction w using Nat.strongRecOn with
    | ind w ih =>
      intro hdw
      by_cases h0 : dep w = 0
      · refine ⟨0, ?_⟩
        rw [anchor_of_isSep u v (hdep0_sep w h0)]
        simp
      · have hdw1 : dep w = 1 := by omega
        have hge : n + m ≤ w := by
          by_contra hlt
          have := depths_getD_input (n + m) C w (by omega)
          exact h0 this
        have hlt : w < n + m + N := by
          by_contra hge2
          have := depths_getD_oob (n + m) C w (by omega)
          exact h0 this
        let idx : Fin N := ⟨w - (n + m), by omega⟩
        have hw_eq : w = n + m + idx.val := by simp [idx]; omega
        set g := C.gates[idx.val]
        by_cases hnl : nonlinear g = true
        · have hmem : idx ∈ NL1 := by
            simp only [NL1, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hnl, by rw [← hw_eq]; exact hdw1⟩
          refine ⟨fun k => if k = idx then 1 else 0, ?_⟩
          rw [Finset.sum_eq_single idx]
          · simp [Mgate, hw_eq]
          · intro k _ hne; simp [hne]
          · intro hnot; exact False.elim (hnot hmem)
        · have hnl_false : nonlinear g = false := Bool.eq_false_iff.2 hnl
          have hdep_g : dep w = (g.inputs.map dep).foldr max 0 + (nonlinear g).toNat := by
            rw [hw_eq]; exact depths_getD_gate C hRB idx.val idx.isLt
          have hin_le1 : ∀ i ∈ g.inputs, dep i ≤ 1 := by
            intro i hi
            have hle := mem_le_foldr_max (List.mem_map_of_mem (f := dep) hi)
            omega
          have hin_lt : ∀ i ∈ g.inputs, i < w := by
            intro i hi
            have hrb := hRB idx.val idx.isLt i
            rw [gateAt_eq_getElem C idx.val idx.isLt] at hrb
            have := hrb hi
            omega
          have hglen : g.inputs.length ≤ 2 := hfan g (List.getElem_mem idx.isLt)
          have hval_g : ∀ a b, val w a b =
              b2z (g.op.eval (g.inputs.map fun i => (C.wires (oneEach a b)).getD i false)) := by
            intro a b
            simp only [val]
            rw [hw_eq, wires_getD_gate C hRB a b idx.val idx.isLt]
          rcases hlist : g.inputs with _ | ⟨i1, _ | ⟨i2, rest⟩⟩
          · refine ⟨0, ?_⟩
            have hsep : IsSep (val w) := ⟨fun _ => b2z (g.op.eval []), fun _ => 0, fun a b => by
              rw [hval_g a b, hlist]; simp⟩
            rw [anchor_of_isSep u v hsep]; simp
          · obtain ⟨c0, c1, haff⟩ := gate_eval_one_affine g.op
            obtain ⟨cf1, hcf1⟩ := ih i1 (hin_lt i1 (by simp [hlist])) (hin_le1 i1 (by simp [hlist]))
            refine ⟨fun k => c1 * cf1 k, ?_⟩
            have hcomb : val w = Matrix.of (fun (_ : Fin n) (_ : Fin m) => c0) + c1 • val i1 := by
              ext a b; rw [hval_g a b, hlist]
              exact haff ((C.wires (oneEach a b)).getD i1 false)
            rw [hcomb, anchor_add, anchor_of_isSep u v (isSep_const c0), zero_add,
              anchor_smul, hcf1, Finset.smul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [smul_smul]
          · have hrest : rest = [] := by
              rw [hlist] at hglen
              cases rest with
              | nil => rfl
              | cons _ _ => simp at hglen
            subst hrest
            obtain ⟨c0, c1, c2, hpoly⟩ := gate_eval_two_poly g.op
            have hxor_false : xor (xor (g.op.eval [false, false]) (g.op.eval [false, true]))
                (xor (g.op.eval [true, false]) (g.op.eval [true, true])) = false := by
              unfold nonlinear at hnl_false
              rw [hlist] at hnl_false
              simpa using hnl_false
            obtain ⟨cf1, hcf1⟩ := ih i1 (hin_lt i1 (by simp [hlist])) (hin_le1 i1 (by simp [hlist]))
            obtain ⟨cf2, hcf2⟩ := ih i2 (hin_lt i2 (by simp [hlist])) (hin_le1 i2 (by simp [hlist]))
            refine ⟨fun k => c1 * cf1 k + c2 * cf2 k, ?_⟩
            have hcomb : val w = Matrix.of (fun (_ : Fin n) (_ : Fin m) => c0) + c1 • val i1 + c2 • val i2 := by
              ext a b; rw [hval_g a b, hlist]
              have hp := hpoly ((C.wires (oneEach a b)).getD i1 false)
                ((C.wires (oneEach a b)).getD i2 false)
              rw [hxor_false] at hp
              simp only [b2z, Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero] at hp
              exact hp
            rw [hcomb, anchor_add, anchor_add, anchor_of_isSep u v (isSep_const c0), zero_add,
              anchor_smul, anchor_smul, hcf1, hcf2, Finset.smul_sum, Finset.smul_sum,
              ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [add_smul, smul_smul, smul_smul]
  have hrep_j : ∀ j : Fin q, ∃ coeff : Fin N → F,
      anchored j = ∑ idx ∈ NL1, coeff idx • Mgate idx := by
    intro j
    obtain ⟨hdep_j, hrepr_j⟩ := htap j
    obtain ⟨coeff, hcoeff⟩ := hdep1_span (tap j) hdep_j
    refine ⟨coeff, ?_⟩
    have hval_j : val (tap j) = entry j := by
      ext a b
      have hr := hrepr_j a b
      change (C.wires (oneEach a b)).getD (tap j) false = G j a b at hr
      simp only [val, entry, b2z, hr]
    change anchor u v (entry j) = _
    rw [← hval_j]
    exact hcoeff
  choose coeff hcoeff using hrep_j
  let maskOf : Fin N → Mask := fun idx j => coeff j idx
  let blocks : Mask → Mat := fun h => ∑ idx ∈ NL1.filter (fun idx => maskOf idx = h), Mgate idx
  refine ⟨blocks, ?_, ?_⟩
  · intro j
    rw [hcoeff j]
    have hpart : ∀ idx ∈ NL1, coeff j idx • Mgate idx = (maskOf idx j) • Mgate idx := fun _ _ => rfl
    calc ∑ idx ∈ NL1, coeff j idx • Mgate idx
        = ∑ h : Mask, ∑ idx ∈ NL1.filter (fun idx => maskOf idx = h), coeff j idx • Mgate idx := by
          rw [Finset.sum_fiberwise_of_maps_to (fun idx _ => Finset.mem_univ (maskOf idx))]
      _ = ∑ h : Mask, (h j) • blocks h := by
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun idx hidx => ?_
          have hm : maskOf idx = h := (Finset.mem_filter.1 hidx).2
          rw [← hm]
  · have hstep : ∀ h : Mask, ((blocks h).rank + 1) / 2 ≤
        (NL1.filter (fun idx => maskOf idx = h)).card := by
      intro h
      let Sh := NL1.filter (fun idx => maskOf idx = h)
      have hrank_le : (blocks h).rank ≤ 2 * Sh.card := by
        calc (blocks h).rank
            ≤ ∑ idx ∈ Sh, (Mgate idx).rank := matrix_rank_sum_le Sh Mgate
          _ ≤ ∑ _idx ∈ Sh, 2 := Finset.sum_le_sum fun idx hidx =>
              hMgate_rank idx (Finset.mem_filter.1 hidx).1
          _ = 2 * Sh.card := by simp [Nat.mul_comm]
      change ((blocks h).rank + 1) / 2 ≤ Sh.card
      omega
    calc ∑ h : Mask, ((blocks h).rank + 1) / 2
        ≤ ∑ h : Mask, (NL1.filter (fun idx => maskOf idx = h)).card :=
          Finset.sum_le_sum fun h _ => hstep h
      _ = NL1.card := by
          rw [← Finset.card_eq_sum_card_fiberwise (f := maskOf) (t := Finset.univ)
            (fun idx _ => Finset.mem_univ (maskOf idx))]
      _ ≤ t := hNL1_le

private def GoodCirc (n m : ℕ) (gs : List Gate) : Prop :=
  ReadsBack (n + m) ⟨gs, 0⟩ ∧ ∀ g ∈ gs, g.inputs.length ≤ 2

private def valOf {n m : ℕ} (gs : List Gate) (w : ℕ) (a : Fin n) (b : Fin m) : ZMod 2 :=
  b2z (((Circuit.mk gs 0).wires (oneEach a b)).getD w false)

private def depOf (n m : ℕ) (gs : List Gate) (w : ℕ) : ℕ :=
  (depths (n + m) ⟨gs, 0⟩).getD w 0

private theorem valOf_append_prefix {n m : ℕ} (gs1 gs2 : List Gate) (w : ℕ)
    (hw : w < n + m + gs1.length) (a : Fin n) (b : Fin m) :
    valOf (gs1 ++ gs2) w a b = valOf gs1 w a b := by
  simp only [valOf, wires_eq_runFold]
  rw [runFold_append]
  have hlen : w < (runFold (fun w g => g.op.eval (g.inputs.map fun i => w.getD i false))
      (oneEach a b) gs1).length := by
    rw [runFold_length, oneEach_length]; exact hw
  rw [runFold_getD_prefix _ _ gs2 w false hlen]

private theorem depOf_append_prefix (n m : ℕ) (gs1 gs2 : List Gate) (w : ℕ)
    (hw : w < n + m + gs1.length) :
    depOf n m (gs1 ++ gs2) w = depOf n m gs1 w := by
  simp only [depOf, depths_eq_runFold]
  rw [runFold_append]
  have hlen : w < (runFold (fun ds g =>
      (g.inputs.map fun a => ds.getD a 0).foldr max 0 + (nonlinear g).toNat)
      (List.replicate (n + m) 0) gs1).length := by
    rw [runFold_length, List.length_replicate]; exact hw
  rw [runFold_getD_prefix _ _ gs2 w 0 hlen]

private theorem goodCirc_append_gate {n m : ℕ} (gs : List Gate) (hgs : GoodCirc n m gs)
    (g : Gate) (hlen : g.inputs.length ≤ 2) (hin : ∀ i ∈ g.inputs, i < n + m + gs.length) :
    GoodCirc n m (gs ++ [g]) := by
  refine ⟨?_, ?_⟩
  · intro j hj i hi
    rw [gateAt_eq_getElem ⟨gs ++ [g], 0⟩ j hj] at hi
    simp only [List.length_append, List.length_singleton] at hj
    by_cases hlt : j < gs.length
    · rw [List.getElem_append_left hlt] at hi
      have hrb := hgs.1 j hlt i
      rw [gateAt_eq_getElem ⟨gs, 0⟩ j hlt] at hrb
      exact hrb hi
    · have hjeq : j = gs.length := by omega
      subst hjeq
      rw [List.getElem_append_right (le_refl _)] at hi
      simp only [Nat.sub_self, List.getElem_cons_zero] at hi
      exact hin i hi
  · intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h2
    · exact hgs.2 g' h1
    · simp only [List.mem_singleton] at h2
      rw [h2]; exact hlen

private theorem append_gate_eval {n m : ℕ} (gs : List Gate) (hgs : GoodCirc n m gs)
    (g : Gate) (hlen : g.inputs.length ≤ 2) (hin : ∀ i ∈ g.inputs, i < n + m + gs.length) :
    let gs' := gs ++ [g]
    let w := n + m + gs.length
    GoodCirc n m gs' ∧
    w < n + m + gs'.length ∧
    gs'.countP nonlinear = gs.countP nonlinear + (nonlinear g).toNat ∧
    depOf n m gs' w = (g.inputs.map (depOf n m gs)).foldr max 0 + (nonlinear g).toNat ∧
    ∀ (a : Fin n) (b : Fin m),
      valOf gs' w a b = b2z (g.op.eval (g.inputs.map fun i => ((Circuit.mk gs 0).wires (oneEach a b)).getD i false)) := by
  intro gs' w
  have hgood' : GoodCirc n m gs' := goodCirc_append_gate gs hgs g hlen hin
  have hidx : gs.length < gs'.length := by simp [gs']
  have hget : gs'[gs.length] = g := by simp [gs']
  refine ⟨hgood', by simp [w, gs'], ?_, ?_, ?_⟩
  · simp only [gs', List.countP_append, List.countP_cons, List.countP_nil]
    cases nonlinear g <;> simp
  · have hd := depths_getD_gate ⟨gs', 0⟩ hgood'.1 gs.length hidx
    change (depths (n + m) ⟨gs', 0⟩).getD (n + m + gs.length) 0 = _
    rw [hd, hget]
    congr 2
    refine List.map_congr_left fun i hi => ?_
    exact depOf_append_prefix n m gs [g] i (hin i hi)
  · intro a b
    have hw := wires_getD_gate ⟨gs', 0⟩ hgood'.1 a b gs.length hidx
    change b2z (((Circuit.mk gs' 0).wires (oneEach a b)).getD w false) = _
    rw [hw, hget]
    congr 2
    refine List.map_congr_left fun i hi => ?_
    have hpre := valOf_append_prefix gs [g] i (hin i hi) a b
    exact b2z_inj hpre

private theorem buildConst0 {n m : ℕ} (gs : List Gate) (hgs : GoodCirc n m gs) :
    ∃ (extra : List Gate) (w : ℕ),
      let gs' := gs ++ extra
      GoodCirc n m gs' ∧ w < n + m + gs'.length ∧
      gs'.countP nonlinear = gs.countP nonlinear ∧
      depOf n m gs' w = 0 ∧
      ∀ (a : Fin n) (b : Fin m), valOf gs' w a b = 0 := by
  let g : Gate := ⟨GateOp.or, []⟩
  have hnl : nonlinear g = false := by decide
  obtain ⟨hgood', hwlt, hcnt, hdep, hval⟩ := append_gate_eval gs hgs g (by decide) (by simp [g])
  refine ⟨[g], n + m + gs.length, hgood', hwlt, ?_, ?_, ?_⟩
  · rw [hcnt, hnl]; simp
  · rw [hdep, hnl]; simp [g]
  · intro a b; rw [hval a b]; rfl

private theorem buildXor {n m : ℕ} (gs : List Gate) (hgs : GoodCirc n m gs)
    (x y : ℕ) (hx : x < n + m + gs.length) (hy : y < n + m + gs.length) :
    ∃ (extra : List Gate) (w : ℕ),
      let gs' := gs ++ extra
      GoodCirc n m gs' ∧ w < n + m + gs'.length ∧
      gs'.countP nonlinear = gs.countP nonlinear ∧
      depOf n m gs' w = max (depOf n m gs x) (depOf n m gs y) ∧
      ∀ (a : Fin n) (b : Fin m), valOf gs' w a b = valOf gs x a b + valOf gs y a b := by
  let g1 : Gate := ⟨GateOp.mod 2, [x, y]⟩
  have hnl1 : nonlinear g1 = false := rfl
  obtain ⟨hgood1, hw1lt, hcnt1, hdep1, hval1⟩ := append_gate_eval gs hgs g1 (by simp [g1]) (by
    intro i hi; simp only [g1, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> assumption)
  set gs1 := gs ++ [g1]
  set w1 := n + m + gs.length
  let g2 : Gate := ⟨GateOp.not, [w1]⟩
  have hnl2 : nonlinear g2 = false := rfl
  obtain ⟨hgood2, hw2lt, hcnt2, hdep2, hval2⟩ := append_gate_eval gs1 hgood1 g2 (by simp [g2]) (by
    intro i hi; simp only [g2, List.mem_cons, List.not_mem_nil, or_false] at hi
    rw [hi]; exact hw1lt)
  refine ⟨[g1, g2], n + m + gs1.length, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [gs1, List.append_assoc] using hgood2
  · simp [gs1]
  · have hEq : gs ++ [g1, g2] = gs1 ++ [g2] := by simp [gs1, List.append_assoc]
    rw [hEq, hcnt2, hcnt1, hnl1, hnl2]; simp
  · have hEq : gs ++ [g1, g2] = gs1 ++ [g2] := by simp [gs1, List.append_assoc]
    rw [hEq, hdep2, hnl2]
    simp only [g2, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Bool.toNat_false,
      Nat.max_zero, add_zero]
    rw [hdep1, hnl1]
    simp [g1]
  · intro a b
    have hEq : gs ++ [g1, g2] = gs1 ++ [g2] := by simp [gs1, List.append_assoc]
    rw [hEq, hval2 a b]
    have hv1 := hval1 a b
    have hbit1 : ((Circuit.mk gs1 0).wires (oneEach a b)).getD w1 false =
        g1.op.eval [((Circuit.mk gs 0).wires (oneEach a b)).getD x false,
                    ((Circuit.mk gs 0).wires (oneEach a b)).getD y false] :=
      b2z_inj hv1
    simp only [g1, g2, List.map_cons, List.map_nil, hbit1, valOf]
    generalize ((Circuit.mk gs 0).wires (oneEach a b)).getD x false = bx
    generalize ((Circuit.mk gs 0).wires (oneEach a b)).getD y false = by_
    cases bx <;> cases by_ <;> decide

private theorem buildAnd {n m : ℕ} (gs : List Gate) (hgs : GoodCirc n m gs)
    (x y : ℕ) (hx : x < n + m + gs.length) (hy : y < n + m + gs.length) :
    ∃ (extra : List Gate) (w : ℕ),
      let gs' := gs ++ extra
      GoodCirc n m gs' ∧ w < n + m + gs'.length ∧
      gs'.countP nonlinear = gs.countP nonlinear + 1 ∧
      depOf n m gs' w = max (depOf n m gs x) (depOf n m gs y) + 1 ∧
      ∀ (a : Fin n) (b : Fin m), valOf gs' w a b = valOf gs x a b * valOf gs y a b := by
  let g : Gate := ⟨GateOp.and, [x, y]⟩
  have hnl : nonlinear g = true := rfl
  obtain ⟨hgood', hwlt, hcnt, hdep, hval⟩ := append_gate_eval gs hgs g (by simp [g]) (by
    intro i hi; simp only [g, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> assumption)
  refine ⟨[g], n + m + gs.length, hgood', hwlt, ?_, ?_, ?_⟩
  · rw [hcnt, hnl]; simp
  · rw [hdep, hnl]; simp [g]
  · intro a b
    rw [hval a b]
    simp only [g, List.map_cons, List.map_nil, valOf]
    generalize ((Circuit.mk gs 0).wires (oneEach a b)).getD x false = bx
    generalize ((Circuit.mk gs 0).wires (oneEach a b)).getD y false = by_
    cases bx <;> cases by_ <;> decide

private theorem buildXorList {n m : ℕ} (ws : List ℕ) (dmax : ℕ) :
    ∀ (gs : List Gate), GoodCirc n m gs →
      (∀ i ∈ ws, i < n + m + gs.length ∧ depOf n m gs i ≤ dmax) →
      ∃ (extra : List Gate) (w : ℕ),
        let gs' := gs ++ extra
        GoodCirc n m gs' ∧ w < n + m + gs'.length ∧
        gs'.countP nonlinear = gs.countP nonlinear ∧
        depOf n m gs' w ≤ dmax ∧
        ∀ (a : Fin n) (b : Fin m), valOf gs' w a b = (ws.map (fun i => valOf gs i a b)).sum := by
  induction ws with
  | nil =>
    intro gs hgs _
    obtain ⟨extra, w, hgood', hwlt, hcnt, hdep, hval⟩ := buildConst0 gs hgs
    exact ⟨extra, w, hgood', hwlt, hcnt, by omega, fun a b => by simpa using hval a b⟩
  | cons x rest ih =>
    intro gs hgs hws
    obtain ⟨hx_lt, hx_dep⟩ := hws x (by simp)
    obtain ⟨extra1, w1, hgood1, hw1lt, hcnt1, hdep1, hval1⟩ :=
      ih gs hgs (fun i hi => hws i (by simp [hi]))
    set gs1 := gs ++ extra1
    have hx_lt1 : x < n + m + gs1.length := by
      simp only [gs1, List.length_append]; omega
    obtain ⟨extra2, w2, hgood2, hw2lt, hcnt2, hdep2, hval2⟩ :=
      buildXor gs1 hgood1 x w1 hx_lt1 hw1lt
    refine ⟨extra1 ++ extra2, w2, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [gs1, List.append_assoc] using hgood2
    · simpa [gs1, List.append_assoc] using hw2lt
    · rw [← List.append_assoc, hcnt2, hcnt1]
    · rw [← List.append_assoc, hdep2, depOf_append_prefix n m gs extra1 x hx_lt]
      exact max_le hx_dep hdep1
    · intro a b
      rw [← List.append_assoc, hval2 a b, valOf_append_prefix gs extra1 x hx_lt a b, hval1 a b]
      rfl

private theorem buildSep {n m : ℕ} (gs : List Gate) (hgs : GoodCirc n m gs)
    (α : Fin n → ZMod 2) (β : Fin m → ZMod 2) :
    ∃ (extra : List Gate) (w : ℕ),
      let gs' := gs ++ extra
      GoodCirc n m gs' ∧ w < n + m + gs'.length ∧
      gs'.countP nonlinear = gs.countP nonlinear ∧
      depOf n m gs' w = 0 ∧
      ∀ (a : Fin n) (b : Fin m), valOf gs' w a b = α a + β b := by
  let wsL : List ℕ := ((List.finRange n).filter (fun i => decide (α i = 1))).map Fin.val
  let wsR : List ℕ := ((List.finRange m).filter (fun j => decide (β j = 1))).map (fun j => n + j.val)
  let ws : List ℕ := wsL ++ wsR
  have hws : ∀ i ∈ ws, i < n + m + gs.length ∧ depOf n m gs i ≤ 0 := by
    intro i hi
    rcases List.mem_append.1 hi with hL | hR
    · obtain ⟨k, _, rfl⟩ := List.mem_map.1 hL
      exact ⟨by omega, by rw [depOf, depths_getD_input (n + m) ⟨gs, 0⟩ k.val (by omega)]⟩
    · obtain ⟨k, _, rfl⟩ := List.mem_map.1 hR
      exact ⟨by omega, by rw [depOf, depths_getD_input (n + m) ⟨gs, 0⟩ (n + k.val) (by omega)]⟩
  obtain ⟨extra, w, hgood', hwlt, hcnt, hdep, hval⟩ := buildXorList ws 0 gs hgs hws
  refine ⟨extra, w, hgood', hwlt, hcnt, Nat.eq_zero_of_le_zero hdep, fun a b => ?_⟩
  rw [hval a b]
  simp only [ws, List.map_append, List.sum_append]
  have hLsum : (wsL.map (fun i => valOf gs i a b)).sum = α a := by
    have hmap : wsL.map (fun i => valOf gs i a b) =
        ((List.finRange n).filter (fun i => decide (α i = 1))).map
          (fun i => b2z (decide (i = a))) := by
      simp only [wsL, List.map_map]
      refine List.map_congr_left fun i _ => ?_
      simp only [Function.comp_apply, valOf, wires_eq_runFold]
      rw [runFold_getD_prefix _ _ _ i.val false (by rw [oneEach_length]; omega),
        oneEach_getD_left a b i.val i.isLt]
    rw [hmap]
    have hnodup : ((List.finRange n).filter (fun i => decide (α i = 1))).Nodup :=
      (List.nodup_finRange n).filter _
    have hsum_fin : (((List.finRange n).filter (fun i => decide (α i = 1))).map
        (fun i => b2z (decide (i = a)))).sum =
        ∑ i ∈ ((List.finRange n).filter (fun i => decide (α i = 1))).toFinset,
          b2z (decide (i = a)) := by
      rw [← List.sum_toFinset _ hnodup]
    rw [hsum_fin]
    by_cases ha : α a = 1
    · have hmem : a ∈ ((List.finRange n).filter (fun i => decide (α i = 1))).toFinset := by
        simp [ha]
      rw [Finset.sum_eq_single a]
      · simp [b2z, ha]
      · intro i _ hne; simp [b2z, hne]
      · intro hnot; exact False.elim (hnot hmem)
    · have ha0 : α a = 0 := by rcases zmod2_cases (α a) with h | h; exact h; exact False.elim (ha h)
      have hnot : a ∉ ((List.finRange n).filter (fun i => decide (α i = 1))).toFinset := by
        simp [ha]
      rw [Finset.sum_eq_zero]
      · exact ha0.symm
      · intro i hi
        have hne : i ≠ a := fun heq => hnot (heq ▸ hi)
        simp [b2z, hne]
  have hRsum : (wsR.map (fun i => valOf gs i a b)).sum = β b := by
    have hmap : wsR.map (fun i => valOf gs i a b) =
        ((List.finRange m).filter (fun j => decide (β j = 1))).map
          (fun j => b2z (decide (j = b))) := by
      simp only [wsR, List.map_map]
      refine List.map_congr_left fun j _ => ?_
      simp only [Function.comp_apply, valOf, wires_eq_runFold]
      rw [runFold_getD_prefix _ _ _ (n + j.val) false (by rw [oneEach_length]; omega),
        oneEach_getD_right a b (n + j.val) (by omega) (by omega)]
      have hfin : (⟨n + j.val - n, by omega⟩ : Fin m) = j := Fin.ext (Nat.add_sub_cancel_left n j.val)
      rw [hfin]
    rw [hmap]
    have hnodup : ((List.finRange m).filter (fun j => decide (β j = 1))).Nodup :=
      (List.nodup_finRange m).filter _
    have hsum_fin : (((List.finRange m).filter (fun j => decide (β j = 1))).map
        (fun j => b2z (decide (j = b)))).sum =
        ∑ j ∈ ((List.finRange m).filter (fun j => decide (β j = 1))).toFinset,
          b2z (decide (j = b)) := by
      rw [← List.sum_toFinset _ hnodup]
    rw [hsum_fin]
    by_cases hb : β b = 1
    · have hmem : b ∈ ((List.finRange m).filter (fun j => decide (β j = 1))).toFinset := by
        simp [hb]
      rw [Finset.sum_eq_single b]
      · simp [b2z, hb]
      · intro j _ hne; simp [b2z, hne]
      · intro hnot; exact False.elim (hnot hmem)
    · have hb0 : β b = 0 := by rcases zmod2_cases (β b) with h | h; exact h; exact False.elim (hb h)
      have hnot : b ∉ ((List.finRange m).filter (fun j => decide (β j = 1))).toFinset := by
        simp [hb]
      rw [Finset.sum_eq_zero]
      · exact hb0.symm
      · intro j hj
        have hne : j ≠ b := fun heq => hnot (heq ▸ hj)
        simp [b2z, hne]
  rw [hLsum, hRsum]

private abbrev PairItem (n m q : ℕ) : Type :=
  (Fin q → ZMod 2) × (Fin n → ZMod 2) × (Fin m → ZMod 2) × (Fin n → ZMod 2) × (Fin m → ZMod 2)

private def PairItem.mask {n m q : ℕ} (p : PairItem n m q) : Fin q → ZMod 2 := p.1
private def PairItem.a1 {n m q : ℕ} (p : PairItem n m q) : Fin n → ZMod 2 := p.2.1
private def PairItem.b1 {n m q : ℕ} (p : PairItem n m q) : Fin m → ZMod 2 := p.2.2.1
private def PairItem.a2 {n m q : ℕ} (p : PairItem n m q) : Fin n → ZMod 2 := p.2.2.2.1
private def PairItem.b2 {n m q : ℕ} (p : PairItem n m q) : Fin m → ZMod 2 := p.2.2.2.2

private theorem buildPairs {n m q : ℕ} (ps : List (PairItem n m q)) :
    ∀ (gs : List Gate), GoodCirc n m gs →
      ∃ (extra : List Gate) (ws : List (PairItem n m q × ℕ)),
        let gs' := gs ++ extra
        GoodCirc n m gs' ∧
        gs'.countP nonlinear = gs.countP nonlinear + ps.length ∧
        ws.map Prod.fst = ps ∧
        ∀ pw ∈ ws, pw.2 < n + m + gs'.length ∧ depOf n m gs' pw.2 = 1 ∧
          ∀ (a : Fin n) (b : Fin m),
            valOf gs' pw.2 a b = (pw.1.a1 a + pw.1.b2 b) * (pw.1.a2 a + pw.1.b1 b) := by
  induction ps with
  | nil =>
    intro gs hgs
    exact ⟨[], [], by simpa using hgs, by simp, rfl, fun _ h => by simp at h⟩
  | cons p rest ih =>
    intro gs hgs
    obtain ⟨ex1, w1, hgood1, hw1lt, hcnt1, hdep1, hval1⟩ := buildSep gs hgs p.a1 p.b2
    set gs1 := gs ++ ex1
    obtain ⟨ex2, w2, hgood2, hw2lt, hcnt2, hdep2, hval2⟩ := buildSep gs1 hgood1 p.a2 p.b1
    set gs2 := gs1 ++ ex2
    have hw1lt2 : w1 < n + m + gs2.length := by simp only [gs2, List.length_append]; omega
    obtain ⟨ex3, w3, hgood3, hw3lt, hcnt3, hdep3, hval3⟩ := buildAnd gs2 hgood2 w1 w2 hw1lt2 hw2lt
    set gs3 := gs2 ++ ex3
    obtain ⟨ex4, ws4, hgood4, hcnt4, hmap4, hprop4⟩ := ih gs3 hgood3
    refine ⟨ex1 ++ ex2 ++ ex3 ++ ex4, (p, w3) :: ws4, ?_, ?_, ?_, ?_⟩
    · simpa [gs3, gs2, gs1, List.append_assoc] using hgood4
    · have hEq : gs ++ (ex1 ++ ex2 ++ ex3 ++ ex4) = gs3 ++ ex4 := by
        simp [gs3, gs2, gs1, List.append_assoc]
      rw [hEq, hcnt4, hcnt3, hcnt2, hcnt1]
      simp only [List.length_cons]
      omega
    · simp [hmap4]
    · intro pw hpw
      have hEq : gs ++ (ex1 ++ ex2 ++ ex3 ++ ex4) = gs3 ++ ex4 := by
        simp [gs3, gs2, gs1, List.append_assoc]
      rw [hEq]
      rcases List.mem_cons.1 hpw with rfl | hrest
      · refine ⟨by simp only [List.length_append]; omega, ?_, ?_⟩
        · rw [depOf_append_prefix n m gs3 ex4 w3 hw3lt, hdep3,
            depOf_append_prefix n m gs1 ex2 w1 hw1lt, hdep1, hdep2]
          rfl
        · intro a b
          rw [valOf_append_prefix gs3 ex4 w3 hw3lt a b, hval3 a b,
            valOf_append_prefix gs1 ex2 w1 hw1lt a b, hval1 a b, hval2 a b]
      · exact hprop4 pw hrest

private theorem buildOutputs {n m q : ℕ}
    (ws : List (PairItem n m q × ℕ)) (α : Fin q → Fin n → ZMod 2) (β : Fin q → Fin m → ZMod 2)
    (js : List (Fin q)) :
    ∀ (gs : List Gate), GoodCirc n m gs →
      (∀ pw ∈ ws, pw.2 < n + m + gs.length ∧ depOf n m gs pw.2 ≤ 1) →
      ∃ (extra : List Gate) (taps : Fin q → ℕ),
        let gs' := gs ++ extra
        GoodCirc n m gs' ∧
        gs'.countP nonlinear = gs.countP nonlinear ∧
        ∀ j ∈ js,
          taps j < n + m + gs'.length ∧ depOf n m gs' (taps j) ≤ 1 ∧
          ∀ (a : Fin n) (b : Fin m),
            valOf gs' (taps j) a b = α j a + β j b +
              ((ws.filter (fun pw => decide (pw.1.mask j = 1))).map
                (fun pw => valOf gs pw.2 a b)).sum := by
  induction js with
  | nil =>
    intro gs hgs _
    exact ⟨[], fun _ => 0, by simpa using hgs, by simp, fun _ h => by simp at h⟩
  | cons j0 rest ih =>
    intro gs hgs hws
    obtain ⟨ex1, wsep, hgood1, hwseplt, hcnt1, hdep1, hval1⟩ := buildSep gs hgs (α j0) (β j0)
    set gs1 := gs ++ ex1
    let sel := (ws.filter (fun pw => decide (pw.1.mask j0 = 1))).map Prod.snd
    have hlist : ∀ i ∈ wsep :: sel, i < n + m + gs1.length ∧ depOf n m gs1 i ≤ 1 := by
      intro i hi
      rcases List.mem_cons.1 hi with rfl | hsel
      · exact ⟨hwseplt, by omega⟩
      · obtain ⟨pw, hpwf, rfl⟩ := List.mem_map.1 hsel
        have hpw := (List.mem_filter.1 hpwf).1
        obtain ⟨hlt, hdep⟩ := hws pw hpw
        exact ⟨by simp only [gs1, List.length_append]; omega,
          by rw [depOf_append_prefix n m gs ex1 pw.2 hlt]; exact hdep⟩
    obtain ⟨ex2, wout, hgood2, hwoutlt, hcnt2, hdep2, hval2⟩ :=
      buildXorList (wsep :: sel) 1 gs1 hgood1 hlist
    set gs2 := gs1 ++ ex2
    have hws2 : ∀ pw ∈ ws, pw.2 < n + m + gs2.length ∧ depOf n m gs2 pw.2 ≤ 1 := by
      intro pw hpw
      obtain ⟨hlt, hdep⟩ := hws pw hpw
      have hEq : gs2 = gs ++ (ex1 ++ ex2) := by simp [gs2, gs1, List.append_assoc]
      exact ⟨by rw [hEq, List.length_append]; omega,
        by rw [hEq, depOf_append_prefix n m gs (ex1 ++ ex2) pw.2 hlt]; exact hdep⟩
    obtain ⟨ex3, taps3, hgood3, hcnt3, htaps3⟩ := ih gs2 hgood2 hws2
    let taps : Fin q → ℕ := fun j => if j = j0 then wout else taps3 j
    refine ⟨ex1 ++ ex2 ++ ex3, taps, ?_, ?_, ?_⟩
    · simpa [gs2, gs1, List.append_assoc] using hgood3
    · have hEq : gs ++ (ex1 ++ ex2 ++ ex3) = gs2 ++ ex3 := by simp [gs2, gs1, List.append_assoc]
      rw [hEq, hcnt3, hcnt2, hcnt1]
    · intro j hj
      have hEq : gs ++ (ex1 ++ ex2 ++ ex3) = gs2 ++ ex3 := by simp [gs2, gs1, List.append_assoc]
      rw [hEq]
      by_cases hjj0 : j = j0
      · subst hjj0
        simp only [taps, ↓reduceIte]
        refine ⟨by simp only [List.length_append]; omega,
          by rw [depOf_append_prefix n m gs2 ex3 wout hwoutlt]; exact hdep2, fun a b => ?_⟩
        rw [valOf_append_prefix gs2 ex3 wout hwoutlt a b, hval2 a b]
        simp only [List.map_cons, List.sum_cons, sel, List.map_map]
        have h1 : valOf gs1 wsep a b = α j a + β j b := hval1 a b
        have hmap_eq : ((ws.filter (fun pw => decide (pw.1.mask j = 1))).map
            ((fun i => valOf gs1 i a b) ∘ Prod.snd)) =
            ((ws.filter (fun pw => decide (pw.1.mask j = 1))).map
              (fun pw => valOf gs pw.2 a b)) := by
          refine List.map_congr_left fun pw hpw => ?_
          have hpw_mem := (List.mem_filter.1 hpw).1
          exact valOf_append_prefix gs ex1 pw.2 (hws pw hpw_mem).1 a b
        rw [h1, hmap_eq]
      · have hjrest : j ∈ rest := by
          rcases List.mem_cons.1 hj with rfl | hr
          · exact False.elim (hjj0 rfl)
          · exact hr
        simp only [taps, hjj0, ↓reduceIte]
        obtain ⟨hlt3, hdep3, hval3⟩ := htaps3 j hjrest
        refine ⟨hlt3, hdep3, fun a b => ?_⟩
        rw [hval3 a b]
        congr 1
        refine congrArg List.sum (List.map_congr_left fun pw hpw => ?_)
        have hpw_mem := (List.mem_filter.1 hpw).1
        have hEq2 : gs2 = gs ++ (ex1 ++ ex2) := by simp [gs2, gs1, List.append_assoc]
        rw [hEq2]
        exact valOf_append_prefix gs (ex1 ++ ex2) pw.2 (hws pw hpw_mem).1 a b

private theorem list_sum_flatMap {α β : Type} [AddCommMonoid β] (f : α → List β) (L : List α) :
    (L.flatMap f).sum = (L.map (fun a => (f a).sum)).sum := by
  induction L with
  | nil => simp
  | cons x xs ih => simp [ih]

private theorem backward_aux {n m q : ℕ} (G : Fin q → Fin n → Fin m → Bool)
    (u : Fin n) (v : Fin m) (t : ℕ)
    (blocks : (Fin q → ZMod 2) → Matrix (Fin n) (Fin m) (ZMod 2))
    (hsum : ∀ j : Fin q,
      (fun a b => (if G j a b then (1 : ZMod 2) else 0) +
        (if G j a v then (1 : ZMod 2) else 0) +
        (if G j u b then (1 : ZMod 2) else 0) +
        (if G j u v then (1 : ZMod 2) else 0)) =
      ∑ h : Fin q → ZMod 2, (h j) • blocks h)
    (hrank : (∑ h : Fin q → ZMod 2, ((blocks h).rank + 1) / 2) ≤ t) :
    ∃ (C : Circuit) (tap : Fin q → ℕ),
      ReadsBack (n + m) C ∧
      (∀ g ∈ C.gates, g.inputs.length ≤ 2) ∧
      C.gates.countP nonlinear ≤ t ∧
      ∀ j : Fin q, (depths (n + m) C).getD (tap j) 0 ≤ 1 ∧ Represents (G j) ⟨C.gates, tap j⟩ := by
  let F := ZMod 2
  let Mask := Fin q → F
  let entry : Fin q → Fin n → Fin m → F := fun j a b => if G j a b then 1 else 0
  let anchored : Fin q → Matrix (Fin n) (Fin m) F := fun j a b =>
    entry j a b + entry j a v + entry j u b + entry j u v
  have hdec : ∀ h : Mask, ∃ (a : Fin (blocks h).rank → Fin n → F)
      (b : Fin (blocks h).rank → Fin m → F),
      blocks h = ∑ k : Fin (blocks h).rank, Matrix.vecMulVec (a k) (b k) :=
    fun h => matrix_rank_decomp (blocks h)
  choose ra rb hrab using hdec
  let mkPairs : Mask → List (PairItem n m q) := fun h =>
    let r := (blocks h).rank
    let p := (r + 1) / 2
    let getA : ℕ → Fin n → F := fun k => if hk : k < r then ra h ⟨k, hk⟩ else 0
    let getB : ℕ → Fin m → F := fun k => if hk : k < r then rb h ⟨k, hk⟩ else 0
    (List.finRange p).map fun k =>
      ⟨h, getA (2 * k.val), getB (2 * k.val), getA (2 * k.val + 1), getB (2 * k.val + 1)⟩
  have hmkPairs_len : ∀ h : Mask, (mkPairs h).length = ((blocks h).rank + 1) / 2 := by
    intro h; simp [mkPairs]
  have hmkPairs_mask : ∀ h : Mask, ∀ item ∈ mkPairs h, item.mask = h := by
    intro h item hmem
    obtain ⟨k, _, rfl⟩ := List.mem_map.1 hmem
    rfl
  have hmkPairs_sum : ∀ (h : Mask) (a : Fin n) (b : Fin m),
      ((mkPairs h).map fun p => p.a1 a * p.b1 b + p.a2 a * p.b2 b).sum = blocks h a b := by
    intro h a b
    let r := (blocks h).rank
    let p := (r + 1) / 2
    let getA : ℕ → Fin n → F := fun k => if hk : k < r then ra h ⟨k, hk⟩ else 0
    let getB : ℕ → Fin m → F := fun k => if hk : k < r then rb h ⟨k, hk⟩ else 0
    have h1 : ((mkPairs h).map fun it => it.a1 a * it.b1 b + it.a2 a * it.b2 b).sum =
        ∑ k ∈ Finset.range p, (getA (2 * k) a * getB (2 * k) b +
          getA (2 * k + 1) a * getB (2 * k + 1) b) := by
      simp only [mkPairs, List.map_map]
      have hfin : ((List.finRange p).map ((fun it : PairItem n m q => it.a1 a * it.b1 b + it.a2 a * it.b2 b) ∘
          fun k => ⟨h, getA (2 * k.val), getB (2 * k.val), getA (2 * k.val + 1), getB (2 * k.val + 1)⟩)).sum =
          ∑ k : Fin p, (getA (2 * k.val) a * getB (2 * k.val) b +
            getA (2 * k.val + 1) a * getB (2 * k.val + 1) b) := by
        rw [← List.sum_toFinset _ (List.nodup_finRange p)]
        have hto : (List.finRange p).toFinset = Finset.univ := by ext x; simp
        rw [hto]
        rfl
      rw [hfin]
      exact Fin.sum_univ_eq_sum_range (fun k => getA (2 * k) a * getB (2 * k) b +
        getA (2 * k + 1) a * getB (2 * k + 1) b) p
    have h2 : ∑ k ∈ Finset.range p, (getA (2 * k) a * getB (2 * k) b +
          getA (2 * k + 1) a * getB (2 * k + 1) b) =
        ∑ k ∈ Finset.range (2 * p), getA k a * getB k b := by
      clear h1
      induction p with
      | zero => simp
      | succ p0 ihp =>
        rw [Finset.sum_range_succ, ihp, show 2 * (p0 + 1) = 2 * p0 + 1 + 1 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
    have h3 : ∑ k ∈ Finset.range (2 * p), getA k a * getB k b =
        ∑ k ∈ Finset.range r, getA k a * getB k b := by
      have hle : r ≤ 2 * p := by omega
      symm
      refine Finset.sum_subset (Finset.range_mono hle) fun k hk hnot => ?_
      have hge : ¬ k < r := by simp only [Finset.mem_range] at hnot; exact hnot
      simp [getA, hge]
    have h4 : ∑ k ∈ Finset.range r, getA k a * getB k b = blocks h a b := by
      rw [← Fin.sum_univ_eq_sum_range]
      rw [hrab h, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [getA, getB, k.isLt, Matrix.vecMulVec_apply]
    rw [h1, h2, h3, h4]
  let masksList : List Mask := (Finset.univ : Finset Mask).toList
  let ps : List (PairItem n m q) := masksList.flatMap mkPairs
  have hps_len : ps.length ≤ t := by
    have hlen : ps.length = ∑ h : Mask, ((blocks h).rank + 1) / 2 := by
      simp only [ps, List.length_flatMap, masksList]
      have hmap : (Finset.univ : Finset Mask).toList.map (fun h => (mkPairs h).length) =
          (Finset.univ : Finset Mask).toList.map (fun h => ((blocks h).rank + 1) / 2) :=
        List.map_congr_left fun h _ => hmkPairs_len h
      rw [hmap, ← List.sum_toFinset _ (Finset.nodup_toList (Finset.univ : Finset Mask))]
      have hto : (Finset.univ : Finset Mask).toList.toFinset = Finset.univ := by ext h; simp
      rw [hto]
    rw [hlen]; exact hrank
  have hps_sum : ∀ (j : Fin q) (a : Fin n) (b : Fin m),
      ((ps.filter (fun p => decide (p.mask j = 1))).map
        (fun p => p.a1 a * p.b1 b + p.a2 a * p.b2 b)).sum = anchored j a b := by
    intro j a b
    have hfilt : ps.filter (fun p => decide (p.mask j = 1)) =
        (masksList.filter (fun h => decide (h j = 1))).flatMap mkPairs := by
      simp only [ps, List.filter_flatMap]
      have h1 : ∀ (L : List Mask),
          (L.flatMap (fun h => (mkPairs h).filter (fun p => decide (p.mask j = 1)))) =
          (L.filter (fun h => decide (h j = 1))).flatMap mkPairs := by
        intro L
        induction L with
        | nil => simp
        | cons h rest ihL =>
          simp only [List.flatMap_cons, List.filter_cons]
          by_cases hhj : h j = 1
          · have hfilt_all : (mkPairs h).filter (fun p => decide (p.mask j = 1)) = mkPairs h :=
              List.filter_eq_self.2 fun item hitem => by simp [hmkPairs_mask h item hitem, hhj]
            simp [hhj, hfilt_all, ihL]
          · have hfilt_nil : (mkPairs h).filter (fun p => decide (p.mask j = 1)) = [] :=
              List.filter_eq_nil_iff.2 fun item hitem => by simp [hmkPairs_mask h item hitem, hhj]
            simp [hhj, hfilt_nil, ihL]
      exact h1 masksList
    rw [hfilt, List.map_flatMap, list_sum_flatMap]
    have hmap2 : ((masksList.filter (fun h => decide (h j = 1))).map
        (fun h => ((mkPairs h).map fun p => p.a1 a * p.b1 b + p.a2 a * p.b2 b).sum)) =
        (masksList.filter (fun h => decide (h j = 1))).map (fun h => blocks h a b) :=
      List.map_congr_left fun h _ => hmkPairs_sum h a b
    rw [hmap2]
    have hnd : (masksList.filter (fun h => decide (h j = 1))).Nodup :=
      (Finset.nodup_toList _).filter _
    rw [← List.sum_toFinset _ hnd]
    have hto : (masksList.filter (fun h => decide (h j = 1))).toFinset =
        (Finset.univ : Finset Mask).filter (fun h => h j = 1) := by
      ext h; simp [masksList]
    rw [hto]
    have hs := congrFun (congrFun (hsum j) a) b
    change anchored j a b = (∑ h : Mask, (h j) • blocks h) a b at hs
    rw [hs, Matrix.sum_apply]
    symm
    calc ∑ h : Mask, ((h j) • blocks h) a b
        = ∑ h ∈ (Finset.univ : Finset Mask).filter (fun h => h j = 1), ((h j) • blocks h) a b := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun h _ hnot => ?_
          have hne : h j ≠ 1 := by simpa using hnot
          have h0 : h j = 0 := by rcases zmod2_cases (h j) with h0 | h1; exact h0; exact False.elim (hne h1)
          simp [h0]
      _ = ∑ h ∈ (Finset.univ : Finset Mask).filter (fun h => h j = 1), blocks h a b := by
          refine Finset.sum_congr rfl fun h hh => ?_
          have h1 : h j = 1 := (Finset.mem_filter.1 hh).2
          simp [h1]
  have hgood0 : GoodCirc n m [] := ⟨fun j hj => by simp at hj, fun _ h => by simp at h⟩
  obtain ⟨ex1, ws, hgood1, hcnt1, hmap1, hprop1⟩ := buildPairs ps [] hgood0
  set gs1 := [] ++ ex1
  let α : Fin q → Fin n → F := fun j a =>
    entry j a v + ((ps.filter (fun p => decide (p.mask j = 1))).map (fun p => p.a1 a * p.a2 a)).sum
  let β : Fin q → Fin m → F := fun j b =>
    entry j u b + entry j u v +
      ((ps.filter (fun p => decide (p.mask j = 1))).map (fun p => p.b1 b * p.b2 b)).sum
  have hws1 : ∀ pw ∈ ws, pw.2 < n + m + gs1.length ∧ depOf n m gs1 pw.2 ≤ 1 := by
    intro pw hpw
    obtain ⟨hlt, hdep, _⟩ := hprop1 pw hpw
    exact ⟨hlt, by omega⟩
  obtain ⟨ex2, taps, hgood2, hcnt2, htaps2⟩ := buildOutputs ws α β (List.finRange q) gs1 hgood1 hws1
  set gs2 := gs1 ++ ex2
  refine ⟨⟨gs2, 0⟩, taps, hgood2.1, hgood2.2, ?_, ?_⟩
  · rw [hcnt2, hcnt1]; simp; exact hps_len
  · intro j
    obtain ⟨_, hdepj, hvalj⟩ := htaps2 j (List.mem_finRange j)
    refine ⟨hdepj, fun a b => ?_⟩
    apply b2z_inj
    change valOf gs2 (taps j) a b = entry j a b
    rw [hvalj a b]
    have hws_sum : ((ws.filter (fun pw => decide (pw.1.mask j = 1))).map
        (fun pw => valOf gs1 pw.2 a b)).sum =
        ((ps.filter (fun p => decide (p.mask j = 1))).map
          (fun p => (p.a1 a + p.b2 b) * (p.a2 a + p.b1 b))).sum := by
      have h1 : ((ws.filter (fun pw => decide (pw.1.mask j = 1))).map
          (fun pw => valOf gs1 pw.2 a b)) =
          ((ws.filter (fun pw => decide (pw.1.mask j = 1))).map
            (fun pw => (pw.1.a1 a + pw.1.b2 b) * (pw.1.a2 a + pw.1.b1 b))) := by
        refine List.map_congr_left fun pw hpw => ?_
        exact (hprop1 pw (List.mem_filter.1 hpw).1).2.2 a b
      rw [h1]
      have h2 : (ws.filter (fun pw => decide (pw.1.mask j = 1))).map
          (fun pw => (pw.1.a1 a + pw.1.b2 b) * (pw.1.a2 a + pw.1.b1 b)) =
          ((ws.map Prod.fst).filter (fun p => decide (p.mask j = 1))).map
            (fun p => (p.a1 a + p.b2 b) * (p.a2 a + p.b1 b)) := by
        rw [List.filter_map, List.map_map]
        rfl
      rw [h2, hmap1]
    rw [hws_sum]
    have hsplit_sum : ∀ (L : List (PairItem n m q)),
        (L.map (fun p => (p.a1 a + p.b2 b) * (p.a2 a + p.b1 b))).sum =
        (L.map (fun p => p.a1 a * p.b1 b + p.a2 a * p.b2 b)).sum +
        (L.map (fun p => p.a1 a * p.a2 a)).sum +
        (L.map (fun p => p.b1 b * p.b2 b)).sum := by
      intro L
      induction L with
      | nil => simp
      | cons p rest ihL =>
        simp only [List.map_cons, List.sum_cons, ihL]
        ring
    rw [hsplit_sum, hps_sum j a b]
    dsimp only [α, β, anchored]
    set sA := ((ps.filter (fun p => decide (p.mask j = 1))).map (fun p => p.a1 a * p.a2 a)).sum
    set sB := ((ps.filter (fun p => decide (p.mask j = 1))).map (fun p => p.b1 b * p.b2 b)).sum
    have hz : ∀ t : F, t + t = 0 := zmod2_add_self
    calc entry j a v + sA + (entry j u b + entry j u v + sB) +
          (entry j a b + entry j a v + entry j u b + entry j u v + sA + sB)
        = entry j a b + (entry j a v + entry j a v) + (entry j u b + entry j u b) +
          (entry j u v + entry j u v) + (sA + sA) + (sB + sB) := by ring
      _ = entry j a b := by simp only [hz, add_zero]

private theorem main_aux :
    let nonlinear := fun (g : PEqualNP.CircuitLowerBounds.Gate) =>
      (g.inputs.length == 2) &&
      xor (xor (g.op.eval [false, false]) (g.op.eval [false, true]))
          (xor (g.op.eval [true, false]) (g.op.eval [true, true]))
    let depths := fun (width : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit) =>
      C.gates.foldl (fun (ds : List ℕ) g =>
        ds ++ [(g.inputs.map (fun a => ds.getD a 0)).foldr max 0 + (nonlinear g).toNat])
        (List.replicate width 0)
    let fits := fun (n m q : ℕ) (G : Fin q → Fin n → Fin m → Bool) (t : ℕ) =>
      ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin q → ℕ),
        PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+m) C ∧
        (∀ g ∈ C.gates, g.inputs.length ≤ 2) ∧ C.gates.countP nonlinear ≤ t ∧
        ∀ j : Fin q, (depths (n+m) C).getD (tap j) 0 ≤ 1 ∧
          PEqualNP.Represents.Represents (G j) ⟨C.gates, tap j⟩
    ∀ (n m q : ℕ) (G : Fin q → Fin n → Fin m → Bool) (u : Fin n) (v : Fin m) (t : ℕ),
      let F := ZMod 2
      let Mask := Fin q → F
      let Mat := Matrix (Fin n) (Fin m) F
      let entry := fun j a b => if G j a b then (1 : F) else 0
      let anchored : Fin q → Mat := fun j a b =>
        entry j a b + entry j a v + entry j u b + entry j u v
      fits n m q G t ↔
        ∃ blocks : Mask → Mat,
          (∀ j : Fin q, anchored j = ∑ h : Mask, (h j) • blocks h) ∧
          (∑ h : Mask, ((blocks h).rank + 1) / 2) ≤ t := by
  intro nl dp ft n m q G u v t F Mask Mat entry anchored
  constructor
  · rintro ⟨C, tap, hRB, hfan, hcnt, htap⟩
    exact forward_aux G u v t C tap hRB hfan hcnt htap
  · rintro ⟨blocks, hsum, hrank⟩
    exact backward_aux G u v t blocks hsum hrank

section Pairing

open Module

variable {F K : Type*} [Field F] [Field K] [Algebra F K] {k : ℕ}

private noncomputable def pairCoordinates (b : Basis (Fin k) F K) (bit : K →ₗ[F] F) :
    K →ₗ[F] (Fin k → F) :=
  LinearMap.pi fun i => bit.comp (LinearMap.mulLeft F (b i))

private theorem pairCoordinates_apply (b : Basis (Fin k) F K)
    (bit : K →ₗ[F] F) (x : K) (i : Fin k) :
    pairCoordinates b bit x i = bit (b i * x) := rfl

private noncomputable def pairEquiv (b : Basis (Fin k) F K) (bit : K →ₗ[F] F) (hbit : bit ≠ 0) :
    K ≃ₗ[F] (Fin k → F) := by
  letI : FiniteDimensional F K := b.finiteDimensional_of_finite
  have dim : finrank F K = finrank F (Fin k → F) := by
    simp [Module.finrank_eq_card_basis b]
  have hinj : Function.Injective (pairCoordinates b bit) := by
    apply (LinearMap.ker_eq_bot).mp
    rw [Submodule.eq_bot_iff]
    intro x hx
    by_contra hn
    have hz : bit.comp (LinearMap.mulLeft F x) = 0 := by
      apply b.ext
      intro i
      have hi := congrFun (LinearMap.mem_ker.mp hx) i
      simpa [pairCoordinates_apply, mul_comm x (b i)] using hi
    apply hbit
    ext y
    have hy := DFunLike.congr_fun hz (x⁻¹ * y)
    simpa [← mul_assoc, mul_inv_cancel₀ hn] using hy
  exact LinearEquiv.ofBijective (pairCoordinates b bit)
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp hinj⟩

private noncomputable def pairMatrix (b : Basis (Fin k) F K) (bit : K →ₗ[F] F)
    (C : K →ₗ[F] K) : Matrix (Fin k) (Fin k) F :=
  fun i j => bit (b i * C (b j))

private noncomputable def pairMap (b : Basis (Fin k) F K) (bit : K →ₗ[F] F) (hbit : bit ≠ 0)
    (A : Matrix (Fin k) (Fin k) F) : K →ₗ[F] K :=
  (pairEquiv b bit hbit).symm.toLinearMap.comp (Matrix.toLin b (Pi.basisFun F _) A)

private theorem pair_toLin_entry (b : Basis (Fin k) F K) (A : Matrix (Fin k) (Fin k) F)
    (i j : Fin k) : Matrix.toLin b (Pi.basisFun F _) A (b j) i = A i j := by
  rw [Matrix.toLin_self]
  simp [Pi.single_apply, mul_ite]

private theorem pairMatrix_pairMap (b : Basis (Fin k) F K) (bit : K →ₗ[F] F)
    (hbit : bit ≠ 0) (A : Matrix (Fin k) (Fin k) F) :
    pairMatrix b bit (pairMap b bit hbit A) = A := by
  ext i j
  change pairEquiv b bit hbit ((pairEquiv b bit hbit).symm
    (Matrix.toLin b (Pi.basisFun F _) A (b j))) i = A i j
  rw [LinearEquiv.apply_symm_apply, pair_toLin_entry]

private theorem pairMatrix_injective (b : Basis (Fin k) F K) (bit : K →ₗ[F] F)
    (hbit : bit ≠ 0) : Function.Injective (pairMatrix b bit) := by
  intro C D h
  apply b.ext
  intro j
  apply (pairEquiv b bit hbit).injective
  funext i
  exact congrFun (congrFun h i) j

private theorem rank_pairMatrix (b : Basis (Fin k) F K) (bit : K →ₗ[F] F)
    (hbit : bit ≠ 0) (C : K →ₗ[F] K) :
    (pairMatrix b bit C).rank = finrank F (LinearMap.range C) := by
  rw [Matrix.rank_eq_finrank_range_toLin _ (Pi.basisFun F _) b]
  have h : Matrix.toLin b (Pi.basisFun F _) (pairMatrix b bit C) =
      (pairEquiv b bit hbit).toLinearMap.comp C := by
    apply b.ext
    intro j
    funext i
    rw [pair_toLin_entry]
    rfl
  rw [h, LinearMap.range_comp, LinearEquiv.finrank_map_eq]

private noncomputable def pairAnchor (A : Matrix (Fin k) (Fin k) F) : Matrix (Fin (k + 1)) (Fin (k + 1)) F :=
  fun i j => Fin.cases 0 (fun i => Fin.cases 0 (A i) j) i

@[local simp] private theorem pairAnchor_zero_left (A : Matrix (Fin k) (Fin k) F) (j : Fin (k + 1)) :
    pairAnchor A 0 j = 0 := rfl

@[local simp] private theorem pairAnchor_zero_right (A : Matrix (Fin k) (Fin k) F) (i : Fin (k + 1)) :
    pairAnchor A i 0 = 0 := by
  refine Fin.cases ?_ (fun _ => ?_) i <;> rfl

@[local simp] private theorem pairAnchor_succ_succ (A : Matrix (Fin k) (Fin k) F) (i j : Fin k) :
    pairAnchor A i.succ j.succ = A i j := rfl

private theorem pairAnchor_submatrix (A : Matrix (Fin (k + 1)) (Fin (k + 1)) F)
    (hrow : ∀ j, A 0 j = 0) (hcol : ∀ i, A i 0 = 0) :
    pairAnchor (A.submatrix Fin.succ Fin.succ) = A := by
  ext i j
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => ?_) j) i
  · exact (hrow j).symm
  · exact (hcol i.succ).symm
  · rfl

private theorem rank_pairAnchor (A : Matrix (Fin k) (Fin k) F) : (pairAnchor A).rank = A.rank := by
  classical
  let e : (Fin k → F) →ₗ[F] (Fin (k + 1) → F) :=
    { toFun := Fin.cases 0
      map_add' := by
        intro x y
        funext i
        refine Fin.cases ?_ (fun _ => rfl) i
        simp
      map_smul' := by
        intro a x
        funext i
        refine Fin.cases ?_ (fun _ => rfl) i
        simp }
  let p : (Fin (k + 1) → F) →ₗ[F] (Fin k → F) :=
    { toFun := fun x i => x i.succ
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have he : Function.Injective e := fun _ _ h => funext fun i => congrFun h i.succ
  have hp : LinearMap.range p = ⊤ :=
    LinearMap.range_eq_top.mpr (fun x => ⟨e x, rfl⟩)
  have heq : (pairAnchor A).mulVecLin = e.comp (A.mulVecLin.comp p) := by
    ext x i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [e, Matrix.mulVec, dotProduct]
    · simp [e, p, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  rw [Matrix.rank, Matrix.rank, heq, LinearMap.range_comp,
    LinearMap.range_comp_of_range_eq_top _ hp]
  exact (Submodule.equivMapOfInjective e he _).finrank_eq.symm

private theorem rank_pairAnchor_pairMatrix (b : Basis (Fin k) F K) (bit : K →ₗ[F] F)
    (hbit : bit ≠ 0) (C : K →ₗ[F] K) :
    (pairAnchor (pairMatrix b bit C)).rank = finrank F (LinearMap.range C) :=
  (rank_pairAnchor _).trans (rank_pairMatrix b bit hbit C)

private theorem pair_add_lmul (bit : K →ₗ[F] F) (C : K →ₗ[F] K) (t x y : K) :
    bit (x * (C + LinearMap.mulLeft F t) y) = bit (x * C y) + bit (t * x * y) := by
  change bit (x * (C y + t * y)) = _
  rw [mul_add, map_add, ← mul_assoc, mul_comm x t]

private theorem pairAnchor_pairMatrix_apply (b : Basis (Fin k) F K) (bit : K →ₗ[F] F)
    (C : K →ₗ[F] K) (i j : Fin (k + 1)) :
    pairAnchor (pairMatrix b bit C) i j =
      bit (Fin.cases 0 b i * C (Fin.cases 0 b j)) := by
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => ?_) j) i
  · simp
  · simp
  · rfl


end Pairing

section Core

open Module

private theorem b2z_xor (a b : Bool) : b2z (xor a b) = b2z a + b2z b := by
  cases a <;> cases b <;> decide

private theorem b2z_ne (a : ZMod 2) : b2z (decide (a ≠ 0)) = a := by
  revert a
  decide

private theorem parity_sum {ι : Type} [DecidableEq ι] (S : Finset ι) (f : ι → Bool) :
    b2z (((S.filter (fun i => f i)).card % 2) == 1) = ∑ i ∈ S, b2z (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [b2z]
  | @insert i S hi ih =>
    by_cases h : f i = true
    · have h' : i ∉ S.filter (fun i => f i = true) := fun hh => hi (Finset.mem_filter.mp hh).1
      simp only [Finset.filter_insert, h, ite_true,Finset.card_insert_of_notMem h', Finset.sum_insert hi]
      rw [←ih]
      let k := (S.filter (fun i => f i = true)).card
      change b2z (((k+1)%2)==1) = 1+b2z ((k%2)==1)
      by_cases e : k%2=0
      · have e' : (k+1)%2=1 := by omega
        rw [e,e']; decide
      · have e' : (k+1)%2=0 := by omega
        have e1 : k%2=1 := by omega
        rw [e1,e']; decide
    · have h' : f i = false := Bool.eq_false_iff.mpr h
      simpa [Finset.filter_insert,h',hi,b2z] using ih

private def Fits (n m q : ℕ) (G : Fin q → Fin n → Fin m → Bool) (t : ℕ) : Prop :=
  let nonlinear := fun (g : PEqualNP.CircuitLowerBounds.Gate) =>
    (g.inputs.length == 2) &&
    xor (xor (g.op.eval [false, false]) (g.op.eval [false, true]))
        (xor (g.op.eval [true, false]) (g.op.eval [true, true]))
  let depths := fun (width : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit) =>
    C.gates.foldl (fun (ds : List ℕ) g =>
      ds ++ [(g.inputs.map (fun a => ds.getD a 0)).foldr max 0 + (nonlinear g).toNat])
      (List.replicate width 0)
  ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin q → ℕ),
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+m) C ∧
    (∀ g ∈ C.gates, g.inputs.length ≤ 2) ∧ C.gates.countP nonlinear ≤ t ∧
    ∀ j : Fin q, (depths (n+m) C).getD (tap j) 0 ≤ 1 ∧
      PEqualNP.Represents.Represents (G j) ⟨C.gates, tap j⟩

private theorem fits_iff (n m q : ℕ) (G : Fin q → Fin n → Fin m → Bool) (u : Fin n) (v : Fin m)
    (t : ℕ) :
    Fits n m q G t ↔
      ∃ blocks : (Fin q → ZMod 2) → Matrix (Fin n) (Fin m) (ZMod 2),
        (∀ j : Fin q, anchor u v (Matrix.of fun a b => b2z (G j a b)) = ∑ h, (h j) • blocks h) ∧
        (∑ h, ((blocks h).rank + 1) / 2) ≤ t :=
  main_aux n m q G u v t

private theorem mask1_sum {β : Type} [AddCommMonoid β] (g : (Fin 1 → ZMod 2) → β)
    (h0 : ∀ h, h 0 = 0 → g h = 0) : ∑ h, g h = g (fun _ => 1) := by
  apply Finset.sum_eq_single
  · intro h _ hne
    apply h0
    rcases zmod2_cases (h 0) with e | e
    · exact e
    · exfalso
      apply hne
      funext i
      rw [Fin.fin_one_eq_zero i]
      exact e
  · intro h
    exact absurd (Finset.mem_univ _) h

private theorem fits_one {n m : ℕ} (Q : Fin n → Fin m → Bool) (u : Fin n) (v : Fin m) (t : ℕ) :
    Fits n m 1 (fun _ => Q) t ↔ (anchor u v (Matrix.of fun a b => b2z (Q a b))).rank ≤ 2 * t := by
  rw [fits_iff n m 1 _ u v t]
  constructor
  · rintro ⟨blocks, hsum, hcost⟩
    have h1 := hsum 0
    rw [mask1_sum _ (fun h e => by rw [e, zero_smul])] at h1
    have h2 := Finset.single_le_sum (f := fun h : Fin 1 → ZMod 2 => ((blocks h).rank + 1) / 2)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (fun _ => (1 : ZMod 2)))
    rw [h1, one_smul]
    omega
  · intro hr
    refine ⟨fun h => h 0 • anchor u v (Matrix.of fun a b => b2z (Q a b)), ?_, ?_⟩
    · intro j
      rw [Fin.fin_one_eq_zero j, mask1_sum _ (fun h e => by rw [e, zero_smul])]
      simp
    · rw [mask1_sum _ (fun h e => by
        beta_reduce
        rw [e, zero_smul, matrix_rank_zero]
        rfl)]
      beta_reduce
      rw [one_smul]
      omega

end Core

section Minors

private theorem det_one_add {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι (ZMod 2)) :
    (1 + M).det = ∑ J : Finset ι,
      (M.submatrix (fun i : ↥J => i.val) (fun j : ↥J => j.val)).det := by
  have h := (Matrix.detRowAlternating (R := ZMod 2) (n := ι)).toMultilinearMap.map_add_univ M (1 : Matrix ι ι (ZMod 2))
  rw [add_comm]
  have h' : (M + 1).det = ∑ J : Finset ι, (Matrix.of (J.piecewise M (1 : Matrix ι ι (ZMod 2)))).det := h
  refine h'.trans (Finset.sum_congr rfl fun J _ => ?_)
  rw [Matrix.twoBlockTriangular_det _ (fun i => i ∈ J)]
  · have h1 : Matrix.toSquareBlockProp (Matrix.of (J.piecewise M (1 : Matrix ι ι (ZMod 2)))) (fun i => i ∈ J) =
        M.submatrix (fun i : ↥J => i.val) (fun j : ↥J => j.val) := by
      ext i j
      simp [Matrix.toSquareBlockProp, Matrix.toBlock, Finset.piecewise, i.2]
    have h2 : Matrix.toSquareBlockProp (Matrix.of (J.piecewise M (1 : Matrix ι ι (ZMod 2)))) (fun i => ¬ i ∈ J) = 1 := by
      ext i j
      simp [Matrix.toSquareBlockProp, Matrix.toBlock, Finset.piecewise, i.2, Matrix.one_apply,
        Subtype.ext_iff]
    rw [h1, h2, Matrix.det_one, mul_one]
    convert rfl
  · intro i hi j hj
    have hne : i ≠ j := fun e => hi (e ▸ hj)
    simp [Finset.piecewise, hi, hne]

private def restr {ι : Type} [DecidableEq ι] (H : Matrix ι ι (ZMod 2)) (R : Finset ι) :
    Matrix ι ι (ZMod 2) :=
  fun i j => if j ∈ R then H i j else 0

private theorem det_sub_restr {ι : Type} [DecidableEq ι] (H : Matrix ι ι (ZMod 2))
    (R J : Finset ι) :
    ((restr H R).submatrix (fun i : ↥J => i.val) (fun j : ↥J => j.val)).det =
      if J ⊆ R then (H.submatrix (fun i : ↥J => i.val) (fun j : ↥J => j.val)).det else 0 := by
  split_ifs with h
  · congr 1
    ext i j
    simp [restr, h j.2]
  · obtain ⟨j, hjJ, hjR⟩ := Finset.not_subset.mp h
    exact Matrix.det_eq_zero_of_column_eq_zero ⟨j, hjJ⟩ (fun i => by simp [restr, hjR])

private def minorSum {s : ℕ} (H : Matrix (Fin s × Fin 2) (Fin s × Fin 2) (ZMod 2))
    (U : Finset (Fin s)) : ZMod 2 :=
  ∑ J ∈ ((Finset.univ : Finset (Fin s × Fin 2)).powerset.filter
    (fun J => J.image Prod.fst = U)),
    Matrix.det (Matrix.submatrix H (fun i : ↥J => i.val) (fun j : ↥J => j.val))

private theorem minorSum_empty {s : ℕ} (H : Matrix (Fin s × Fin 2) (Fin s × Fin 2) (ZMod 2)) :
    minorSum H ∅ = 1 := by
  have hf : ((Finset.univ : Finset (Fin s × Fin 2)).powerset.filter
      (fun J => J.image Prod.fst = ∅)) = {∅} := by
    ext J
    simp [Finset.image_eq_empty]
  rw [minorSum, hf, Finset.sum_singleton]
  exact Matrix.det_isEmpty

private theorem compress {s : ℕ} (H : Matrix (Fin s × Fin 2) (Fin s × Fin 2) (ZMod 2))
    (U : Finset (Fin s)) :
    (1 + restr H (U ×ˢ (Finset.univ : Finset (Fin 2)))).det =
      ∑ U' ∈ U.powerset, minorSum H U' := by
  rw [det_one_add]
  simp only [det_sub_restr]
  rw [← Finset.sum_filter]
  have hmaps : ∀ J ∈ (Finset.univ : Finset (Finset (Fin s × Fin 2))).filter
      (fun J => J ⊆ U ×ˢ (Finset.univ : Finset (Fin 2))),
      J.image Prod.fst ∈ U.powerset := by
    intro J hJ
    rw [Finset.mem_powerset]
    intro a ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    exact (Finset.mem_product.mp ((Finset.mem_filter.mp hJ).2 hx)).1
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun U' hU' => ?_
  rw [minorSum]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext J
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset,
    Finset.subset_univ]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    intro x hx
    rw [Finset.mem_product]
    refine ⟨Finset.mem_powerset.mp hU' ?_, Finset.mem_univ _⟩
    rw [← h]
    exact Finset.mem_image_of_mem _ hx

private theorem comb {s : ℕ} (mf : Finset (Fin s) → ZMod 2) (h0 : mf ∅ = 1) :
    (∃ U : Finset (Fin s), ∑ U' ∈ U.powerset, mf U' = 0) ↔
      ∃ U : Finset (Fin s), U.Nonempty ∧ mf U ≠ 0 := by
  constructor
  · rintro ⟨U, hU⟩
    by_contra hne
    push Not at hne
    have hs : ∑ U' ∈ U.powerset, mf U' = mf ∅ :=
      Finset.sum_eq_single ∅
        (fun U' _ hU' => hne U' (Finset.nonempty_iff_ne_empty.mpr hU'))
        (fun h => absurd (Finset.empty_mem_powerset U) h)
    rw [hs, h0] at hU
    exact one_ne_zero hU
  · intro hex
    have hex' : ∃ c : ℕ, ∃ U : Finset (Fin s), U.Nonempty ∧ mf U ≠ 0 ∧ U.card = c := by
      obtain ⟨U, h1, h2⟩ := hex
      exact ⟨U.card, U, h1, h2, rfl⟩
    classical
    obtain ⟨U, hne, hU, hc⟩ := Nat.find_spec hex'
    have hmin := fun c (hlt : c < Nat.find hex') => Nat.find_min hex' hlt
    refine ⟨U, ?_⟩
    have hUe : (∅ : Finset (Fin s)) ≠ U := fun e => Finset.not_nonempty_empty (e ▸ hne)
    rw [Finset.sum_eq_add_of_mem ∅ U (Finset.empty_mem_powerset U)
      (Finset.mem_powerset.mpr (Finset.Subset.refl U)) hUe]
    · rw [h0]
      rcases zmod2_cases (mf U) with e | e
      · exact absurd e hU
      · rw [e]
        decide
    · intro c hcU hcne
      by_contra hmc
      have hsub : c ⊆ U := Finset.mem_powerset.mp hcU
      have hlt : c.card < U.card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hcne.2⟩)
      exact hmin c.card (hc ▸ hlt)
        ⟨c, Finset.nonempty_iff_ne_empty.mpr hcne.1, hmc, rfl⟩

end Minors

section Singular

open Module

variable {K : Type} [Field K] [Algebra (ZMod 2) K] {k : ℕ}

private noncomputable def Lmap {ι : Type} (z : K) (u : ι → K) (f : ι → (K →ₗ[ZMod 2] ZMod 2))
    (R : Finset ι) : K →ₗ[ZMod 2] K :=
  LinearMap.mulLeft (ZMod 2) z + ∑ j ∈ R, (f j).smulRight (u j)

private theorem Lmap_apply {ι : Type} (z : K) (u : ι → K) (f : ι → (K →ₗ[ZMod 2] ZMod 2))
    (R : Finset ι) (b : K) : Lmap z u f R b = z * b + ∑ j ∈ R, f j b • u j := by
  simp [Lmap, LinearMap.sum_apply]

private theorem Lmap_entry {ι : Type} (bit : K →ₗ[ZMod 2] ZMod 2) (z : K) (u : ι → K)
    (f : ι → (K →ₗ[ZMod 2] ZMod 2)) (R : Finset ι) (x y : K) :
    bit (x * Lmap z u f R y) = bit (z * x * y) + ∑ j ∈ R, bit (u j * x) * f j y := by
  rw [Lmap_apply, mul_add, map_add, Finset.mul_sum, map_sum]
  congr 1
  · congr 1
    ring
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_smul_comm, map_smul, smul_eq_mul, mul_comm x, mul_comm]

private theorem char_two (x : K) : x + x = 0 := by
  have h : (1 + 1 : ZMod 2) • x = 0 := by
    rw [show (1 + 1 : ZMod 2) = 0 from by decide, zero_smul]
  simpa [add_smul] using h

private theorem sing_iff {ι : Type} [Fintype ι] [DecidableEq ι] (z : K) (hz : z ≠ 0)
    (u : ι → K) (f : ι → (K →ₗ[ZMod 2] ZMod 2)) (R : Finset ι) :
    (∃ b : K, b ≠ 0 ∧ Lmap z u f R b = 0) ↔
      (1 + restr (Matrix.of fun i j => f i (z⁻¹ * u j)) R).det = 0 := by
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  have hmv : ∀ (v : ι → ZMod 2) (i : ι),
      ((1 + restr (Matrix.of fun i j => f i (z⁻¹ * u j)) R).mulVec v) i =
        v i + ∑ j ∈ R, f i (z⁻¹ * u j) * v j := by
    intro v i
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply]
    congr 1
    simp only [Matrix.mulVec, dotProduct, restr, Matrix.of_apply, ite_mul, zero_mul]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  constructor
  · rintro ⟨b, hb, hL⟩
    refine ⟨fun j => f j b, ?_, ?_⟩
    · intro hv
      apply hb
      have hv' : ∀ j, f j b = 0 := congrFun hv
      rw [Lmap_apply] at hL
      simp only [hv', zero_smul, Finset.sum_const_zero, add_zero] at hL
      exact (mul_eq_zero.mp hL).resolve_left hz
    · funext i
      rw [hmv]
      have hh : f i (z⁻¹ * Lmap z u f R b) = f i b + ∑ j ∈ R, f i (z⁻¹ * u j) * f j b := by
        rw [Lmap_apply, mul_add, ← mul_assoc, inv_mul_cancel₀ hz, one_mul, map_add,
          Finset.mul_sum, map_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_smul_comm, map_smul, smul_eq_mul, mul_comm]
      rw [← hh, hL, mul_zero, map_zero]
      rfl
  · rintro ⟨v, hv, hmul⟩
    have hfix : ∀ i, ∑ j ∈ R, f i (z⁻¹ * u j) * v j = v i := by
      intro i
      have h1 := congrFun hmul i
      rw [hmv] at h1
      have h2 := zmod2_add_self (v i)
      have h3 : (0 : ι → ZMod 2) i = 0 := rfl
      rw [h3] at h1
      linear_combination h1 - h2
    have hfb : ∀ i, f i (∑ j ∈ R, v j • (z⁻¹ * u j)) = v i := by
      intro i
      simp only [map_sum, map_smul, smul_eq_mul]
      rw [← hfix i]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    refine ⟨∑ j ∈ R, v j • (z⁻¹ * u j), ?_, ?_⟩
    · intro hb0
      apply hv
      funext i
      rw [← hfb i, hb0, map_zero]
      rfl
    · rw [Lmap_apply]
      simp only [hfb]
      have hzb : z * ∑ j ∈ R, v j • (z⁻¹ * u j) = ∑ j ∈ R, v j • u j := by
        simp only [Finset.mul_sum, mul_smul_comm, ← mul_assoc, mul_inv_cancel₀ hz, one_mul]
      rw [hzb]
      exact char_two _

private theorem rank_iff (basis : Basis (Fin k) (ZMod 2) K) (bit : K →ₗ[ZMod 2] ZMod 2)
    (hbit : bit ≠ 0) (odd : k % 2 = 1) (L : K →ₗ[ZMod 2] K) :
    (pairAnchor (pairMatrix basis bit L)).rank ≤ 2 * (k / 2) ↔ ∃ b : K, b ≠ 0 ∧ L b = 0 := by
  rw [rank_pairAnchor_pairMatrix basis bit hbit L]
  have : FiniteDimensional (ZMod 2) K := basis.finiteDimensional_of_finite
  have dims := L.finrank_range_add_finrank_ker
  rw [Module.finrank_eq_card_basis basis, Fintype.card_fin] at dims
  constructor
  · intro h
    by_contra hne
    push Not at hne
    have hker : LinearMap.ker L = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x hx
      by_contra hx0
      exact hne x hx0 (LinearMap.mem_ker.mp hx)
    rw [hker, finrank_bot] at dims
    omega
  · rintro ⟨x, hx, h0⟩
    have : Nontrivial (LinearMap.ker L) :=
      ⟨⟨⟨x, LinearMap.mem_ker.mpr h0⟩, 0, fun e => hx (congrArg Subtype.val e)⟩⟩
    have kerpos : 0 < finrank (ZMod 2) (LinearMap.ker L) := Module.finrank_pos
    omega

end Singular

section Pieces

private theorem pair_sum {β : Type} [AddCommMonoid β] (D : ℕ → β) (N : ℕ) :
    ∑ x : Fin N, (D (2 * x.val) + D (2 * x.val + 1)) = ∑ j ∈ Finset.range (2 * N), D j := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Fin.sum_univ_castSucc, show 2 * (N + 1) = 2 * N + 1 + 1 from by ring,
      Finset.sum_range_succ, Finset.sum_range_succ, ← ih, add_assoc]
    rfl

private theorem split {M : Type} [Fintype M] [DecidableEq M] {n m s : ℕ}
    (blocks : M → Matrix (Fin n) (Fin m) (ZMod 2))
    (hcost : ∑ h, ((blocks h).rank + 1) / 2 ≤ s) :
    ∃ (α : Fin s × Fin 2 → Fin n → ZMod 2) (β : Fin s × Fin 2 → Fin m → ZMod 2),
      ∀ Hs : Finset M, ∃ U : Finset (Fin s),
        ∑ h ∈ Hs, blocks h =
          ∑ j ∈ U ×ˢ (Finset.univ : Finset (Fin 2)), Matrix.vecMulVec (α j) (β j) := by
  classical
  choose ra rb hrab using fun h => matrix_rank_decomp (blocks h)
  have hcard : Fintype.card (Σ h : M, Fin (((blocks h).rank + 1) / 2)) ≤ Fintype.card (Fin s) := by
    simpa using hcost
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  let getA : M → ℕ → Fin n → ZMod 2 := fun h j =>
    if hj : j < (blocks h).rank then ra h ⟨j, hj⟩ else 0
  let getB : M → ℕ → Fin m → ZMod 2 := fun h j =>
    if hj : j < (blocks h).rank then rb h ⟨j, hj⟩ else 0
  let g : Fin s → Option (Σ h : M, Fin (((blocks h).rank + 1) / 2)) := fun i =>
    if hx : ∃ x, e x = i then some (Classical.choose hx) else none
  have hg : ∀ x, g (e x) = some x := by
    intro x
    have hx : ∃ y, e y = e x := ⟨x, rfl⟩
    simp only [g, dite_eq_left hx]
    exact congrArg some (e.injective (Classical.choose_spec hx))
  let α : Fin s × Fin 2 → Fin n → ZMod 2 := fun j =>
    (g j.1).elim 0 (fun x => getA x.1 (2 * x.2.val + j.2.val))
  let β : Fin s × Fin 2 → Fin m → ZMod 2 := fun j =>
    (g j.1).elim 0 (fun x => getB x.1 (2 * x.2.val + j.2.val))
  have hα : ∀ x c, α (e x, c) = getA x.1 (2 * x.2.val + c.val) := by
    intro x c
    simp only [α, hg]
    rfl
  have hβ : ∀ x c, β (e x, c) = getB x.1 (2 * x.2.val + c.val) := by
    intro x c
    simp only [β, hg]
    rfl
  refine ⟨α, β, fun Hs => ⟨(Hs.sigma (fun _ => Finset.univ)).map e, ?_⟩⟩
  rw [Finset.sum_product, Finset.sum_map, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun h _ => ?_
  simp only [hα, hβ, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, add_zero]
  rw [pair_sum (fun j => Matrix.vecMulVec (getA h j) (getB h j))]
  have hsub : Finset.range (blocks h).rank ⊆ Finset.range (2 * (((blocks h).rank + 1) / 2)) := by
    intro j hj
    rw [Finset.mem_range] at hj ⊢
    omega
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_range]
    conv_lhs => rw [hrab h]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [getA, getB, dite_eq_left j.2]
  · intro j _ hj
    have hj' : ¬ j < (blocks h).rank := fun h' => hj (Finset.mem_range.mpr h')
    simp only [getA, dite_eq_right hj']
    ext a b
    simp [Matrix.vecMulVec_apply]

private theorem single_eq {s : ℕ} (i i0 : Fin s) :
    (Pi.single i0 1 : Fin s → ZMod 2) = Pi.single i 1 ↔ i = i0 := by
  constructor
  · intro h
    by_contra hne
    have h1 := congrFun h i0
    rw [Pi.single_eq_same, Pi.single_eq_of_ne (fun e => hne e.symm)] at h1
    exact one_ne_zero h1
  · intro h
    rw [h]

private theorem pieces_fit {n m s : ℕ} (u : Fin n) (v : Fin m)
    (P : Fin s → Matrix (Fin n) (Fin m) (ZMod 2)) (hr : ∀ i, (P i).rank ≤ 2)
    (hu : ∀ i y, P i u y = 0) (hv : ∀ i x, P i x v = 0) :
    Fits n m s (fun i x y => decide (P i x y ≠ 0)) s := by
  classical
  rw [fits_iff n m s _ u v s]
  refine ⟨fun h => ∑ i, if h = Pi.single i 1 then P i else 0, ?_, ?_⟩
  · intro j
    have hanch : anchor u v (Matrix.of fun a b => b2z (decide (P j a b ≠ 0))) = P j := by
      ext a b
      simp only [anchor, Matrix.of_apply, b2z_ne, hu, hv, add_zero]
    rw [hanch]
    simp only [Finset.smul_sum, smul_ite, smul_zero]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp [Pi.single_apply, ite_smul]
  · have hper : ∀ h : Fin s → ZMod 2,
        ((∑ i, if h = Pi.single i 1 then P i else 0).rank + 1) / 2 ≤
          ∑ i : Fin s, if h = Pi.single i 1 then 1 else 0 := by
      intro h
      by_cases hh : ∃ i0, h = Pi.single i0 1
      · obtain ⟨i0, rfl⟩ := hh
        have hb : (∑ i, if (Pi.single i0 1 : Fin s → ZMod 2) = Pi.single i 1 then P i else 0)
            = P i0 := by
          simp only [single_eq]
          simp
        rw [hb]
        have h1 : (if (Pi.single i0 1 : Fin s → ZMod 2) = Pi.single i0 1 then 1 else 0) ≤
            ∑ i : Fin s, if (Pi.single i0 1 : Fin s → ZMod 2) = Pi.single i 1 then 1 else 0 :=
          Finset.single_le_sum (f := fun i : Fin s =>
            if (Pi.single i0 1 : Fin s → ZMod 2) = Pi.single i 1 then 1 else 0)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i0)
        rw [ite_eq_left rfl] at h1
        have h2 := hr i0
        omega
      · push Not at hh
        have hb : (∑ i, if h = Pi.single i 1 then P i else 0) = 0 :=
          Finset.sum_eq_zero fun i _ => ite_eq_right (hh i)
        rw [hb, matrix_rank_zero]
        exact Nat.zero_le _
    refine (Finset.sum_le_sum fun h _ => hper h).trans ?_
    rw [Finset.sum_comm]
    simp

end Pieces

section Assembly

open Module

variable {K : Type} [Field K] [Algebra (ZMod 2) K] {k : ℕ}

private noncomputable def pt (basis : Basis (Fin k) (ZMod 2) K) : Fin (k + 1) → K := Fin.cases 0 basis

private noncomputable def resid {g : ℕ} (basis : Basis (Fin k) (ZMod 2) K) (bit : K →ₗ[ZMod 2] ZMod 2)
    (T : Fin g → Fin (k + 1) → Fin (k + 1) → Bool) (S : Finset (Fin g)) (z : K)
    (x y : Fin (k + 1)) : Bool :=
  xor (decide (bit (z * pt basis x * pt basis y) ≠ 0))
    (((S.filter (fun i => T i x y)).card % 2) == 1)

private theorem anchor_sum {ι : Type} {n m : ℕ} (u : Fin n) (v : Fin m) (S : Finset ι)
    (A : ι → Matrix (Fin n) (Fin m) (ZMod 2)) :
    anchor u v (∑ i ∈ S, A i) = ∑ i ∈ S, anchor u v (A i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [anchor_zero]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, anchor_add, ih]

private theorem anchor_row {n m : ℕ} (u : Fin n) (v : Fin m)
    (A : Matrix (Fin n) (Fin m) (ZMod 2)) (y : Fin m) : anchor u v A u y = 0 := by
  have h := zmod2_add_self (A u y + A u v)
  simp only [anchor]
  rw [← h]
  ring

private theorem anchor_col {n m : ℕ} (u : Fin n) (v : Fin m)
    (A : Matrix (Fin n) (Fin m) (ZMod 2)) (x : Fin n) : anchor u v A x v = 0 := by
  have h := zmod2_add_self (A x v + A u v)
  simp only [anchor]
  rw [← h]
  ring

private theorem resid_matrix {g : ℕ} (basis : Basis (Fin k) (ZMod 2) K)
    (bit : K →ₗ[ZMod 2] ZMod 2) (T : Fin g → Fin (k + 1) → Fin (k + 1) → Bool)
    (S : Finset (Fin g)) (z : K) :
    anchor 0 0 (Matrix.of fun a b => b2z (resid basis bit T S z a b)) =
      (Matrix.of fun x y => bit (z * pt basis x * pt basis y)) +
        ∑ i ∈ S, anchor 0 0 (Matrix.of fun a b => b2z (T i a b)) := by
  have h1 : (Matrix.of fun a b => b2z (resid basis bit T S z a b)) =
      (Matrix.of fun x y => bit (z * pt basis x * pt basis y)) +
        ∑ i ∈ S, (Matrix.of fun a b => b2z (T i a b)) := by
    ext a b
    simp only [resid, b2z_xor, b2z_ne, parity_sum, Matrix.add_apply, Matrix.sum_apply,
      Matrix.of_apply]
  have h2 : anchor 0 0 (Matrix.of fun x y => bit (z * pt basis x * pt basis y)) =
      (Matrix.of fun x y => bit (z * pt basis x * pt basis y)) := by
    ext a b
    simp [anchor, pt]
  rw [h1, anchor_add, anchor_sum, h2]

private theorem forward (basis : Basis (Fin k) (ZMod 2) K) (bit : K →ₗ[ZMod 2] ZMod 2)
    (hbit : bit ≠ 0) (odd : k % 2 = 1) (s : ℕ) (Z : Finset K) (hZ : (0 : K) ∉ Z)
    (hex : ∃ (p : ℕ) (T : Fin p → Fin (k + 1) → Fin (k + 1) → Bool),
      Fits (k + 1) (k + 1) p T s ∧ ∀ z ∈ Z, ∃ S : Finset (Fin p),
        Fits (k + 1) (k + 1) 1 (fun _ => resid basis bit T S z) (k / 2)) :
    ∃ (u : Fin s × Fin 2 → K) (f : Fin s × Fin 2 → (K →ₗ[ZMod 2] ZMod 2)),
      ∀ z ∈ Z, ∃ U : Finset (Fin s), U.Nonempty ∧
        minorSum (Matrix.of fun i j => f i (z⁻¹ * u j)) U ≠ 0 := by
  obtain ⟨p, T, hT, hres⟩ := hex
  obtain ⟨blocks, hsum, hcost⟩ := (fits_iff _ _ p T 0 0 s).mp hT
  obtain ⟨α, β, hsplit⟩ := split blocks hcost
  let u : Fin s × Fin 2 → K := fun j => (pairEquiv basis bit hbit).symm (fun x => α j x.succ)
  let f : Fin s × Fin 2 → (K →ₗ[ZMod 2] ZMod 2) := fun j =>
    basis.constr (ZMod 2) (fun y => β j y.succ)
  have hu : ∀ j x, bit (u j * basis x) = α j x.succ := by
    intro j x
    have h := congrFun ((pairEquiv basis bit hbit).apply_symm_apply (fun x => α j x.succ)) x
    rw [mul_comm]
    exact h
  have hf : ∀ j y, f j (basis y) = β j y.succ := by
    intro j y
    simp [f]
  refine ⟨u, f, fun z hz => ?_⟩
  have hz0 : z ≠ 0 := fun h => hZ (h ▸ hz)
  obtain ⟨S, hS⟩ := hres z hz
  have hrank := (fits_one _ 0 0 (k / 2)).mp hS
  obtain ⟨U, hU⟩ := hsplit (Finset.univ.filter (fun h => ∑ i ∈ S, h i = 1))
  have hA : anchor 0 0 (Matrix.of fun a b => b2z (resid basis bit T S z a b)) =
      (Matrix.of fun x y => bit (z * pt basis x * pt basis y)) +
        ∑ j ∈ U ×ˢ (Finset.univ : Finset (Fin 2)), Matrix.vecMulVec (α j) (β j) := by
    rw [resid_matrix, ← hU]
    congr 1
    simp only [hsum]
    rw [Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [← Finset.sum_smul]
    rcases zmod2_cases (∑ i ∈ S, h i) with e | e <;> simp [e]
  have hmat : anchor 0 0 (Matrix.of fun a b => b2z (resid basis bit T S z a b)) =
      pairAnchor (pairMatrix basis bit (Lmap z u f (U ×ˢ (Finset.univ : Finset (Fin 2))))) := by
    ext x y
    refine Fin.cases ?_ (fun x => Fin.cases ?_ (fun y => ?_) y) x
    · rw [anchor_row]
      rfl
    · rw [anchor_col, pairAnchor_zero_right]
    · rw [hA, pairAnchor_succ_succ, pairMatrix, Lmap_entry]
      simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.of_apply, Matrix.vecMulVec_apply,
        hu, hf, pt, Fin.cases_succ]
  rw [hmat, rank_iff basis bit hbit odd, sing_iff z hz0] at hrank
  rw [compress] at hrank
  exact (comb _ (minorSum_empty _)).mp ⟨U, hrank⟩

private theorem backward (basis : Basis (Fin k) (ZMod 2) K) (bit : K →ₗ[ZMod 2] ZMod 2)
    (hbit : bit ≠ 0) (odd : k % 2 = 1) (s : ℕ) (Z : Finset K) (hZ : (0 : K) ∉ Z)
    (hex : ∃ (u : Fin s × Fin 2 → K) (f : Fin s × Fin 2 → (K →ₗ[ZMod 2] ZMod 2)),
      ∀ z ∈ Z, ∃ U : Finset (Fin s), U.Nonempty ∧
        minorSum (Matrix.of fun i j => f i (z⁻¹ * u j)) U ≠ 0) :
    ∃ (p : ℕ) (T : Fin p → Fin (k + 1) → Fin (k + 1) → Bool),
      Fits (k + 1) (k + 1) p T s ∧ ∀ z ∈ Z, ∃ S : Finset (Fin p),
        Fits (k + 1) (k + 1) 1 (fun _ => resid basis bit T S z) (k / 2) := by
  obtain ⟨u, f, hyp⟩ := hex
  let P : Fin s → Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod 2) := fun i =>
    ∑ c : Fin 2, Matrix.vecMulVec (fun x => bit (u (i, c) * pt basis x))
      (fun y => f (i, c) (pt basis y))
  have hP0 : ∀ i y, P i 0 y = 0 := by
    intro i y
    simp [P, Matrix.vecMulVec_apply, pt]
  have hP0' : ∀ i x, P i x 0 = 0 := by
    intro i x
    simp [P, Matrix.vecMulVec_apply, pt]
  have hPr : ∀ i, (P i).rank ≤ 2 := by
    intro i
    refine (matrix_rank_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun c _ => Matrix.rank_vecMulVec_le _ _).trans ?_
    simp
  refine ⟨s, fun i x y => decide (P i x y ≠ 0), pieces_fit 0 0 P hPr hP0 hP0', fun z hz => ?_⟩
  have hz0 : z ≠ 0 := fun h => hZ (h ▸ hz)
  obtain ⟨U, hU⟩ := (comb _ (minorSum_empty (Matrix.of fun i j => f i (z⁻¹ * u j)))).mpr (hyp z hz)
  rw [← compress, ← sing_iff z hz0, ← rank_iff basis bit hbit odd] at hU
  refine ⟨U, (fits_one _ 0 0 (k / 2)).mpr ?_⟩
  have hmat : anchor 0 0 (Matrix.of fun a b =>
      b2z (resid basis bit (fun i x y => decide (P i x y ≠ 0)) U z a b)) =
      pairAnchor (pairMatrix basis bit (Lmap z u f (U ×ˢ (Finset.univ : Finset (Fin 2))))) := by
    have hanch : ∀ i, anchor 0 0 (Matrix.of fun a b => b2z (decide (P i a b ≠ 0))) = P i := by
      intro i
      ext a b
      simp only [anchor, Matrix.of_apply, b2z_ne, hP0, hP0', add_zero]
    rw [resid_matrix]
    simp only [hanch]
    ext x y
    rw [pairAnchor_pairMatrix_apply, Lmap_entry, Finset.sum_product]
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.of_apply, Matrix.vecMulVec_apply, P, pt]
  rw [hmat]
  exact hU

private theorem final (basis : Basis (Fin k) (ZMod 2) K) (bit : K →ₗ[ZMod 2] ZMod 2)
    (hbit : bit ≠ 0) (odd : k % 2 = 1) (s : ℕ) (Z : Finset K) (hZ : (0 : K) ∉ Z) :
    (∃ (p : ℕ) (T : Fin p → Fin (k + 1) → Fin (k + 1) → Bool),
      Fits (k + 1) (k + 1) p T s ∧ ∀ z ∈ Z, ∃ S : Finset (Fin p),
        Fits (k + 1) (k + 1) 1 (fun _ => resid basis bit T S z) (k / 2)) ↔
    ∃ (u : Fin s × Fin 2 → K) (f : Fin s × Fin 2 → (K →ₗ[ZMod 2] ZMod 2)),
      ∀ z ∈ Z, ∃ U : Finset (Fin s), U.Nonempty ∧
        minorSum (Matrix.of fun i j => f i (z⁻¹ * u j)) U ≠ 0 :=
  ⟨forward basis bit hbit odd s Z hZ, backward basis bit hbit odd s Z hZ⟩

end Assembly


theorem bridge_29768 : (
let nonlinear := fun (g : PEqualNP.CircuitLowerBounds.Gate) =>
  (g.inputs.length == 2) &&
  xor (xor (g.op.eval [false, false]) (g.op.eval [false, true]))
      (xor (g.op.eval [true, false]) (g.op.eval [true, true]))
let depths := fun (width : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit) =>
  C.gates.foldl (fun (ds : List ℕ) g =>
    ds ++ [(g.inputs.map (fun a => ds.getD a 0)).foldr max 0 + (nonlinear g).toNat])
    (List.replicate width 0)
let fits := fun (n m q : ℕ) (G : Fin q → Fin n → Fin m → Bool) (t : ℕ) =>
  ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin q → ℕ),
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+m) C ∧
    (∀ g ∈ C.gates, g.inputs.length ≤ 2) ∧ C.gates.countP nonlinear ≤ t ∧
    ∀ j : Fin q, (depths (n+m) C).getD (tap j) 0 ≤ 1 ∧
      PEqualNP.Represents.Represents (G j) ⟨C.gates, tap j⟩

let F := ZMod 2
∀ (K : Type) [Field K] [Algebra F K] [FiniteDimensional F K]
    (k : ℕ) (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F), bit ≠ 0 →
  let n := k+1
  let point : Fin n → K := Fin.cases 0 basis
  let mult := fun (z : K) (x y : Fin n) => decide (bit (z * point x * point y) ≠ 0)
  let residual := fun {g : ℕ} (T : Fin g → Fin n → Fin n → Bool) (S : Finset (Fin g))
      (z : K) (x y : Fin n) => xor (mult z x y) (((S.filter (fun i => T i x y)).card % 2) == 1)

  k % 2 = 1 → ∀ (s : ℕ) (Z : Finset K), (0 : K) ∉ Z →
    ((∃ (p : ℕ) (T : Fin p → Fin n → Fin n → Bool),
      fits n n p T s ∧ ∀ z ∈ Z, ∃ S : Finset (Fin p),
        fits n n 1 (fun _ => residual T S z) (k/2)) ↔
    ∃ (u : Fin s × Fin 2 → K) (f : Fin s × Fin 2 → (K →ₗ[F] F)),
      ∀ z ∈ Z,
        let H : Matrix (Fin s × Fin 2) (Fin s × Fin 2) F := fun i j => f i (z⁻¹ * u j)
        let sub := fun (J : Finset (Fin s × Fin 2)) =>
          Matrix.submatrix H (fun i : ↥J => i.val) (fun j : ↥J => j.val)
        ∃ U : Finset (Fin s), U.Nonempty ∧
          (∑ J ∈ ((Finset.univ : Finset (Fin s × Fin 2)).powerset.filter
            (fun J => J.image Prod.fst = U)), Matrix.det (sub J)) ≠ 0)
) := by
  intro nonlinear depths fits F K _ _ _ k basis bit hbit n point mult residual odd s Z hZ
  exact final basis bit hbit odd s Z hZ

end PEqualNP.Outside.L_meta_60751_aux.M29768

namespace PEqualNP.Outside.L_meta_60751_aux

open Finset

private abbrev V4 := Fin 4 → ZMod 2

private def Q4z (v : V4) : ZMod 2 :=
  v 0 + v 3 + v 0 * v 3 + v 1 * v 2

private def Q4 (v : V4) : Bool :=
  Q4z v == 1

private def b2z (b : Bool) : ZMod 2 := if b then 1 else 0

private def z2b (x : ZMod 2) : Bool := x == 1

private theorem zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x; decide

private theorem Q4_eq_true_iff (v : V4) : Q4 v = true ↔ Q4z v = 1 := by
  simp only [Q4, beq_iff_eq]

private theorem Q4_eq_false_iff (v : V4) : Q4 v = false ↔ Q4z v = 0 := by
  simp only [Q4]
  rcases zmod2_cases (Q4z v) with h | h <;> simp [h]

private theorem Q4z_eq_iff (u v : V4) : Q4z u = Q4z v ↔ Q4 u = Q4 v := by
  rcases zmod2_cases (Q4z u) with hu | hu <;>
  rcases zmod2_cases (Q4z v) with hv | hv <;>
  simp [Q4, hu, hv]

private theorem char_two {R : Type} [Ring R] [Algebra (ZMod 2) R] (x : R) : x + x = 0 := by
  have h2 : (1 : ZMod 2) + 1 = 0 := rfl
  calc x + x = (1 : ZMod 2) • x + (1 : ZMod 2) • x := by simp
    _ = ((1 : ZMod 2) + 1) • x := by rw [← add_smul]
    _ = (0 : ZMod 2) • x := by rw [h2]
    _ = 0 := zero_smul _ _

private theorem sub_eq_add_char2 {R : Type} [Ring R] [Algebra (ZMod 2) R] (a b : R) :
    a - b = a + b := by
  have h := char_two b
  calc a - b = a - b + (b + b) := by rw [h, add_zero]
    _ = (a - b + b) + b := by rw [add_assoc]
    _ = a + b := by rw [sub_add_cancel]

private theorem add_sq_char2 {R : Type} [CommRing R] [Algebra (ZMod 2) R] (a b : R) :
    (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
  calc (a + b) ^ 2 = a ^ 2 + (a * b + a * b) + b ^ 2 := by ring
    _ = a ^ 2 + 0 + b ^ 2 := by rw [char_two (a * b)]
    _ = a ^ 2 + b ^ 2 := by rw [add_zero]

private theorem sum_sq_char2 {ι : Type} [DecidableEq ι] {R : Type} [CommRing R]
    [Algebra (ZMod 2) R] (s : Finset ι) (f : ι → R) :
    (∑ i ∈ s, f i) ^ 2 = ∑ i ∈ s, (f i) ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq_char2, ih]

private theorem smul_sq_char2 {R : Type} [CommRing R] [Algebra (ZMod 2) R]
    (c : ZMod 2) (x : R) : (c • x) ^ 2 = c • (x ^ 2) := by
  rcases zmod2_cases c with rfl | rfl <;> simp

private def decF4 (n : Fin 16) : V4 :=
  ![b2z ((n.val / 8) % 2 == 1), b2z ((n.val / 4) % 2 == 1),
    b2z ((n.val / 2) % 2 == 1), b2z (n.val % 2 == 1)]

private def encF4 (v : V4) : Fin 16 :=
  ⟨(z2b (v 0)).toNat * 8 + (z2b (v 1)).toNat * 4 + (z2b (v 2)).toNat * 2 + (z2b (v 3)).toNat, by
    cases (z2b (v 0)) <;> cases (z2b (v 1)) <;> cases (z2b (v 2)) <;> cases (z2b (v 3)) <;> decide⟩

private theorem decF4_encF4_vec :
    ∀ a b c d : ZMod 2, decF4 (encF4 ![a, b, c, d]) = ![a, b, c, d] := by
  decide

private theorem decF4_encF4 (v : V4) : decF4 (encF4 v) = v := by
  have hv : v = ![v 0, v 1, v 2, v 3] := by ext j; fin_cases j <;> rfl
  conv_lhs => rw [hv]
  conv_rhs => rw [hv]
  exact decF4_encF4_vec (v 0) (v 1) (v 2) (v 3)

private theorem encF4_decF4 (n : Fin 16) : encF4 (decF4 n) = n := by
  revert n; decide

private theorem Q4_card_fin16 :
    ((Finset.univ : Finset (Fin 16)).filter (fun n => Q4 (decF4 n) = true)).card = 10 := by
  decide

private theorem Q4_card_true :
    ((Finset.univ : Finset V4).filter (fun v => Q4 v = true)).card = 10 := by
  rw [← Q4_card_fin16]
  refine Finset.card_bij (fun v _ => encF4 v) ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    rwa [decF4_encF4]
  · intro v1 _ v2 _ h
    have := congrArg decF4 h
    rwa [decF4_encF4, decF4_encF4] at this
  · intro n hn
    refine ⟨decF4 n, ?_, encF4_decF4 n⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn ⊢
    exact hn

private theorem Q4_zero : Q4 (0 : V4) = false := by
  have h : (0 : V4) = decF4 0 := by ext j; fin_cases j <;> decide
  rw [h]; decide

private theorem Q4_exists_zero_fin16 :
    ∀ a : Fin 16, a ≠ 0 → ∃ b : Fin 16, b ≠ 0 ∧
      (∑ i : Fin 4, decF4 a i * decF4 b i) = 0 ∧ Q4 (decF4 b) = false := by
  decide

private theorem Q4_exists_zero_in_hyperplane (φ : V4) (hφ : φ ≠ 0) :
    ∃ w : V4, w ≠ 0 ∧ (∑ i : Fin 4, φ i * w i) = 0 ∧ Q4 w = false := by
  have ha : encF4 φ ≠ 0 := by
    intro h0
    apply hφ
    rw [← decF4_encF4 φ, h0]
    ext j; fin_cases j <;> decide
  obtain ⟨b, hb0, hdot, hQ⟩ := Q4_exists_zero_fin16 (encF4 φ) ha
  refine ⟨decF4 b, ?_, ?_, hQ⟩
  · intro hw0
    apply hb0
    rw [← encF4_decF4 b, hw0]
    decide
  · rwa [decF4_encF4] at hdot

private theorem Q4_no_plane_fin16 :
    ∀ a b : Fin 16, a ≠ 0 → b ≠ 0 → a ≠ b →
      Q4 (decF4 a) = false → Q4 (decF4 b) = false → Q4 (decF4 a + decF4 b) = true := by
  decide

private theorem Q4_no_plane_in_zeros (v1 v2 : V4)
    (h1 : v1 ≠ 0) (h2 : v2 ≠ 0) (h12 : v1 ≠ v2)
    (hq1 : Q4 v1 = false) (hq2 : Q4 v2 = false) : Q4 (v1 + v2) = true := by
  have ha : encF4 v1 ≠ 0 := by
    intro h; apply h1; rw [← decF4_encF4 v1, h]; ext j; fin_cases j <;> decide
  have hb : encF4 v2 ≠ 0 := by
    intro h; apply h2; rw [← decF4_encF4 v2, h]; ext j; fin_cases j <;> decide
  have hab : encF4 v1 ≠ encF4 v2 := by
    intro h; apply h12; have := congrArg decF4 h; rwa [decF4_encF4, decF4_encF4] at this
  have h := Q4_no_plane_fin16 (encF4 v1) (encF4 v2) ha hb hab
    (by rwa [decF4_encF4]) (by rwa [decF4_encF4])
  rwa [decF4_encF4, decF4_encF4] at h

private theorem Q4_nondeg_fin16 :
    ∀ a : Fin 16, (∀ b : Fin 16, Q4 (decF4 b + decF4 a) = Q4 (decF4 b)) → a = 0 := by
  decide

private theorem Q4_nondeg (u : V4) (hu : ∀ v : V4, Q4 (v + u) = Q4 v) : u = 0 := by
  have ha : encF4 u = 0 := by
    apply Q4_nondeg_fin16
    intro b
    have := hu (decF4 b)
    rwa [decF4_encF4]
  rw [← decF4_encF4 u, ha]
  ext j; fin_cases j <;> decide

private def BQ (u v : V4) : ZMod 2 :=
  u 0 * v 3 + u 3 * v 0 + u 1 * v 2 + u 2 * v 1

private theorem Q4z_add_fin16 :
    ∀ a b : Fin 16, Q4z (decF4 a + decF4 b) + Q4z (decF4 a) + Q4z (decF4 b) =
      BQ (decF4 a) (decF4 b) := by
  decide

private theorem Q4z_add (u v : V4) : Q4z (u + v) + Q4z u + Q4z v = BQ u v := by
  have h := Q4z_add_fin16 (encF4 u) (encF4 v)
  rwa [decF4_encF4, decF4_encF4] at h

private def det4 {R : Type} [CommRing R] (v : Fin 4 → R) : R :=
  v 0 * v 3 + v 1 * v 2

private def z5 : Fin 5 → V4
  | 0 => ![0, 0, 1, 0]
  | 1 => ![0, 1, 0, 0]
  | 2 => ![0, 1, 1, 1]
  | 3 => ![1, 1, 1, 0]
  | 4 => ![1, 1, 1, 1]

private theorem z5_inj : Function.Injective z5 := by
  intro i j hij
  revert i j hij
  decide

private theorem z5_ne_zero (i : Fin 5) : z5 i ≠ 0 := by
  revert i; decide

private theorem z5_Q4 (i : Fin 5) : Q4 (z5 i) = false := by
  revert i; decide

private theorem z5_spec_fin16 :
    ∀ n : Fin 16, n ≠ 0 → Q4 (decF4 n) = false → ∃ i : Fin 5, z5 i = decF4 n := by
  decide

private theorem z5_spec (v : V4) (hv0 : v ≠ 0) (hvQ : Q4 v = false) :
    ∃ i : Fin 5, z5 i = v := by
  have hn0 : encF4 v ≠ 0 := by
    intro h; apply hv0; rw [← decF4_encF4 v, h]; ext j; fin_cases j <;> decide
  obtain ⟨i, hi⟩ := z5_spec_fin16 (encF4 v) hn0 (by rwa [decF4_encF4])
  exact ⟨i, by rwa [decF4_encF4] at hi⟩

private theorem z5_sum_zero : ∑ i : Fin 5, z5 i = 0 := by
  ext j; fin_cases j <;> decide

private theorem z5_four_eq : z5 4 = z5 0 + z5 1 + z5 2 + z5 3 := by
  ext j; fin_cases j <;> decide

private theorem z5_det (i : Fin 5) :
    det4 (z5 i) = if (i = 2 ∨ i = 3) then 1 else 0 := by
  revert i; decide

private theorem std_e0 : (Pi.single 0 1 : V4) = z5 0 + z5 1 + z5 3 := by
  ext j; fin_cases j <;> decide

private theorem std_e1 : (Pi.single 1 1 : V4) = z5 1 := by
  ext j; fin_cases j <;> decide

private theorem std_e2 : (Pi.single 2 1 : V4) = z5 0 := by
  ext j; fin_cases j <;> decide

private theorem std_e3 : (Pi.single 3 1 : V4) = z5 0 + z5 1 + z5 2 := by
  ext j; fin_cases j <;> decide

private theorem v4_lin_eq_of_z5 {f g : V4 →ₗ[ZMod 2] V4}
    (h : ∀ i : Fin 5, f (z5 i) = g (z5 i)) : f = g := by
  have he : ∀ j : Fin 4, f (Pi.single j 1) = g (Pi.single j 1) := by
    intro j
    fin_cases j
    · change f (Pi.single 0 1) = g (Pi.single 0 1)
      rw [std_e0, map_add, map_add, map_add, map_add, h 0, h 1, h 3]
    · change f (Pi.single 1 1) = g (Pi.single 1 1)
      rw [std_e1, h 1]
    · change f (Pi.single 2 1) = g (Pi.single 2 1)
      rw [std_e2, h 0]
    · change f (Pi.single 3 1) = g (Pi.single 3 1)
      rw [std_e3, map_add, map_add, map_add, map_add, h 0, h 1, h 2]
  apply LinearMap.ext
  intro v
  have hv : v = ∑ k : Fin 4, v k • (Pi.single k 1 : V4) := by
    ext r; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  conv_rhs => rw [hv]
  simp only [map_sum, map_smul, he]

private def isoCol (σ : Equiv.Perm (Fin 5)) : Fin 4 → V4
  | 0 => z5 (σ 0) + z5 (σ 1) + z5 (σ 3)
  | 1 => z5 (σ 1)
  | 2 => z5 (σ 0)
  | 3 => z5 (σ 0) + z5 (σ 1) + z5 (σ 2)

private def isoMat (σ : Equiv.Perm (Fin 5)) : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  fun i j => isoCol σ j i

private theorem isoMat_mulVec_single (σ : Equiv.Perm (Fin 5)) (j : Fin 4) :
    (isoMat σ).mulVec (Pi.single j 1) = isoCol σ j := by
  ext i
  simp [isoMat, Matrix.mulVec, dotProduct, Pi.single_apply]

private theorem isoMat_mulVec_z5 (σ : Equiv.Perm (Fin 5)) (i : Fin 5) :
    (isoMat σ).mulVec (z5 i) = z5 (σ i) := by
  fin_cases i
  · change (isoMat σ).mulVec (z5 0) = z5 (σ 0)
    rw [← std_e2, isoMat_mulVec_single]; rfl
  · change (isoMat σ).mulVec (z5 1) = z5 (σ 1)
    rw [← std_e1, isoMat_mulVec_single]; rfl
  · change (isoMat σ).mulVec (z5 2) = z5 (σ 2)
    have h2 : z5 2 = (Pi.single 3 1 : V4) + Pi.single 2 1 + Pi.single 1 1 := by
      ext r; fin_cases r <;> decide
    rw [h2, Matrix.mulVec_add, Matrix.mulVec_add,
        isoMat_mulVec_single, isoMat_mulVec_single, isoMat_mulVec_single]
    ext r
    simp only [isoCol, Pi.add_apply]
    have h1 := char_two (z5 (σ 0) r)
    have h2' := char_two (z5 (σ 1) r)
    calc z5 (σ 0) r + z5 (σ 1) r + z5 (σ 2) r + z5 (σ 0) r + z5 (σ 1) r
        = (z5 (σ 0) r + z5 (σ 0) r) + (z5 (σ 1) r + z5 (σ 1) r) + z5 (σ 2) r := by ring
      _ = z5 (σ 2) r := by rw [h1, h2', zero_add, zero_add]
  · change (isoMat σ).mulVec (z5 3) = z5 (σ 3)
    have h3 : z5 3 = (Pi.single 0 1 : V4) + Pi.single 2 1 + Pi.single 1 1 := by
      ext r; fin_cases r <;> decide
    rw [h3, Matrix.mulVec_add, Matrix.mulVec_add,
        isoMat_mulVec_single, isoMat_mulVec_single, isoMat_mulVec_single]
    ext r
    simp only [isoCol, Pi.add_apply]
    have h1 := char_two (z5 (σ 0) r)
    have h2' := char_two (z5 (σ 1) r)
    calc z5 (σ 0) r + z5 (σ 1) r + z5 (σ 3) r + z5 (σ 0) r + z5 (σ 1) r
        = (z5 (σ 0) r + z5 (σ 0) r) + (z5 (σ 1) r + z5 (σ 1) r) + z5 (σ 3) r := by ring
      _ = z5 (σ 3) r := by rw [h1, h2', zero_add, zero_add]
  · change (isoMat σ).mulVec (z5 4) = z5 (σ 4)
    have hsum : ∑ j : Fin 5, z5 (σ j) = 0 := by
      rw [Equiv.sum_comp σ z5, z5_sum_zero]
    have h4eq : z5 (σ 0) + z5 (σ 1) + z5 (σ 2) + z5 (σ 3) = z5 (σ 4) := by
      have h5 : z5 (σ 0) + z5 (σ 1) + z5 (σ 2) + z5 (σ 3) + z5 (σ 4) = 0 := by
        simpa [Fin.sum_univ_five, add_assoc] using hsum
      ext r
      have hr : z5 (σ 0) r + z5 (σ 1) r + z5 (σ 2) r + z5 (σ 3) r + z5 (σ 4) r = 0 := by
        have := congrFun h5 r; simpa [Pi.add_apply] using this
      have hc := char_two (z5 (σ 4) r)
      calc z5 (σ 0) r + z5 (σ 1) r + z5 (σ 2) r + z5 (σ 3) r
          = z5 (σ 0) r + z5 (σ 1) r + z5 (σ 2) r + z5 (σ 3) r + (z5 (σ 4) r + z5 (σ 4) r) := by
              rw [hc, add_zero]
        _ = (z5 (σ 0) r + z5 (σ 1) r + z5 (σ 2) r + z5 (σ 3) r + z5 (σ 4) r) + z5 (σ 4) r := by
              ring
        _ = z5 (σ 4) r := by rw [hr, zero_add]
    have h0 := isoMat_mulVec_z5 σ 0
    have h1 := isoMat_mulVec_z5 σ 1
    have h2 := isoMat_mulVec_z5 σ 2
    have h3 := isoMat_mulVec_z5 σ 3
    rw [z5_four_eq, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add,
        h0, h1, h2, h3, h4eq]

private theorem isoMat_mul (σ τ : Equiv.Perm (Fin 5)) :
    isoMat (σ * τ) = isoMat σ * isoMat τ := by
  have hlin : Matrix.toLin' (isoMat (σ * τ)) = Matrix.toLin' (isoMat σ * isoMat τ) := by
    apply v4_lin_eq_of_z5
    intro i
    simp only [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, Equiv.Perm.mul_apply,
      isoMat_mulVec_z5]
  exact Matrix.toLin'.injective hlin

private theorem isoMat_one : isoMat 1 = 1 := by
  have hlin : Matrix.toLin' (isoMat 1) = Matrix.toLin' (1 : Matrix (Fin 4) (Fin 4) (ZMod 2)) := by
    apply v4_lin_eq_of_z5
    intro i
    simp [Matrix.toLin'_apply, isoMat_mulVec_z5]
  exact Matrix.toLin'.injective hlin

private theorem isoMat_inj : Function.Injective isoMat := by
  intro σ τ h
  apply Equiv.ext
  intro i
  apply z5_inj
  rw [← isoMat_mulVec_z5 σ i, ← isoMat_mulVec_z5 τ i, h]

private theorem isoMat_swap_Q4_fin16 :
    ∀ (a b : Fin 5) (n : Fin 16),
      Q4 ((isoMat (Equiv.swap a b)).mulVec (decF4 n)) = Q4 (decF4 n) := by
  decide

private theorem isoMat_Q4 (σ : Equiv.Perm (Fin 5)) (v : V4) :
    Q4 ((isoMat σ).mulVec v) = Q4 v := by
  revert v
  induction σ using Equiv.Perm.swap_induction_on with
  | one =>
    intro v
    rw [isoMat_one, Matrix.one_mulVec]
  | swap_mul f x y hxy ih =>
    intro v
    rw [isoMat_mul, ← Matrix.mulVec_mulVec]
    have hsw := isoMat_swap_Q4_fin16 x y (encF4 ((isoMat f).mulVec v))
    rw [decF4_encF4] at hsw
    rw [hsw, ih v]

private theorem isoMat_Q4z (σ : Equiv.Perm (Fin 5)) (v : V4) :
    Q4z ((isoMat σ).mulVec v) = Q4z v :=
  (Q4z_eq_iff _ _).mpr (isoMat_Q4 σ v)

private theorem iso_exists_perm (Φ : V4 →ₗ[ZMod 2] V4) (hΦ : ∀ v, Q4 (Φ v) = Q4 v) :
    ∃! σ : Equiv.Perm (Fin 5), Φ = Matrix.toLin' (isoMat σ) := by
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    apply Q4_nondeg
    intro v
    rw [← hΦ (v + u), map_add, hu, add_zero, hΦ v]
  have hmem : ∀ i : Fin 5, ∃ j : Fin 5, z5 j = Φ (z5 i) := by
    intro i
    apply z5_spec
    · intro h0
      exact z5_ne_zero i (hΦ_inj (by rw [h0, map_zero]))
    · rw [hΦ, z5_Q4]
  choose f hf using hmem
  have hf_inj : Function.Injective f := by
    intro i j hij
    apply z5_inj
    apply hΦ_inj
    rw [← hf i, ← hf j, hij]
  let σ : Equiv.Perm (Fin 5) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  refine ⟨σ, ?_, ?_⟩
  · apply v4_lin_eq_of_z5
    intro i
    rw [Matrix.toLin'_apply, isoMat_mulVec_z5]
    exact (hf i).symm
  · intro τ hτ
    apply isoMat_inj
    apply Matrix.toLin'.injective
    have h1 : Φ = Matrix.toLin' (isoMat σ) := by
      apply v4_lin_eq_of_z5
      intro i
      rw [Matrix.toLin'_apply, isoMat_mulVec_z5]
      exact (hf i).symm
    exact hτ.symm.trans h1

private def matAct {R : Type} [CommRing R] [Algebra (ZMod 2) R]
    (M : Matrix (Fin 4) (Fin 4) (ZMod 2)) (A : Fin 4 → R) : Fin 4 → R :=
  fun i => ∑ j : Fin 4, M i j • A j

private theorem matAct_mul {R : Type} [CommRing R] [Algebra (ZMod 2) R]
    (M N : Matrix (Fin 4) (Fin 4) (ZMod 2)) (A : Fin 4 → R) :
    matAct (M * N) A = matAct M (matAct N A) := by
  ext i
  simp only [matAct, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]

private theorem matAct_one {R : Type} [CommRing R] [Algebra (ZMod 2) R] (A : Fin 4 → R) :
    matAct 1 A = A := by
  ext i
  simp [matAct, Matrix.one_apply]

private def sqVec (M : Matrix (Fin 4) (Fin 4) (ZMod 2)) : V4 :=
  fun j => M 0 j * M 3 j + M 1 j * M 2 j

private theorem isoMat_BQ (σ : Equiv.Perm (Fin 5)) (j k : Fin 4) :
    isoMat σ 0 j * isoMat σ 3 k + isoMat σ 3 j * isoMat σ 0 k +
      isoMat σ 1 j * isoMat σ 2 k + isoMat σ 2 j * isoMat σ 1 k =
    BQ (Pi.single j 1) (Pi.single k 1) := by
  have h1 : BQ ((isoMat σ).mulVec (Pi.single j 1)) ((isoMat σ).mulVec (Pi.single k 1)) =
      BQ (Pi.single j 1) (Pi.single k 1) := by
    rw [← Q4z_add, ← Q4z_add, ← Matrix.mulVec_add, isoMat_Q4z, isoMat_Q4z, isoMat_Q4z]
  have hcol : ∀ r s : Fin 4, (isoMat σ).mulVec (Pi.single r 1) s = isoMat σ s r := by
    intro r s
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  simpa only [BQ, hcol] using h1

private theorem BQ_single (j k : Fin 4) :
    BQ (Pi.single j 1) (Pi.single k 1) =
      if (j = 0 ∧ k = 3) ∨ (j = 3 ∧ k = 0) ∨ (j = 1 ∧ k = 2) ∨ (j = 2 ∧ k = 1)
      then 1 else 0 := by
  revert j k; decide

private theorem det4_matAct {R : Type} [CommRing R] [Algebra (ZMod 2) R]
    (σ : Equiv.Perm (Fin 5)) (A : Fin 4 → R) :
    det4 (matAct (isoMat σ) A) =
      det4 A + (∑ j : Fin 4, sqVec (isoMat σ) j • A j) ^ 2 := by
  let M := isoMat σ
  have hbq : ∀ j k : Fin 4,
      (M 0 j * M 3 k + M 3 j * M 0 k + M 1 j * M 2 k + M 2 j * M 1 k) =
        if (j = 0 ∧ k = 3) ∨ (j = 3 ∧ k = 0) ∨ (j = 1 ∧ k = 2) ∨ (j = 2 ∧ k = 1)
        then 1 else 0 := by
    intro j k
    rw [← BQ_single j k]
    exact isoMat_BQ σ j k
  have h01 : M 0 0 * M 3 1 + M 3 0 * M 0 1 + M 1 0 * M 2 1 + M 2 0 * M 1 1 = 0 := by
    simpa using hbq 0 1
  have h02 : M 0 0 * M 3 2 + M 3 0 * M 0 2 + M 1 0 * M 2 2 + M 2 0 * M 1 2 = 0 := by
    simpa using hbq 0 2
  have h03 : M 0 0 * M 3 3 + M 3 0 * M 0 3 + M 1 0 * M 2 3 + M 2 0 * M 1 3 = 1 := by
    simpa using hbq 0 3
  have h12 : M 0 1 * M 3 2 + M 3 1 * M 0 2 + M 1 1 * M 2 2 + M 2 1 * M 1 2 = 1 := by
    simpa using hbq 1 2
  have h13 : M 0 1 * M 3 3 + M 3 1 * M 0 3 + M 1 1 * M 2 3 + M 2 1 * M 1 3 = 0 := by
    simpa using hbq 1 3
  have h23 : M 0 2 * M 3 3 + M 3 2 * M 0 3 + M 1 2 * M 2 3 + M 2 2 * M 1 3 = 0 := by
    simpa using hbq 2 3
  have hsmul_mul : ∀ (c d : ZMod 2) (x y : R), (c • x) * (d • y) = (c * d) • (x * y) := by
    intro c d x y; rw [smul_mul_smul_comm]
  have hrhs : (∑ j : Fin 4, sqVec M j • A j) ^ 2 =
      sqVec M 0 • (A 0 * A 0) + sqVec M 1 • (A 1 * A 1) +
      sqVec M 2 • (A 2 * A 2) + sqVec M 3 • (A 3 * A 3) := by
    rw [sum_sq_char2, Fin.sum_univ_four]
    simp only [smul_sq_char2]
    simp only [sq]
  rw [hrhs]
  simp only [det4, matAct, Fin.sum_univ_four]
  have hexp :
      (M 0 0 • A 0 + M 0 1 • A 1 + M 0 2 • A 2 + M 0 3 • A 3) *
        (M 3 0 • A 0 + M 3 1 • A 1 + M 3 2 • A 2 + M 3 3 • A 3) +
      (M 1 0 • A 0 + M 1 1 • A 1 + M 1 2 • A 2 + M 1 3 • A 3) *
        (M 2 0 • A 0 + M 2 1 • A 1 + M 2 2 • A 2 + M 2 3 • A 3) =
      (M 0 0 * M 3 0 + M 1 0 * M 2 0) • (A 0 * A 0) +
      (M 0 1 * M 3 1 + M 1 1 * M 2 1) • (A 1 * A 1) +
      (M 0 2 * M 3 2 + M 1 2 * M 2 2) • (A 2 * A 2) +
      (M 0 3 * M 3 3 + M 1 3 * M 2 3) • (A 3 * A 3) +
      (M 0 0 * M 3 1 + M 3 0 * M 0 1 + M 1 0 * M 2 1 + M 2 0 * M 1 1) • (A 0 * A 1) +
      (M 0 0 * M 3 2 + M 3 0 * M 0 2 + M 1 0 * M 2 2 + M 2 0 * M 1 2) • (A 0 * A 2) +
      (M 0 0 * M 3 3 + M 3 0 * M 0 3 + M 1 0 * M 2 3 + M 2 0 * M 1 3) • (A 0 * A 3) +
      (M 0 1 * M 3 2 + M 3 1 * M 0 2 + M 1 1 * M 2 2 + M 2 1 * M 1 2) • (A 1 * A 2) +
      (M 0 1 * M 3 3 + M 3 1 * M 0 3 + M 1 1 * M 2 3 + M 2 1 * M 1 3) • (A 1 * A 3) +
      (M 0 2 * M 3 3 + M 3 2 * M 0 3 + M 1 2 * M 2 3 + M 2 2 * M 1 3) • (A 2 * A 3) := by
    simp only [add_smul, ← hsmul_mul]
    ring
  rw [hexp, h01, h02, h03, h12, h13, h23]
  simp only [zero_smul, one_smul, sqVec]
  ring

private def isStab23 (σ : Equiv.Perm (Fin 5)) : Prop :=
  (σ 2 = 2 ∨ σ 2 = 3) ∧ (σ 3 = 2 ∨ σ 3 = 3)

private instance : DecidablePred isStab23 := fun σ => by
  unfold isStab23; infer_instance

private theorem sqVec_isoMat_eq_zero_iff (σ : Equiv.Perm (Fin 5)) :
    sqVec (isoMat σ) = 0 ↔ isStab23 σ := by
  have hdet_v : ∀ v : V4,
      det4 ((isoMat σ).mulVec v) = det4 v + ∑ j : Fin 4, sqVec (isoMat σ) j * v j := by
    intro v
    have h := det4_matAct (R := ZMod 2) σ v
    have hact : matAct (isoMat σ) v = (isoMat σ).mulVec v := by
      ext i; simp [matAct, Matrix.mulVec, dotProduct]
    rw [hact] at h
    have hsq : (∑ j : Fin 4, sqVec (isoMat σ) j • v j) ^ 2 =
        ∑ j : Fin 4, sqVec (isoMat σ) j * v j := by
      have hz2 : ∀ x : ZMod 2, x ^ 2 = x := by decide
      rw [hz2]; rfl
    rwa [hsq] at h
  constructor
  · intro h0
    have hpres : ∀ i : Fin 5, det4 (z5 (σ i)) = det4 (z5 i) := by
      intro i
      rw [← isoMat_mulVec_z5 σ i, hdet_v, h0]
      simp
    have h2 := hpres 2
    have h3 := hpres 3
    rw [z5_det, z5_det] at h2 h3
    simp only [true_or, or_true, ↓reduceIte] at h2 h3
    constructor
    · by_contra hc; simp [hc] at h2
    · by_contra hc; simp [hc] at h3
  · rintro ⟨h2, h3⟩
    have hiff : ∀ i : Fin 5, (σ i = 2 ∨ σ i = 3) ↔ (i = 2 ∨ i = 3) := by
      intro i
      constructor
      · intro hsi
        have hne : σ 2 ≠ σ 3 := σ.injective.ne (by decide)
        rcases h2 with h22 | h23 <;> rcases h3 with h32 | h33
        · exact absurd (h22.trans h32.symm) hne
        · rcases hsi with h | h
          · left; exact σ.injective (h.trans h22.symm)
          · right; exact σ.injective (h.trans h33.symm)
        · rcases hsi with h | h
          · right; exact σ.injective (h.trans h32.symm)
          · left; exact σ.injective (h.trans h23.symm)
        · exact absurd (h23.trans h33.symm) hne
      · rintro (rfl | rfl)
        · exact h2
        · exact h3
    have hdot_z : ∀ i : Fin 5, ∑ j : Fin 4, sqVec (isoMat σ) j * z5 i j = 0 := by
      intro i
      have hdi : det4 (z5 (σ i)) = det4 (z5 i) := by
        rw [z5_det, z5_det]
        by_cases hi : i = 2 ∨ i = 3
        · simp [hi, (hiff i).mpr hi]
        · have hni : ¬ (σ i = 2 ∨ σ i = 3) := fun h => hi ((hiff i).mp h)
          simp [hi, hni]
      have hd := hdet_v (z5 i)
      rw [isoMat_mulVec_z5, hdi] at hd
      have hadd := congrArg (fun x => x + det4 (z5 i)) hd
      simp only [add_assoc] at hadd
      have hc := char_two (det4 (z5 i))
      calc ∑ j : Fin 4, sqVec (isoMat σ) j * z5 i j
          = (det4 (z5 i) + det4 (z5 i)) + ∑ j : Fin 4, sqVec (isoMat σ) j * z5 i j := by
              rw [hc, zero_add]
        _ = det4 (z5 i) + (det4 (z5 i) + ∑ j : Fin 4, sqVec (isoMat σ) j * z5 i j) := by ring
        _ = det4 (z5 i) + det4 (z5 i) := by rw [← hd]
        _ = 0 := hc
    have hdot_e : ∀ k : Fin 4, ∑ j : Fin 4, sqVec (isoMat σ) j * (Pi.single k 1 : V4) j = 0 := by
      have hlin : ∀ u v : V4,
          (∑ j : Fin 4, sqVec (isoMat σ) j * (u + v) j) =
          (∑ j : Fin 4, sqVec (isoMat σ) j * u j) + (∑ j : Fin 4, sqVec (isoMat σ) j * v j) := by
        intro u v; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      intro k
      fin_cases k
      · change ∑ j : Fin 4, sqVec (isoMat σ) j * (Pi.single 0 1 : V4) j = 0
        rw [std_e0, hlin, hlin, hdot_z 0, hdot_z 1, hdot_z 3]; simp
      · change ∑ j : Fin 4, sqVec (isoMat σ) j * (Pi.single 1 1 : V4) j = 0
        rw [std_e1, hdot_z 1]
      · change ∑ j : Fin 4, sqVec (isoMat σ) j * (Pi.single 2 1 : V4) j = 0
        rw [std_e2, hdot_z 0]
      · change ∑ j : Fin 4, sqVec (isoMat σ) j * (Pi.single 3 1 : V4) j = 0
        rw [std_e3, hlin, hlin, hdot_z 0, hdot_z 1, hdot_z 2]; simp
    ext k
    have hk := hdot_e k
    simpa [Pi.single_apply] using hk

private def split23 : Fin 2 ⊕ Fin 3 ≃ Fin 5 where
  toFun
    | Sum.inl 0 => 2
    | Sum.inl 1 => 3
    | Sum.inr 0 => 0
    | Sum.inr 1 => 1
    | Sum.inr 2 => 4
  invFun
    | 0 => Sum.inr 0
    | 1 => Sum.inr 1
    | 2 => Sum.inl 0
    | 3 => Sum.inl 1
    | 4 => Sum.inr 2
  left_inv x := by
    rcases x with a | b
    · fin_cases a <;> rfl
    · fin_cases b <;> rfl
  right_inv i := by fin_cases i <;> rfl

private theorem card_stab23 :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => isStab23 σ)).card = 12 := by
  have h12 : (Finset.univ : Finset (Equiv.Perm (Fin 2) × Equiv.Perm (Fin 3))).card = 12 := by
    simp [Fintype.card_perm, Nat.factorial]
  rw [← h12]
  refine (Finset.card_bij
    (fun (pq : Equiv.Perm (Fin 2) × Equiv.Perm (Fin 3)) _ =>
      split23.symm.trans ((Equiv.sumCongr pq.1 pq.2).trans split23)) ?_ ?_ ?_).symm
  · intro pq _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · change split23 (Sum.inl (pq.1 0)) = 2 ∨ split23 (Sum.inl (pq.1 0)) = 3
      generalize hx : pq.1 0 = x; fin_cases x <;> simp [split23]
    · change split23 (Sum.inl (pq.1 1)) = 2 ∨ split23 (Sum.inl (pq.1 1)) = 3
      generalize hx : pq.1 1 = x; fin_cases x <;> simp [split23]
  · intro pq1 _ pq2 _ h
    have hsum : Equiv.sumCongr pq1.1 pq1.2 = Equiv.sumCongr pq2.1 pq2.2 := by
      apply Equiv.ext
      intro x
      have hx := Equiv.congr_fun h (split23 x)
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply] at hx
      exact split23.injective hx
    apply Prod.ext
    · apply Equiv.ext; intro a
      have := Equiv.congr_fun hsum (Sum.inl a)
      simpa using this
    · apply Equiv.ext; intro b
      have := Equiv.congr_fun hsum (Sum.inr b)
      simpa using this
  · intro σ hσ
    rcases (Finset.mem_filter.mp hσ).2 with ⟨h2, h3⟩
    have hiff : ∀ i : Fin 5, (σ i = 2 ∨ σ i = 3) ↔ (i = 2 ∨ i = 3) := by
      intro i
      constructor
      · intro hsi
        have hne : σ 2 ≠ σ 3 := σ.injective.ne (by decide)
        rcases h2 with h22 | h23 <;> rcases h3 with h32 | h33
        · exact absurd (h22.trans h32.symm) hne
        · rcases hsi with h | h
          · left; exact σ.injective (h.trans h22.symm)
          · right; exact σ.injective (h.trans h33.symm)
        · rcases hsi with h | h
          · right; exact σ.injective (h.trans h32.symm)
          · left; exact σ.injective (h.trans h23.symm)
        · exact absurd (h23.trans h33.symm) hne
      · rintro (rfl | rfl)
        · exact h2
        · exact h3
    let τ : Equiv.Perm (Fin 2 ⊕ Fin 3) := split23.trans (σ.trans split23.symm)
    have hleft : ∀ a : Fin 2, ∃ a' : Fin 2, τ (Sum.inl a) = Sum.inl a' := by
      intro a
      have ha : split23 (Sum.inl a) = 2 ∨ split23 (Sum.inl a) = 3 := by
        fin_cases a <;> simp [split23]
      have hσa := (hiff _).mpr ha
      rcases hσa with h | h
      · exact ⟨0, by change split23.symm (σ (split23 (Sum.inl a))) = Sum.inl 0; rw [h]; rfl⟩
      · exact ⟨1, by change split23.symm (σ (split23 (Sum.inl a))) = Sum.inl 1; rw [h]; rfl⟩
    have hright : ∀ b : Fin 3, ∃ b' : Fin 3, τ (Sum.inr b) = Sum.inr b' := by
      intro b
      have hb : ¬ (split23 (Sum.inr b) = 2 ∨ split23 (Sum.inr b) = 3) := by
        fin_cases b <;> decide
      have hσb : ¬ (σ (split23 (Sum.inr b)) = 2 ∨ σ (split23 (Sum.inr b)) = 3) :=
        fun h => hb ((hiff _).mp h)
      generalize hw : σ (split23 (Sum.inr b)) = w at hσb ⊢
      fin_cases w
      · change σ (split23 (Sum.inr b)) = 0 at hw
        exact ⟨0, by change split23.symm (σ (split23 (Sum.inr b))) = Sum.inr 0; rw [hw]; rfl⟩
      · change σ (split23 (Sum.inr b)) = 1 at hw
        exact ⟨1, by change split23.symm (σ (split23 (Sum.inr b))) = Sum.inr 1; rw [hw]; rfl⟩
      · exact absurd (Or.inl rfl) hσb
      · exact absurd (Or.inr rfl) hσb
      · change σ (split23 (Sum.inr b)) = 4 at hw
        exact ⟨2, by change split23.symm (σ (split23 (Sum.inr b))) = Sum.inr 2; rw [hw]; rfl⟩
    choose fp hfp using hleft
    choose fq hfq using hright
    have hfp_inj : Function.Injective fp := by
      intro a1 a2 heq
      have h1 : τ (Sum.inl a1) = τ (Sum.inl a2) := by rw [hfp, hfp, heq]
      have h2' := τ.injective h1
      simpa using h2'
    have hfq_inj : Function.Injective fq := by
      intro b1 b2 heq
      have h1 : τ (Sum.inr b1) = τ (Sum.inr b2) := by rw [hfq, hfq, heq]
      have h2' := τ.injective h1
      simpa using h2'
    let p : Equiv.Perm (Fin 2) := Equiv.ofBijective fp (Finite.injective_iff_bijective.mp hfp_inj)
    let q : Equiv.Perm (Fin 3) := Equiv.ofBijective fq (Finite.injective_iff_bijective.mp hfq_inj)
    refine ⟨(p, q), Finset.mem_univ _, ?_⟩
    apply Equiv.ext
    intro i
    simp only [Equiv.trans_apply]
    rcases hx : split23.symm i with a | b
    · have hi : i = split23 (Sum.inl a) := by
        rw [← hx, Equiv.apply_symm_apply]
      simp only [Equiv.sumCongr_apply, Sum.map_inl]
      have := hfp a
      simp only [τ, Equiv.trans_apply] at this
      have h3' := congrArg split23 this
      simp only [Equiv.apply_symm_apply] at h3'
      change split23 (Sum.inl (fp a)) = σ i
      rw [← h3', ← hi]
    · have hi : i = split23 (Sum.inr b) := by
        rw [← hx, Equiv.apply_symm_apply]
      simp only [Equiv.sumCongr_apply, Sum.map_inr]
      have := hfq b
      simp only [τ, Equiv.trans_apply] at this
      have h3' := congrArg split23 this
      simp only [Equiv.apply_symm_apply] at h3'
      change split23 (Sum.inr (fq b)) = σ i
      rw [← h3', ← hi]

private def J0 : Finset (Fin 1 × Fin 2) := {(0, 0)}
private def J1 : Finset (Fin 1 × Fin 2) := {(0, 1)}
private def J01 : Finset (Fin 1 × Fin 2) := {(0, 0), (0, 1)}

private theorem filter_one :
    ((Finset.univ : Finset (Fin 1 × Fin 2)).powerset.filter
      (fun J => J.image Prod.fst = ({0} : Finset (Fin 1)))) = {J0, J1, J01} := by
  decide

private theorem det_J0 (H : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) (ZMod 2)) :
    Matrix.det (Matrix.submatrix H (fun i : ↥J0 => i.val) (fun j : ↥J0 => j.val)) =
      H (0, 0) (0, 0) := by
  let e : ↥J0 ≃ Fin 1 :=
    { toFun := fun _ => 0
      invFun := fun _ => ⟨(0, 0), by decide⟩
      left_inv := fun ⟨x, hx⟩ => by
        have h : x = (0, 0) := by simpa [J0] using hx
        subst h; rfl
      right_inv := fun i => by fin_cases i; rfl }
  rw [← Matrix.det_reindex_self e, Matrix.det_fin_one]
  rfl

private theorem det_J1 (H : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) (ZMod 2)) :
    Matrix.det (Matrix.submatrix H (fun i : ↥J1 => i.val) (fun j : ↥J1 => j.val)) =
      H (0, 1) (0, 1) := by
  let e : ↥J1 ≃ Fin 1 :=
    { toFun := fun _ => 0
      invFun := fun _ => ⟨(0, 1), by decide⟩
      left_inv := fun ⟨x, hx⟩ => by
        have h : x = (0, 1) := by simpa [J1] using hx
        subst h; rfl
      right_inv := fun i => by fin_cases i; rfl }
  rw [← Matrix.det_reindex_self e, Matrix.det_fin_one]
  rfl

private theorem det_J01 (H : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) (ZMod 2)) :
    Matrix.det (Matrix.submatrix H (fun i : ↥J01 => i.val) (fun j : ↥J01 => j.val)) =
      H (0, 0) (0, 0) * H (0, 1) (0, 1) - H (0, 0) (0, 1) * H (0, 1) (0, 0) := by
  let e : ↥J01 ≃ Fin 2 :=
    { toFun := fun x => x.val.2
      invFun := fun j => ⟨(0, j), by fin_cases j <;> decide⟩
      left_inv := fun ⟨x, hx⟩ => by
        rcases x with ⟨a, b⟩
        have ha : a = 0 := Fin.eq_zero a
        subst ha
        fin_cases b <;> rfl
      right_inv := fun j => by fin_cases j <;> rfl }
  rw [← Matrix.det_reindex_self e, Matrix.det_fin_two]
  rfl

private theorem zmod2_minor_iff (a b c d : ZMod 2) :
    (a + (d + (a * d - b * c)) ≠ 0) ↔ Q4 ![a, b, c, d] = true := by
  revert a b c d; decide

private theorem minorSum_one_iff (H : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) (ZMod 2)) :
    (∃ U : Finset (Fin 1), U.Nonempty ∧
      (∑ J ∈ ((Finset.univ : Finset (Fin 1 × Fin 2)).powerset.filter
        (fun J => J.image Prod.fst = U)),
        Matrix.det (Matrix.submatrix H (fun i : ↥J => i.val) (fun j : ↥J => j.val))) ≠ 0) ↔
    Q4 ![H (0, 0) (0, 0), H (0, 0) (0, 1), H (0, 1) (0, 0), H (0, 1) (0, 1)] = true := by
  have hU_eq : ∀ U : Finset (Fin 1), U.Nonempty ↔ U = {0} := by
    intro U
    constructor
    · rintro ⟨x, hx⟩
      ext y
      have hx0 : x = 0 := Fin.eq_zero x
      have hy0 : y = 0 := Fin.eq_zero y
      subst hx0; subst hy0
      simp [hx]
    · rintro rfl
      exact ⟨0, by simp⟩
  constructor
  · rintro ⟨U, hU, hne⟩
    rw [(hU_eq U).mp hU, filter_one] at hne
    have h01 : J0 ∉ ({J1, J01} : Finset (Finset (Fin 1 × Fin 2))) := by decide
    have h12 : J1 ∉ ({J01} : Finset (Finset (Fin 1 × Fin 2))) := by decide
    rw [Finset.sum_insert h01, Finset.sum_insert h12, Finset.sum_singleton,
      det_J0, det_J1, det_J01] at hne
    exact (zmod2_minor_iff _ _ _ _).mp hne
  · intro hQ
    refine ⟨{0}, ⟨0, by simp⟩, ?_⟩
    rw [filter_one]
    have h01 : J0 ∉ ({J1, J01} : Finset (Finset (Fin 1 × Fin 2))) := by decide
    have h12 : J1 ∉ ({J01} : Finset (Finset (Fin 1 × Fin 2))) := by decide
    rw [Finset.sum_insert h01, Finset.sum_insert h12, Finset.sum_singleton,
      det_J0, det_J1, det_J01]
    exact (zmod2_minor_iff _ _ _ _).mpr hQ

private def bitMul {V : Type} [Field V] [Algebra (ZMod 2) V]
    (bit : V →ₗ[ZMod 2] ZMod 2) : V →ₗ[ZMod 2] (V →ₗ[ZMod 2] ZMod 2) where
  toFun a :=
    { toFun := fun x => bit (a * x)
      map_add' := fun x y => by rw [mul_add, map_add]
      map_smul' := fun c x => by rw [mul_smul_comm, map_smul]; rfl }
  map_add' a b := by ext x; simp [add_mul, map_add]
  map_smul' c a := by ext x; simp [smul_mul_assoc, map_smul]

private theorem bitMul_injective {V : Type} [Field V] [Algebra (ZMod 2) V]
    (bit : V →ₗ[ZMod 2] ZMod 2) (hbit : bit ≠ 0) : Function.Injective (bitMul bit) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  by_contra ha0
  have hex : ∃ y : V, bit y ≠ 0 := by
    by_contra h
    push Not at h
    exact hbit (LinearMap.ext h)
  rcases hex with ⟨y, hy⟩
  have h0 : bitMul bit a (a⁻¹ * y) = 0 := by rw [ha]; rfl
  simp only [bitMul, LinearMap.coe_mk, AddHom.coe_mk, mul_inv_cancel_left₀ ha0] at h0
  exact hy h0

private theorem bitMul_surjective {V : Type} [Field V] [Algebra (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V]
    (bit : V →ₗ[ZMod 2] ZMod 2) (hbit : bit ≠ 0) : Function.Surjective (bitMul bit) := by
  let basis := Module.finBasis (ZMod 2) V
  let : Fintype V := Fintype.ofEquiv (Fin (Module.finrank (ZMod 2) V) → ZMod 2) basis.equivFun.symm
  let : Fintype (V →ₗ[ZMod 2] ZMod 2) :=
    Fintype.ofEquiv (Fin (Module.finrank (ZMod 2) V) → ZMod 2) (basis.constr (ZMod 2)).toEquiv
  have hcard : Fintype.card V = Fintype.card (V →ₗ[ZMod 2] ZMod 2) := by
    rw [Fintype.card_congr basis.equivFun.toEquiv,
        Fintype.card_congr (basis.constr (ZMod 2)).symm.toEquiv]
  exact (Fintype.bijective_iff_injective_and_card (bitMul bit)).mpr
    ⟨bitMul_injective bit hbit, hcard⟩ |>.2

private theorem proj_eq_zero_mem {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    {W H : Submodule (ZMod 2) M} (hWH : IsCompl W H) {x : M}
    (hx : Submodule.projectionOnto W H hWH x = 0) : x ∈ H := by
  have hmem : x ∈ W ⊔ H := hWH.codisjoint.eq_top.symm ▸ Submodule.mem_top
  obtain ⟨w, hw, h, hh, rfl⟩ := Submodule.mem_sup.mp hmem
  have hpw : Submodule.projectionOnto W H hWH w = ⟨w, hw⟩ :=
    Submodule.projectionOnto_apply_left hWH ⟨w, hw⟩
  have hph : Submodule.projectionOnto W H hWH h = 0 :=
    Submodule.projectionOnto_apply_right hWH ⟨h, hh⟩
  rw [map_add, hpw, hph, add_zero] at hx
  have hw0 : w = 0 := congrArg Subtype.val hx
  rw [hw0, zero_add]
  exact hh

private theorem card_submodule_zmod2 {V : Type} [Field V] [Algebra (ZMod 2) V]
    [Fintype V] [DecidableEq V] (H : Submodule (ZMod 2) V) [DecidablePred (· ∈ H)] :
    (Finset.univ.filter (fun x : V => x ∈ H)).card = 2 ^ Module.finrank (ZMod 2) H := by
  let b := Module.finBasis (ZMod 2) ↥H
  have h1 : Fintype.card ↥H = 2 ^ Module.finrank (ZMod 2) H := by
    rw [Fintype.card_congr b.equivFun.toEquiv]
    simp
  rw [← h1]
  rw [← Finset.card_univ]
  refine Finset.card_bij (fun x hx => ⟨x, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro x1 _ x2 _ h; exact congrArg Subtype.val h
  · rintro ⟨x, hx⟩ _; exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩

private theorem exists_sub_of_finrank_le {V : Type} [Field V] [Algebra (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] (H' : Submodule (ZMod 2) V) {r : ℕ}
    (hr : r ≤ Module.finrank (ZMod 2) H') :
    ∃ H : Submodule (ZMod 2) V, H ≤ H' ∧ Module.finrank (ZMod 2) H = r := by
  let b := Module.finBasis (ZMod 2) ↥H'
  let v : Fin r → V := fun i => (b ⟨i.val, lt_of_lt_of_le i.isLt hr⟩).val
  have hv_li : LinearIndependent (ZMod 2) v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' : ∑ i : Fin r, g i • b ⟨i.val, lt_of_lt_of_le i.isLt hr⟩ = 0 := by
      apply Subtype.ext
      simpa [v] using hg
    exact (Fintype.linearIndependent_iff.mp (b.linearIndependent.comp
      (fun i : Fin r => (⟨i.val, lt_of_lt_of_le i.isLt hr⟩ : Fin (Module.finrank (ZMod 2) H')))
      (fun i j hij => Fin.ext (by simpa using congrArg Fin.val hij)))) g hg'
  refine ⟨Submodule.span (ZMod 2) (Set.range v), ?_, ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact (b ⟨i.val, lt_of_lt_of_le i.isLt hr⟩).property
  · simpa using Module.finrank_eq_card_basis (Module.Basis.span hv_li)

private theorem exists_codim2_of_not_surj {V : Type} [Field V] [Algebra (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] (hk : 2 ≤ Module.finrank (ZMod 2) V)
    (L : V →ₗ[ZMod 2] V4) (hns : ¬ Function.Surjective L) :
    ∃ H : Submodule (ZMod 2) V, Module.finrank (ZMod 2) H = Module.finrank (ZMod 2) V - 2 ∧
      ∀ x ∈ H, Q4 (L x) = false := by
  classical
  let k := Module.finrank (ZMod 2) V
  let basis := Module.finBasis (ZMod 2) V
  have hrange_ne : LinearMap.range L ≠ ⊤ := by
    intro htop
    apply hns
    intro v
    exact LinearMap.mem_range.mp (htop.symm ▸ Submodule.mem_top)
  have hd_lt : Module.finrank (ZMod 2) (LinearMap.range L) < 4 := by
    have hlt := Submodule.finrank_lt hrange_ne
    have h4 : Module.finrank (ZMod 2) V4 = 4 := by simp
    omega
  have hker_add := LinearMap.finrank_range_add_finrank_ker L
  by_cases hd2 : Module.finrank (ZMod 2) (LinearMap.range L) ≤ 2
  · have hker_ge : k - 2 ≤ Module.finrank (ZMod 2) (LinearMap.ker L) := by omega
    obtain ⟨H, hHle, hHfin⟩ := exists_sub_of_finrank_le (LinearMap.ker L) hker_ge
    refine ⟨H, hHfin, fun x hx => ?_⟩
    have hx0 : L x = 0 := hHle hx
    rw [hx0, Q4_zero]
  · have hd3 : Module.finrank (ZMod 2) (LinearMap.range L) = 3 := by omega
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.range L)
    have hC1 : Module.finrank (ZMod 2) C = 1 := by
      have hsum := Submodule.finrank_add_eq_of_isCompl hC
      have h4 : Module.finrank (ZMod 2) V4 = 4 := by simp
      rw [hd3, h4] at hsum
      omega
    let bC := Module.finBasisOfFinrankEq (ZMod 2) ↥C hC1
    let projC : V4 →ₗ[ZMod 2] ↥C := Submodule.projectionOnto C (LinearMap.range L) hC.symm
    let ψ : V4 →ₗ[ZMod 2] ZMod 2 := (bC.coord 0).comp projC
    let φ : V4 := fun i => ψ (Pi.single i 1)
    have hψ_eq : ∀ v : V4, ψ v = ∑ i : Fin 4, φ i * v i := by
      intro v
      have hv : v = ∑ i : Fin 4, v i • (Pi.single i 1 : V4) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul, smul_eq_mul, mul_comm]
    have hφ_ne : φ ≠ 0 := by
      intro h0
      have hψ0 : ψ (bC 0 : V4) = 0 := by rw [hψ_eq, h0]; simp
      have hp : projC (bC 0 : V4) = bC 0 := Submodule.projectionOnto_apply_left hC.symm (bC 0)
      have : (bC.coord 0) (bC 0) = 0 := by simpa [ψ, hp] using hψ0
      simp at this
    obtain ⟨w, hw0, hdot, hQw⟩ := Q4_exists_zero_in_hyperplane φ hφ_ne
    have hw_range : w ∈ LinearMap.range L := by
      have hψw : ψ w = 0 := by rw [hψ_eq]; exact hdot
      have hp0 : projC w = 0 := by
        apply bC.ext_elem
        intro i; fin_cases i; simpa [ψ, Module.Basis.coord_apply] using hψw
      exact proj_eq_zero_mem hC.symm hp0
    obtain ⟨x0, hx0⟩ := LinearMap.mem_range.mp hw_range
    let W : Submodule (ZMod 2) V4 := Submodule.span (ZMod 2) {w}
    let H' : Submodule (ZMod 2) V := W.comap L
    have hH'_Q : ∀ x ∈ H', Q4 (L x) = false := by
      intro x hx
      have hLx : L x ∈ Submodule.span (ZMod 2) {w} := hx
      rw [Submodule.mem_span_singleton] at hLx
      rcases hLx with ⟨c, hc⟩
      rcases zmod2_cases c with rfl | rfl
      · rw [← hc, zero_smul]; exact Q4_zero
      · rw [← hc, one_smul]; exact hQw
    let : Fintype V := Fintype.ofEquiv (Fin k → ZMod 2) basis.equivFun.symm
    have hker_card : (Finset.univ.filter (fun x : V => x ∈ LinearMap.ker L)).card = 2 ^ (k - 3) := by
      rw [card_submodule_zmod2]
      have : Module.finrank (ZMod 2) (LinearMap.ker L) = k - 3 := by omega
      rw [this]
    have hH'_fin : Module.finrank (ZMod 2) H' = k - 2 := by
      have hcardH' : (Finset.univ.filter (fun x : V => x ∈ H')).card = 2 ^ (k - 2) := by
        let A := Finset.univ.filter (fun x : V => x ∈ LinearMap.ker L)
        let B := A.image (fun y => x0 + y)
        have hdisj : Disjoint A B := by
          rw [Finset.disjoint_left]
          intro z hzA hzB
          obtain ⟨y, hyA, rfl⟩ := Finset.mem_image.mp hzB
          have hz0 : L (x0 + y) = 0 := (Finset.mem_filter.mp hzA).2
          have hy0 : L y = 0 := (Finset.mem_filter.mp hyA).2
          rw [map_add, hx0, hy0, add_zero] at hz0
          exact hw0 hz0
        have hunion : Finset.univ.filter (fun x : V => x ∈ H') = A ∪ B := by
          ext z
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, A, B,
            Finset.mem_image, LinearMap.mem_ker]
          constructor
          · intro hz
            have hLz : L z ∈ Submodule.span (ZMod 2) {w} := hz
            rw [Submodule.mem_span_singleton] at hLz
            rcases hLz with ⟨c, hc⟩
            rcases zmod2_cases c with rfl | rfl
            · left; rw [← hc, zero_smul]
            · right
              refine ⟨z - x0, ?_, by abel⟩
              rw [map_sub, ← hc, one_smul, hx0, sub_self]
          · rintro (hz | ⟨y, hy, rfl⟩)
            · show L z ∈ Submodule.span (ZMod 2) {w}
              rw [hz]; exact Submodule.zero_mem _
            · show L (x0 + y) ∈ Submodule.span (ZMod 2) {w}
              rw [map_add, hx0, hy, add_zero]
              exact Submodule.subset_span (Set.mem_singleton w)
        rw [hunion, Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ (add_right_injective x0), hker_card]
        have hk3 : k - 2 = (k - 3) + 1 := by omega
        rw [hk3, pow_succ]
        omega
      rw [card_submodule_zmod2] at hcardH'
      exact Nat.pow_right_injective (by decide : 1 < 2) hcardH'
    exact ⟨H', hH'_fin, hH'_Q⟩

private theorem surj_not_in_codim2 {V : Type} [Field V] [Algebra (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] (hk4 : 4 ≤ Module.finrank (ZMod 2) V)
    (L : V →ₗ[ZMod 2] V4) (hsurj : Function.Surjective L)
    (H : Submodule (ZMod 2) V) (hH : Module.finrank (ZMod 2) H = Module.finrank (ZMod 2) V - 2)
    (hQ : ∀ x ∈ H, Q4 (L x) = false) : False := by
  let k := Module.finrank (ZMod 2) V
  have hrange : LinearMap.range L = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hker_fin : Module.finrank (ZMod 2) (LinearMap.ker L) = k - 4 := by
    have hsum := LinearMap.finrank_range_add_finrank_ker L
    rw [hrange, finrank_top] at hsum
    have h4 : Module.finrank (ZMod 2) V4 = 4 := by simp
    rw [h4] at hsum
    omega
  have hdom := LinearMap.finrank_range_add_finrank_ker (L.domRestrict H)
  rw [hH] at hdom
  have hker_le : Module.finrank (ZMod 2) (LinearMap.ker (L.domRestrict H)) ≤
      Module.finrank (ZMod 2) (LinearMap.ker L) := by
    let f : ↥(LinearMap.ker (L.domRestrict H)) →ₗ[ZMod 2] ↥(LinearMap.ker L) :=
      { toFun := fun x => ⟨x.val.val, x.property⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hf_inj : Function.Injective f := by
      intro x y hxy
      have hval : x.val.val = y.val.val := congrArg (fun z : ↥(LinearMap.ker L) => z.val) hxy
      exact Subtype.ext (Subtype.ext hval)
    exact LinearMap.finrank_le_finrank_of_injective hf_inj
  have hmap_ge : 2 ≤ Module.finrank (ZMod 2) (LinearMap.range (L.domRestrict H)) := by omega
  let bM := Module.finBasis (ZMod 2) ↥(LinearMap.range (L.domRestrict H))
  let v1 : V4 := (bM ⟨0, by omega⟩).val
  let v2 : V4 := (bM ⟨1, by omega⟩).val
  have hv1_mem : v1 ∈ LinearMap.range (L.domRestrict H) := (bM ⟨0, by omega⟩).property
  have hv2_mem : v2 ∈ LinearMap.range (L.domRestrict H) := (bM ⟨1, by omega⟩).property
  have hv12_mem : v1 + v2 ∈ LinearMap.range (L.domRestrict H) :=
    Submodule.add_mem _ hv1_mem hv2_mem
  have hv_Q : ∀ v ∈ LinearMap.range (L.domRestrict H), Q4 v = false := by
    rintro v ⟨⟨x, hx⟩, rfl⟩
    exact hQ x hx
  have hv1_ne : v1 ≠ 0 := by
    intro h0; exact bM.ne_zero ⟨0, by omega⟩ (Subtype.ext h0)
  have hv2_ne : v2 ≠ 0 := by
    intro h0; exact bM.ne_zero ⟨1, by omega⟩ (Subtype.ext h0)
  have hv12_ne : v1 ≠ v2 := by
    intro heq
    have := bM.injective (Subtype.ext heq)
    simp at this
  have htrue := Q4_no_plane_in_zeros v1 v2 hv1_ne hv2_ne hv12_ne (hv_Q v1 hv1_mem) (hv_Q v2 hv2_mem)
  have hfalse := hv_Q (v1 + v2) hv12_mem
  rw [htrue] at hfalse
  contradiction

private theorem card_of_surj {V : Type} [Field V] [Algebra (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] [Fintype V] [DecidableEq V]
    {k : ℕ} (hcardV : Fintype.card V = 2 ^ k)
    (L : V →ₗ[ZMod 2] V4) (hsurj : Function.Surjective L) :
    4 ≤ k ∧ (Finset.univ.filter (fun x : V => Q4 (L x) = true)).card = 5 * 2 ^ (k - 3) := by
  have hk4 : 4 ≤ k := by
    have hle := Fintype.card_le_of_surjective L hsurj
    rw [hcardV] at hle
    have h16 : Fintype.card V4 = 16 := by simp
    rw [h16] at hle
    by_contra hlt
    push Not at hlt
    have : 2 ^ k < 16 := by
      have : k ≤ 3 := by omega
      calc 2 ^ k ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) this
        _ < 16 := by decide
    omega
  have hfiber : ∀ v : V4,
      (Finset.univ.filter (fun x : V => L x = v)).card =
      (Finset.univ.filter (fun x : V => L x = 0)).card := by
    intro v
    obtain ⟨x0, hx0⟩ := hsurj v
    refine Finset.card_bij (fun x _ => x - x0) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [map_sub, hx, hx0, sub_self]
    · intro x1 _ x2 _ h; exact sub_left_injective h
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨x0 + y, ?_, by abel⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [map_add, hx0, hy, add_zero]
  have hsum_all : (Finset.univ : Finset V).card =
      ∑ v : V4, (Finset.univ.filter (fun x : V => L x = v)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext x; simp
    · intro v1 _ v2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact hne ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
  have hker_card : (Finset.univ.filter (fun x : V => L x = 0)).card = 2 ^ (k - 4) := by
    have h16 : (Finset.univ : Finset V4).card = 16 := by simp
    rw [Finset.card_univ, hcardV] at hsum_all
    have hsum2 : ∑ v : V4, (Finset.univ.filter (fun x : V => L x = v)).card =
        16 * (Finset.univ.filter (fun x : V => L x = 0)).card := by
      simp only [hfiber, Finset.sum_const, smul_eq_mul, h16]
    rw [hsum2] at hsum_all
    have hpow : 2 ^ k = 16 * 2 ^ (k - 4) := by
      have : 16 = 2 ^ 4 := by decide
      rw [this, ← pow_add, show 4 + (k - 4) = k by omega]
    omega
  have hsum_Q : (Finset.univ.filter (fun x : V => Q4 (L x) = true)).card =
      ∑ v ∈ Finset.univ.filter (fun v : V4 => Q4 v = true),
        (Finset.univ.filter (fun x : V => L x = v)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      exact ⟨fun hx => ⟨L x, hx, rfl⟩, fun ⟨v, hv, hxv⟩ => hxv ▸ hv⟩
    · intro v1 _ v2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact hne ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
  rw [hsum_Q]
  simp only [hfiber, hker_card, Finset.sum_const, smul_eq_mul, Q4_card_true]
  refine ⟨hk4, ?_⟩
  have hpow : 2 ^ (k - 3) = 2 * 2 ^ (k - 4) := by
    rw [show k - 3 = (k - 4) + 1 by omega, pow_succ, mul_comm]
  omega

private theorem Q_subset_eq {V : Type} [Field V] [Algebra (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] [Fintype V] [DecidableEq V]
    (L1 : V →ₗ[ZMod 2] V4) (hsurj1 : Function.Surjective L1)
    (L2 : V →ₗ[ZMod 2] V4) (hsub : ∀ x : V, Q4 (L1 x) = true → Q4 (L2 x) = true) :
    Function.Surjective L2 ∧ ∀ x : V, Q4 (L1 x) = Q4 (L2 x) := by
  let bV := Module.finBasis (ZMod 2) V
  have hcardV : Fintype.card V = 2 ^ Module.finrank (ZMod 2) V := by
    rw [Fintype.card_congr bV.equivFun.toEquiv]; simp
  obtain ⟨hk4, hc1⟩ := card_of_surj hcardV L1 hsurj1
  have hsurj2 : Function.Surjective L2 := by
    by_contra hns2
    obtain ⟨H, hH, hHQ⟩ := exists_codim2_of_not_surj (by omega) L2 hns2
    refine surj_not_in_codim2 hk4 L1 hsurj1 H hH (fun x hxH => ?_)
    cases h1 : Q4 (L1 x)
    · rfl
    · have h2 := hsub x h1
      rw [hHQ x hxH] at h2
      contradiction
  obtain ⟨_, hc2⟩ := card_of_surj hcardV L2 hsurj2
  have hset_sub : Finset.univ.filter (fun x : V => Q4 (L1 x) = true) ⊆
      Finset.univ.filter (fun x : V => Q4 (L2 x) = true) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hsub x hx
  have hset_eq : Finset.univ.filter (fun x : V => Q4 (L1 x) = true) =
      Finset.univ.filter (fun x : V => Q4 (L2 x) = true) :=
    Finset.eq_of_subset_of_card_le hset_sub (by rw [hc1, hc2])
  refine ⟨hsurj2, fun x => ?_⟩
  have hmem : (Q4 (L1 x) = true) ↔ (Q4 (L2 x) = true) := by
    have := Finset.ext_iff.mp hset_eq x
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using this
  cases h1 : Q4 (L1 x) <;> cases h2 : Q4 (L2 x) <;> simp_all

private theorem Q_factor_iso {V : Type} [Field V] [Algebra (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] [Fintype V] [DecidableEq V]
    (L1 L2 : V →ₗ[ZMod 2] V4) (hsurj1 : Function.Surjective L1)
    (heq : ∀ x : V, Q4 (L1 x) = Q4 (L2 x)) :
    ∃! σ : Equiv.Perm (Fin 5), ∀ x : V, L2 x = (isoMat σ).mulVec (L1 x) := by
  have hsurj2 : Function.Surjective L2 :=
    (Q_subset_eq L1 hsurj1 L2 (fun x hx => by rw [← heq x]; exact hx)).1
  have hker : ∀ w : V, L1 w = 0 → L2 w = 0 := by
    intro w hw
    apply Q4_nondeg
    intro v
    obtain ⟨x, hx⟩ := hsurj2 v
    calc Q4 (v + L2 w) = Q4 (L2 x + L2 w) := by rw [hx]
      _ = Q4 (L2 (x + w)) := by rw [map_add]
      _ = Q4 (L1 (x + w)) := (heq (x + w)).symm
      _ = Q4 (L1 x + L1 w) := by rw [map_add]
      _ = Q4 (L1 x) := by rw [hw, add_zero]
      _ = Q4 (L2 x) := heq x
      _ = Q4 v := by rw [hx]
  choose sec hsec using hsurj1
  let Φ : V4 →ₗ[ZMod 2] V4 :=
    { toFun := fun v => L2 (sec v)
      map_add' := fun u v => by
        have h1 : L1 (sec (u + v) - (sec u + sec v)) = 0 := by
          rw [map_sub, map_add, hsec, hsec, hsec, sub_self]
        have h2 := hker _ h1
        rw [map_sub, map_add, sub_eq_zero] at h2
        exact h2
      map_smul' := fun c v => by
        rcases zmod2_cases c with rfl | rfl
        · simp only [zero_smul, RingHom.id_apply]
          exact hker (sec 0) (hsec 0)
        · simp }
  have hΦ_comp : ∀ x : V, Φ (L1 x) = L2 x := by
    intro x
    have h1 : L1 (sec (L1 x) - x) = 0 := by rw [map_sub, hsec, sub_self]
    have h2 := hker _ h1
    rw [map_sub, sub_eq_zero] at h2
    exact h2
  have hΦ_Q : ∀ v : V4, Q4 (Φ v) = Q4 v := by
    intro v
    calc Q4 (Φ v) = Q4 (L2 (sec v)) := rfl
      _ = Q4 (L1 (sec v)) := (heq (sec v)).symm
      _ = Q4 v := by rw [hsec]
  obtain ⟨σ, hσ, hσ_uniq⟩ := iso_exists_perm Φ hΦ_Q
  refine ⟨σ, ?_, ?_⟩
  · intro x
    rw [← hΦ_comp x, hσ]
    rfl
  · intro τ hτ
    apply hσ_uniq
    apply LinearMap.ext
    intro v
    have hv := hsec v
    rw [← hv, hΦ_comp (sec v), hτ (sec v)]
    rfl

private def matToVec {R : Type} (M : Matrix (Fin 2) (Fin 2) R) : Fin 4 → R :=
  ![M 0 0, M 0 1, M 1 0, M 1 1]

private def vecToMat {R : Type} (v : Fin 4 → R) : Matrix (Fin 2) (Fin 2) R :=
  ![![v 0, v 1], ![v 2, v 3]]

private theorem vecToMat_matToVec {R : Type} (M : Matrix (Fin 2) (Fin 2) R) :
    vecToMat (matToVec M) = M := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private theorem matToVec_vecToMat {R : Type} (v : Fin 4 → R) :
    matToVec (vecToMat v) = v := by
  ext i; fin_cases i <;> rfl

private theorem matToVec_inj {R : Type} : Function.Injective (matToVec (R := R)) := by
  intro M1 M2 h
  rw [← vecToMat_matToVec M1, ← vecToMat_matToVec M2, h]

private def matAct2 {R : Type} [CommRing R] [Algebra (ZMod 2) R]
    (Φ : Matrix (Fin 4) (Fin 4) (ZMod 2)) (M : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin 2) (Fin 2) R :=
  vecToMat (matAct Φ (matToVec M))

private theorem matToVec_matAct2 {R : Type} [CommRing R] [Algebra (ZMod 2) R]
    (Φ : Matrix (Fin 4) (Fin 4) (ZMod 2)) (M : Matrix (Fin 2) (Fin 2) R) :
    matToVec (matAct2 Φ M) = matAct Φ (matToVec M) :=
  matToVec_vecToMat _

private theorem matAct2_mul {R : Type} [CommRing R] [Algebra (ZMod 2) R]
    (Φ Ψ : Matrix (Fin 4) (Fin 4) (ZMod 2)) (M : Matrix (Fin 2) (Fin 2) R) :
    matAct2 (Φ * Ψ) M = matAct2 Φ (matAct2 Ψ M) := by
  apply matToVec_inj
  rw [matToVec_matAct2, matToVec_matAct2, matToVec_matAct2, matAct_mul]

private theorem matAct2_one {R : Type} [CommRing R] [Algebra (ZMod 2) R]
    (M : Matrix (Fin 2) (Fin 2) R) : matAct2 1 M = M := by
  apply matToVec_inj
  rw [matToVec_matAct2, matAct_one]

private theorem det_eq_det4 {R : Type} [CommRing R] [Algebra (ZMod 2) R]
    (M : Matrix (Fin 2) (Fin 2) R) : M.det = det4 (matToVec M) := by
  rw [Matrix.det_fin_two, sub_eq_add_char2]
  rfl

private def Lmat {V : Type} [Field V] [Algebra (ZMod 2) V]
    (bit : V →ₗ[ZMod 2] ZMod 2) (M : Matrix (Fin 2) (Fin 2) V) : V →ₗ[ZMod 2] V4 where
  toFun x := fun i => bit (matToVec M i * x)
  map_add' x y := by ext i; simp [mul_add, map_add]
  map_smul' c x := by ext i; simp [mul_smul_comm, map_smul]

private theorem Lmat_matAct2 {V : Type} [Field V] [Algebra (ZMod 2) V]
    (bit : V →ₗ[ZMod 2] ZMod 2) (Φ : Matrix (Fin 4) (Fin 4) (ZMod 2))
    (M : Matrix (Fin 2) (Fin 2) V) (x : V) :
    Lmat bit (matAct2 Φ M) x = Φ.mulVec (Lmat bit M x) := by
  ext i
  simp only [Lmat, LinearMap.coe_mk, AddHom.coe_mk, matToVec_matAct2, matAct,
    Matrix.mulVec, dotProduct, Finset.sum_mul, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_mul_assoc, map_smul, smul_eq_mul]

private theorem Lmat_inj {V : Type} [Field V] [Algebra (ZMod 2) V]
    (bit : V →ₗ[ZMod 2] ZMod 2) (hbit : bit ≠ 0)
    (M1 M2 : Matrix (Fin 2) (Fin 2) V) (h : ∀ x : V, Lmat bit M1 x = Lmat bit M2 x) :
    M1 = M2 := by
  apply matToVec_inj
  ext i
  apply bitMul_injective bit hbit
  ext x
  exact congrFun (h x) i

private theorem Lmat_surj_iff_li {V : Type} [Field V] [Algebra (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] (bit : V →ₗ[ZMod 2] ZMod 2) (hbit : bit ≠ 0)
    (M : Matrix (Fin 2) (Fin 2) V) :
    Function.Surjective (Lmat bit M) ↔ LinearIndependent (ZMod 2) (matToVec M) := by
  constructor
  · intro hsurj
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hzero : ∀ v : V4, ∑ i : Fin 4, c i * v i = 0 := by
      intro v
      obtain ⟨x, rfl⟩ := hsurj v
      calc ∑ i : Fin 4, c i * Lmat bit M x i
          = ∑ i : Fin 4, bit ((c i • matToVec M i) * x) := by
              apply Finset.sum_congr rfl
              intro i _
              simp only [Lmat, LinearMap.coe_mk, AddHom.coe_mk, smul_mul_assoc, map_smul, smul_eq_mul]
        _ = bit ((∑ i : Fin 4, c i • matToVec M i) * x) := by rw [← map_sum, Finset.sum_mul]
        _ = 0 := by rw [hc, zero_mul, map_zero]
    intro i
    have hi := hzero (Pi.single i 1)
    simpa [Pi.single_apply] using hi
  · intro hli
    by_contra hns
    have hrange_ne : LinearMap.range (Lmat bit M) ≠ ⊤ := by
      intro htop
      apply hns
      intro v
      exact LinearMap.mem_range.mp (htop.symm ▸ Submodule.mem_top)
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.range (Lmat bit M))
    have hC_pos : 0 < Module.finrank (ZMod 2) C := by
      have hsum := Submodule.finrank_add_eq_of_isCompl hC
      have hlt := Submodule.finrank_lt hrange_ne
      omega
    let bC := Module.finBasis (ZMod 2) ↥C
    let projC : V4 →ₗ[ZMod 2] ↥C := Submodule.projectionOnto C (LinearMap.range (Lmat bit M)) hC.symm
    let ψ : V4 →ₗ[ZMod 2] ZMod 2 := (bC.coord ⟨0, hC_pos⟩).comp projC
    let c : V4 := fun i => ψ (Pi.single i 1)
    have hψ_eq : ∀ v : V4, ψ v = ∑ i : Fin 4, c i * v i := by
      intro v
      have hv : v = ∑ i : Fin 4, v i • (Pi.single i 1 : V4) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _; rw [map_smul, smul_eq_mul, mul_comm]
    have hc_ne : c ≠ 0 := by
      intro h0
      have hψ0 : ψ (bC ⟨0, hC_pos⟩ : V4) = 0 := by rw [hψ_eq, h0]; simp
      have hp : projC (bC ⟨0, hC_pos⟩ : V4) = bC ⟨0, hC_pos⟩ :=
        Submodule.projectionOnto_apply_left hC.symm (bC ⟨0, hC_pos⟩)
      have : (bC.coord ⟨0, hC_pos⟩) (bC ⟨0, hC_pos⟩) = 0 := by simpa [ψ, hp] using hψ0
      simp at this
    have hsum0 : ∑ i : Fin 4, c i • matToVec M i = 0 := by
      apply bitMul_injective bit hbit
      ext x
      have hmem : Lmat bit M x ∈ LinearMap.range (Lmat bit M) := ⟨x, rfl⟩
      have hpx : projC (Lmat bit M x) = 0 :=
        Submodule.projectionOnto_apply_right hC.symm ⟨Lmat bit M x, hmem⟩
      have hψx : ψ (Lmat bit M x) = 0 := by simp [ψ, hpx]
      rw [hψ_eq] at hψx
      have heq : bitMul bit (∑ i : Fin 4, c i • matToVec M i) x =
          ∑ i : Fin 4, c i * Lmat bit M x i := by
        rw [map_sum, LinearMap.sum_apply]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
        rfl
      rw [heq, hψx]
      simp [bitMul]
    exact hc_ne (funext ((Fintype.linearIndependent_iff.mp hli) c hsum0))

private theorem Q4z_Lmat_eq_detector {V : Type} [Field V] [Algebra (ZMod 2) V]
    (b : V →ₗ[ZMod 2] ZMod 2) (A : Matrix (Fin 2) (Fin 2) V) (w : V) :
    Q4z (Lmat b A w) =
      Matrix.trace (fun i j : Fin 2 => b (A i j * w)) +
      Matrix.det (fun i j : Fin 2 => b (A i j * w)) := by
  let H : Matrix (Fin 2) (Fin 2) (ZMod 2) := fun i j => b (A i j * w)
  change Q4z (Lmat b A w) = Matrix.trace H + Matrix.det H
  rw [Matrix.trace_fin_two, Matrix.det_fin_two, sub_eq_add_char2]
  simp only [H, Q4z, Lmat, LinearMap.coe_mk, AddHom.coe_mk, matToVec, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

private theorem det_eq_zero_iff_outer {K : Type} [Field K] [Algebra (ZMod 2) K]
    (M : Matrix (Fin 2) (Fin 2) K) :
    M.det = 0 ↔ ∃ (v u : Fin 2 → K), ∀ i j : Fin 2, M i j = v i * u j := by
  rw [Matrix.det_fin_two, sub_eq_add_char2]
  constructor
  · intro hdet
    have hmul : M 0 0 * M 1 1 = M 0 1 * M 1 0 := by
      have hc := char_two (M 0 1 * M 1 0)
      calc M 0 0 * M 1 1 = M 0 0 * M 1 1 + (M 0 1 * M 1 0 + M 0 1 * M 1 0) := by rw [hc, add_zero]
        _ = (M 0 0 * M 1 1 + M 0 1 * M 1 0) + M 0 1 * M 1 0 := by ring
        _ = M 0 1 * M 1 0 := by rw [hdet, zero_add]
    by_cases h00 : M 0 0 = 0
    · by_cases h01 : M 0 1 = 0
      · refine ⟨![0, 1], ![M 1 0, M 1 1], fun i j => ?_⟩
        fin_cases i <;> fin_cases j <;> simp [h00, h01]
      · refine ⟨![1, M 1 1 * (M 0 1)⁻¹], ![0, M 0 1], fun i j => ?_⟩
        have h10 : M 1 0 = 0 := by
          rw [h00, zero_mul] at hmul
          exact (mul_eq_zero.mp hmul.symm).resolve_left h01
        fin_cases i <;> fin_cases j <;> simp [h00, h10, inv_mul_cancel_right₀ h01]
    · refine ⟨![1, M 1 0 * (M 0 0)⁻¹], ![M 0 0, M 0 1], fun i j => ?_⟩
      fin_cases i <;> fin_cases j
      · simp
      · simp
      · simp [inv_mul_cancel_right₀ h00]
      · change M 1 1 = M 1 0 * (M 0 0)⁻¹ * M 0 1
        have : M 1 0 * (M 0 0)⁻¹ * M 0 1 = (M 0 1 * M 1 0) * (M 0 0)⁻¹ := by ring
        rw [this, ← hmul]
        field_simp [h00]
  · rintro ⟨v, u, hM⟩
    rw [hM 0 0, hM 1 1, hM 0 1, hM 1 0]
    have : v 0 * u 0 * (v 1 * u 1) + v 0 * u 1 * (v 1 * u 0) =
        (v 0 * u 0 * v 1 * u 1) + (v 0 * u 0 * v 1 * u 1) := by ring
    rw [this, char_two]

private theorem card_submodule_field {E K : Type} [Field E] [Field K] [Algebra E K]
    [FiniteDimensional E K] [Fintype E] [Fintype K] [DecidableEq K]
    (W : Submodule E K) [DecidablePred (· ∈ W)] :
    (Finset.univ.filter (fun x : K => x ∈ W)).card =
      (Fintype.card E) ^ Module.finrank E W := by
  let b := Module.finBasis E ↥W
  have h1 : Fintype.card ↥W = (Fintype.card E) ^ Module.finrank E W := by
    rw [Fintype.card_congr b.equivFun.toEquiv]
    simp
  rw [← h1, ← Finset.card_univ]
  refine Finset.card_bij (fun x hx => ⟨x, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro x1 _ x2 _ h; exact congrArg Subtype.val h
  · rintro ⟨x, hx⟩ _; exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩

private theorem card_fiber_surj_E {E K V : Type} [Field E] [Field K] [Algebra E K]
    [AddCommGroup V] [Module E V] [FiniteDimensional E K] [FiniteDimensional E V]
    [Fintype E] [Fintype K] [DecidableEq K] [DecidableEq V]
    (f : K →ₗ[E] V) (hsurj : Function.Surjective f) (y : V) :
    (Finset.univ.filter (fun x : K => f x = y)).card =
      (Fintype.card E) ^ (Module.finrank E K - Module.finrank E V) := by
  classical
  obtain ⟨x0, hx0⟩ := hsurj y
  have hbij : (Finset.univ.filter (fun x : K => f x = y)).card =
      (Finset.univ.filter (fun x : K => x ∈ LinearMap.ker f)).card := by
    refine Finset.card_bij (fun x _ => x - x0) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, LinearMap.mem_ker] at hx ⊢
      rw [map_sub, hx, hx0, sub_self]
    · intro x1 _ x2 _ h; exact sub_left_injective h
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, LinearMap.mem_ker] at hu
      refine ⟨x0 + u, ?_, by abel⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [map_add, hx0, hu, add_zero]
  rw [hbij, card_submodule_field (LinearMap.ker f)]
  congr 1
  have hsum := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hsum
  omega

private theorem main_60595 :
let nonlinear := fun (g : PEqualNP.CircuitLowerBounds.Gate) =>
  (g.inputs.length == 2) &&
  xor (xor (g.op.eval [false, false]) (g.op.eval [false, true]))
      (xor (g.op.eval [true, false]) (g.op.eval [true, true]))
let depths := fun (width : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit) =>
  C.gates.foldl (fun (ds : List ℕ) g =>
    ds ++ [(g.inputs.map (fun a => ds.getD a 0)).foldr max 0 + (nonlinear g).toNat])
    (List.replicate width 0)
let fits := fun (n m q : ℕ) (G : Fin q → Fin n → Fin m → Bool) (t : ℕ) =>
  ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin q → ℕ),
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+m) C ∧
    (∀ g ∈ C.gates, g.inputs.length ≤ 2) ∧ C.gates.countP nonlinear ≤ t ∧
    ∀ j : Fin q, (depths (n+m) C).getD (tap j) 0 ≤ 1 ∧
      PEqualNP.Represents.Represents (G j) ⟨C.gates, tap j⟩

let F := ZMod 2
∀ (K : Type) [Field K] [DecidableEq K] [Algebra F K] [FiniteDimensional F K],
  let k := Module.finrank F K
  let serves := fun (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F) (Y : Finset K) =>
    let n := k+1
    let point : Fin n → K := Fin.cases 0 basis
    let mult := fun (z : K) (x y : Fin n) => decide (bit (z * point x * point y) ≠ 0)
    let residual := fun {g : ℕ} (T : Fin g → Fin n → Fin n → Bool) (S : Finset (Fin g))
        (z : K) (x y : Fin n) => xor (mult z x y) (((S.filter (fun i => T i x y)).card % 2) == 1)
    ∃ (p : ℕ) (T : Fin p → Fin n → Fin n → Bool),
      fits n n p T 1 ∧ ∀ z ∈ Y, ∃ S : Finset (Fin p),
        fits n n 1 (fun _ => residual T S z) (k/2)
  let maximal := fun (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F) (Z : Finset K) =>
    (0 : K) ∉ Z ∧ serves basis bit Z ∧
      ∀ z : K, z ≠ 0 → z ∉ Z → ¬ serves basis bit (insert z Z)
  ∀ (E : Type) [Field E] [DecidableEq E] [Algebra F E] [FiniteDimensional F E]
    [Algebra E K] [IsScalarTower F E K] [FiniteDimensional E K],
    let d := Module.finrank F E
    let m := Module.finrank E K
    let q : ℕ := 2^d
    k % 2 = 1 → 3 ≤ m →
      ∀ (b : E →ₗ[F] F), b ≠ 0 →
        let detector := fun (B : Matrix (Fin 2) (Fin 2) E) (w : E) =>
          let H : Matrix (Fin 2) (Fin 2) F := fun i j => b (B i j * w)
          Matrix.trace H + Matrix.det H
        ∀ B : Matrix (Fin 2) (Fin 2) E,
          LinearIndependent F (fun ij : Fin 2 × Fin 2 => B ij.1 ij.2) →
          let singular := ∃ A : Matrix (Fin 2) (Fin 2) E,
            A.det = 0 ∧ ∀ w : E, detector A w = detector B w
          ∀ (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F), bit ≠ 0 →
            let agrees := fun (S : Finset K) =>
              ∀ w : E, detector B w = 1 ↔ (algebraMap E K w)⁻¹ ∈ S
            let count := Nat.card {S : Finset K // maximal basis bit S ∧ agrees S}
            let base := 10*(2^k-q)*q^(2*(m-2))
            (singular → count = base + q^(2*(m-1))) ∧ (¬ singular → count = base) := by
  intro nonlinear depths fits F K _ _ _ _ k serves maximal
    E _ _ _ _ _ _ _ d m q hk_odd hm3 b hb detector B hB_li singular basis bit hbit agrees count base
  classical
  let basisE := Module.finBasis F E
  letI : Fintype E := Fintype.ofEquiv (Fin d → F) basisE.equivFun.symm
  letI : Fintype K := Fintype.ofEquiv (Fin k → F) basis.equivFun.symm
  have hcardE : Fintype.card E = q := by
    rw [Fintype.card_congr basisE.equivFun.toEquiv]; simp [F, q, d]
  have hcardK : Fintype.card K = 2 ^ k := by
    rw [Fintype.card_congr basis.equivFun.toEquiv]; simp [F]
  have hdm : d * m = k := Module.finrank_mul_finrank F E K
  have h2k_eq_qm : 2 ^ k = q ^ m := by rw [← hdm, pow_mul]
  have hq_le_2k : q ≤ 2 ^ k := by
    rw [h2k_eq_qm]
    calc q = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ m := Nat.pow_le_pow_right (Nat.one_le_pow d 2 (by decide)) (by omega)
  let ι : E →+* K := algebraMap E K
  have hι_inj : Function.Injective ι := RingHom.injective ι
  have hB_li4 : LinearIndependent F (matToVec B) := by
    let e42 : Fin 4 ≃ Fin 2 × Fin 2 :=
      { toFun := fun i => match i with | 0 => (0,0) | 1 => (0,1) | 2 => (1,0) | 3 => (1,1)
        invFun := fun p => match p with | (0,0) => 0 | (0,1) => 1 | (1,0) => 2 | (1,1) => 3
        left_inv := fun i => by fin_cases i <;> rfl
        right_inv := fun p => by rcases p with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> rfl }
    have hcomp : matToVec B = (fun ij : Fin 2 × Fin 2 => B ij.1 ij.2) ∘ e42 := by
      ext i; fin_cases i <;> rfl
    rw [hcomp]
    exact hB_li.comp e42 e42.injective
  have hLB_surj : Function.Surjective (Lmat b B) :=
    (Lmat_surj_iff_li b hb B).mpr hB_li4
  -- Construct the nonzero E-linear projection pi : K ->_E E
  have hπ_ex : ∀ x : K, ∃ a : E, ∀ w : E, b (a * w) = bit (x * ι w) := by
    intro x
    let g : E →ₗ[F] F :=
      { toFun := fun w => bit (x * ι w)
        map_add' := fun w1 w2 => by rw [map_add, mul_add, map_add]
        map_smul' := fun c w => by
          have hsc : ι (c • w) = c • ι w := by
            rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply F E K]
          rw [hsc, mul_smul_comm, map_smul]; rfl }
    obtain ⟨a, ha⟩ := bitMul_surjective b hb g
    exact ⟨a, fun w => by simpa [bitMul, g] using LinearMap.congr_fun ha w⟩
  choose πFun hπFun using hπ_ex
  let π : K →ₗ[E] E :=
    { toFun := πFun
      map_add' := fun x y => by
        apply bitMul_injective b hb
        ext w
        rw [map_add, LinearMap.add_apply]
        change b (πFun (x + y) * w) = b (πFun x * w) + b (πFun y * w)
        rw [hπFun (x + y) w, hπFun x w, hπFun y w, add_mul, map_add]
      map_smul' := fun e x => by
        apply bitMul_injective b hb
        ext w
        change b (πFun (e • x) * w) = b ((e * πFun x) * w)
        rw [hπFun (e • x) w, show e * πFun x * w = πFun x * (e * w) by ring, hπFun x (e * w)]
        have : (e • x) * ι w = x * ι (e * w) := by
          rw [Algebra.smul_def, map_mul]; ring
        rw [this] }
  have hπ_spec : ∀ (x : K) (w : E), b (π x * w) = bit (x * ι w) := hπFun
  have hπ_ne : ∃ x0 : K, π x0 ≠ 0 := by
    have hex : ∃ x0 : K, bit x0 ≠ 0 := by
      by_contra h; push Not at h; exact hbit (LinearMap.ext h)
    rcases hex with ⟨x0, hx0⟩
    refine ⟨x0, fun h0 => hx0 ?_⟩
    have := hπ_spec x0 1
    rw [h0, zero_mul, map_zero, map_one, mul_one] at this
    exact this.symm
  have hπ_surj : Function.Surjective π := by
    rcases hπ_ne with ⟨x0, hx0⟩
    intro a
    refine ⟨(a * (π x0)⁻¹) • x0, ?_⟩
    rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hx0, mul_one]
  let πMat : Matrix (Fin 2) (Fin 2) K → Matrix (Fin 2) (Fin 2) E :=
    fun M i j => π (M i j)
  have hLmat_π : ∀ (M : Matrix (Fin 2) (Fin 2) K) (w : E),
      Lmat b (πMat M) w = Lmat bit M (ι w) := by
    intro M w
    ext i
    fin_cases i <;> exact hπ_spec _ w
  have hdet_π : ∀ (M : Matrix (Fin 2) (Fin 2) K) (w : E),
      detector (πMat M) w = Q4z (Lmat bit M (ι w)) := by
    intro M w
    rw [← hLmat_π M w, Q4z_Lmat_eq_detector]
  -- Define S_of_M and bridge serves / maximal with M29768
  let S_of_M : Matrix (Fin 2) (Fin 2) K → Finset K :=
    fun M => (Finset.univ.filter (fun x : K => Q4 (Lmat bit M x) = true)).image (·⁻¹)
  have h0_not_SM : ∀ M : Matrix (Fin 2) (Fin 2) K, (0 : K) ∉ S_of_M M := by
    intro M h0
    obtain ⟨x, hx, hx0⟩ := Finset.mem_image.mp h0
    have : x = 0 := inv_eq_zero.mp hx0
    subst this
    have hq := (Finset.mem_filter.mp hx).2
    rw [map_zero, Q4_zero] at hq
    contradiction
  have hmem_SM : ∀ (M : Matrix (Fin 2) (Fin 2) K) (x : K),
      x⁻¹ ∈ S_of_M M ↔ Q4 (Lmat bit M x) = true := by
    intro M x
    constructor
    · intro hx
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hx
      have : y = x := inv_injective hyx
      subst this
      exact (Finset.mem_filter.mp hy).2
    · intro hq
      exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩, rfl⟩
  have hSM_serves : ∀ M : Matrix (Fin 2) (Fin 2) K, M.det = 0 →
      serves basis bit (S_of_M M) := by
    intro M hdet
    obtain ⟨v, u, hM⟩ := (det_eq_zero_iff_outer M).mp hdet
    refine (M29768.bridge_29768 K k basis bit hbit hk_odd 1 (S_of_M M) (h0_not_SM M)).mpr ?_
    refine ⟨fun p => u p.2, fun p => bitMul bit (v p.2), ?_⟩
    intro z hz
    have hz' : Q4 (Lmat bit M z⁻¹) = true := by
      rw [← hmem_SM M z⁻¹, inv_inv]; exact hz
    refine (minorSum_one_iff _).mpr ?_
    have heq : ![bitMul bit (v 0) (z⁻¹ * u 0), bitMul bit (v 0) (z⁻¹ * u 1),
        bitMul bit (v 1) (z⁻¹ * u 0), bitMul bit (v 1) (z⁻¹ * u 1)] = Lmat bit M z⁻¹ := by
      ext i
      fin_cases i
      · change bit (v 0 * (z⁻¹ * u 0)) = bit (M 0 0 * z⁻¹); rw [hM]; congr 1; ring
      · change bit (v 0 * (z⁻¹ * u 1)) = bit (M 0 1 * z⁻¹); rw [hM]; congr 1; ring
      · change bit (v 1 * (z⁻¹ * u 0)) = bit (M 1 0 * z⁻¹); rw [hM]; congr 1; ring
      · change bit (v 1 * (z⁻¹ * u 1)) = bit (M 1 1 * z⁻¹); rw [hM]; congr 1; ring
    rwa [heq]
  have hserves_sub : ∀ Z : Finset K, (0 : K) ∉ Z → serves basis bit Z →
      ∃ M : Matrix (Fin 2) (Fin 2) K, M.det = 0 ∧ Z ⊆ S_of_M M := by
    intro Z h0Z hserv
    obtain ⟨u, f, huf⟩ := (M29768.bridge_29768 K k basis bit hbit hk_odd 1 Z h0Z).mp hserv
    have hv_ex : ∀ i : Fin 2, ∃ v : K, bitMul bit v = f (0, i) :=
      fun i => bitMul_surjective bit hbit (f (0, i))
    choose v hv using hv_ex
    let M : Matrix (Fin 2) (Fin 2) K := fun i j => v i * u (0, j)
    refine ⟨M, (det_eq_zero_iff_outer M).mpr ⟨v, fun j => u (0, j), fun _ _ => rfl⟩, ?_⟩
    intro z hz
    have hq := (minorSum_one_iff _).mp (huf z hz)
    have heq : ![f (0, 0) (z⁻¹ * u (0, 0)), f (0, 0) (z⁻¹ * u (0, 1)),
        f (0, 1) (z⁻¹ * u (0, 0)), f (0, 1) (z⁻¹ * u (0, 1))] = Lmat bit M z⁻¹ := by
      ext i
      fin_cases i
      · change f (0, 0) (z⁻¹ * u (0, 0)) = bit (v 0 * u (0, 0) * z⁻¹)
        rw [← hv 0]; change bit (v 0 * (z⁻¹ * u (0, 0))) = bit (v 0 * u (0, 0) * z⁻¹); congr 1; ring
      · change f (0, 0) (z⁻¹ * u (0, 1)) = bit (v 0 * u (0, 1) * z⁻¹)
        rw [← hv 0]; change bit (v 0 * (z⁻¹ * u (0, 1))) = bit (v 0 * u (0, 1) * z⁻¹); congr 1; ring
      · change f (0, 1) (z⁻¹ * u (0, 0)) = bit (v 1 * u (0, 0) * z⁻¹)
        rw [← hv 1]; change bit (v 1 * (z⁻¹ * u (0, 0))) = bit (v 1 * u (0, 0) * z⁻¹); congr 1; ring
      · change f (0, 1) (z⁻¹ * u (0, 1)) = bit (v 1 * u (0, 1) * z⁻¹)
        rw [← hv 1]; change bit (v 1 * (z⁻¹ * u (0, 1))) = bit (v 1 * u (0, 1) * z⁻¹); congr 1; ring
    rw [heq] at hq
    have := (hmem_SM M z⁻¹).mpr hq
    rwa [inv_inv] at this
  -- Define good sets and good matrices
  let GoodS : Finset (Finset K) :=
    Finset.univ.filter (fun S : Finset K => maximal basis bit S ∧ agrees S)
  let M_good : Finset (Matrix (Fin 2) (Fin 2) K) :=
    Finset.univ.filter (fun M : Matrix (Fin 2) (Fin 2) K =>
      M.det = 0 ∧ ∀ w : E, detector (πMat M) w = detector B w)
  have hcount_eq : count = GoodS.card := by
    change Nat.card {S : Finset K // maximal basis bit S ∧ agrees S} = GoodS.card
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  -- Every M in M_good has Lmat bit M surjective (via Q_factor_iso on E) and S_of_M M in GoodS
  have hM_good_surj : ∀ M ∈ M_good, Function.Surjective (Lmat bit M) := by
    intro M hM
    have hdet_eq : ∀ w : E, detector (πMat M) w = detector B w := (Finset.mem_filter.mp hM).2.2
    have hQ_eq : ∀ w : E, Q4 (Lmat b B w) = Q4 (Lmat b (πMat M) w) := by
      intro w
      rw [← Q4z_eq_iff, Q4z_Lmat_eq_detector, Q4z_Lmat_eq_detector]
      exact (hdet_eq w).symm
    have hsurjE : Function.Surjective (Lmat b (πMat M)) :=
      (Q_subset_eq (Lmat b B) hLB_surj (Lmat b (πMat M)) (fun w hw => by rw [← hQ_eq w]; exact hw)).1
    intro v
    obtain ⟨w, hw⟩ := hsurjE v
    exact ⟨ι w, by rw [← hLmat_π M w]; exact hw⟩
  have hSM_good : ∀ M ∈ M_good, S_of_M M ∈ GoodS := by
    intro M hM
    rcases (Finset.mem_filter.mp hM).2 with ⟨hMdet, hMdetE⟩
    have hsurjM := hM_good_surj M hM
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨h0_not_SM M, hSM_serves M hMdet, ?_⟩, ?_⟩
    · intro z hz0 hzn hserv_ins
      have h0_ins : (0 : K) ∉ insert z (S_of_M M) := by
        simp [hz0.symm, h0_not_SM M]
      obtain ⟨M', _, hsub'⟩ := hserves_sub (insert z (S_of_M M)) h0_ins hserv_ins
      have hQsub : ∀ x : K, Q4 (Lmat bit M x) = true → Q4 (Lmat bit M' x) = true := by
        intro x hx
        have h1 : x⁻¹ ∈ S_of_M M := (hmem_SM M x).mpr hx
        have h2 : x⁻¹ ∈ S_of_M M' := hsub' (Finset.mem_insert_of_mem h1)
        exact (hmem_SM M' x).mp h2
      have hQeq := (Q_subset_eq (Lmat bit M) hsurjM (Lmat bit M') hQsub).2
      have hz_in : z ∈ S_of_M M' := hsub' (Finset.mem_insert_self z _)
      have hz_q' : Q4 (Lmat bit M' z⁻¹) = true := by
        rw [← hmem_SM M' z⁻¹, inv_inv]; exact hz_in
      rw [← hQeq z⁻¹] at hz_q'
      have hz_inM : z ∈ S_of_M M := by
        have := (hmem_SM M z⁻¹).mpr hz_q'; rwa [inv_inv] at this
      exact hzn hz_inM
    · intro w
      rw [hmem_SM M (ι w), Q4_eq_true_iff, ← hdet_π M w, hMdetE w]
  have hGoodS_surj : ∀ S ∈ GoodS, ∃ M ∈ M_good, S_of_M M = S := by
    intro S hS
    rcases (Finset.mem_filter.mp hS).2 with ⟨⟨h0S, hservS, hmaxS⟩, hagreesS⟩
    obtain ⟨M, hMdet, hsub⟩ := hserves_sub S h0S hservS
    have hSeq : S_of_M M = S := by
      ext z
      constructor
      · intro hzM
        by_contra hzn
        have hz0 : z ≠ 0 := fun h0 => h0_not_SM M (h0 ▸ hzM)
        have hins_sub : insert z S ⊆ S_of_M M := Finset.insert_subset hzM hsub
        have hserv_ins : serves basis bit (insert z S) := by
          rcases hSM_serves M hMdet with ⟨p, T, hfit, hres⟩
          exact ⟨p, T, hfit, fun y hy => hres y (hins_sub hy)⟩
        exact hmaxS z hz0 hzn hserv_ins
      · exact fun hz => hsub hz
    refine ⟨M, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hMdet, ?_⟩, hSeq⟩
    intro w
    have h1 := hagreesS w
    rw [← hSeq, hmem_SM M (ι w), Q4_eq_true_iff, ← hdet_π M w] at h1
    rcases zmod2_cases (detector B w) with hB0 | hB1 <;>
    rcases zmod2_cases (detector (πMat M) w) with hM0 | hM1 <;> simp_all
  -- Each fiber of S_of_M over GoodS has size 12
  have hfiber12 : ∀ S ∈ GoodS,
      (M_good.filter (fun M => S_of_M M = S)).card = 12 := by
    intro S hS
    obtain ⟨M0, hM0_good, hM0_S⟩ := hGoodS_surj S hS
    have hM0_det : M0.det = 0 := (Finset.mem_filter.mp hM0_good).2.1
    have hM0_surj : Function.Surjective (Lmat bit M0) := hM_good_surj M0 hM0_good
    have hM0_li : LinearIndependent F (matToVec M0) := (Lmat_surj_iff_li bit hbit M0).mp hM0_surj
    rw [← card_stab23]
    refine (Finset.card_bij (fun (τ : Equiv.Perm (Fin 5)) _ => matAct2 (isoMat τ) M0) ?_ ?_ ?_).symm
    · intro τ hτ
      have hstab : isStab23 τ := (Finset.mem_filter.mp hτ).2
      have hsq0 : sqVec (isoMat τ) = 0 := (sqVec_isoMat_eq_zero_iff τ).mpr hstab
      let M := matAct2 (isoMat τ) M0
      have hMdet : M.det = 0 := by
        rw [det_eq_det4, matToVec_matAct2, det4_matAct, ← det_eq_det4, hM0_det, hsq0]
        simp
      have hMS : S_of_M M = S := by
        rw [← hM0_S]
        ext z
        have hmem_z : ∀ N : Matrix (Fin 2) (Fin 2) K, z ∈ S_of_M N ↔ Q4 (Lmat bit N z⁻¹) = true := by
          intro N; simpa [inv_inv] using hmem_SM N z⁻¹
        rw [hmem_z, hmem_z, Lmat_matAct2, isoMat_Q4]
      have hMdetE : ∀ w : E, detector (πMat M) w = detector B w := by
        intro w
        rw [hdet_π M w, Lmat_matAct2, isoMat_Q4z, ← hdet_π M0 w]
        exact (Finset.mem_filter.mp hM0_good).2.2 w
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hMdet, hMdetE⟩, hMS⟩
    · intro τ1 _ τ2 _ heq
      apply isoMat_inj
      ext i j
      have hv := congrFun (congrArg matToVec heq) i
      simp only [matToVec_matAct2, matAct] at hv
      have hdiff : ∑ r : Fin 4, (isoMat τ1 i r - isoMat τ2 i r) • matToVec M0 r = 0 := by
        simp only [sub_smul, Finset.sum_sub_distrib, sub_eq_zero]
        exact hv
      have h0 := (Fintype.linearIndependent_iff.mp hM0_li) _ hdiff j
      exact sub_eq_zero.mp h0
    · intro M hM
      rcases Finset.mem_filter.mp hM with ⟨hM_good', hMS⟩
      have hM_det : M.det = 0 := (Finset.mem_filter.mp hM_good').2.1
      have hQeq : ∀ x : K, Q4 (Lmat bit M0 x) = Q4 (Lmat bit M x) := by
        intro x
        have hiff : Q4 (Lmat bit M0 x) = true ↔ Q4 (Lmat bit M x) = true := by
          rw [← hmem_SM M0 x, ← hmem_SM M x, hM0_S, hMS]
        cases h1 : Q4 (Lmat bit M0 x) <;> cases h2 : Q4 (Lmat bit M x) <;> simp_all
      obtain ⟨τ, hτ, _⟩ := Q_factor_iso (Lmat bit M0) (Lmat bit M) hM0_surj hQeq
      have hMeq : M = matAct2 (isoMat τ) M0 := by
        apply Lmat_inj bit hbit
        intro x
        rw [Lmat_matAct2, hτ x]
      have hsq0 : sqVec (isoMat τ) = 0 := by
        have h0 : (∑ j : Fin 4, sqVec (isoMat τ) j • matToVec M0 j) ^ 2 = 0 := by
          have := det_eq_det4 M
          rw [hM_det, hMeq, matToVec_matAct2, det4_matAct, ← det_eq_det4, hM0_det, zero_add] at this
          exact this.symm
        have h0' : ∑ j : Fin 4, sqVec (isoMat τ) j • matToVec M0 j = 0 := sq_eq_zero_iff.mp h0
        exact funext ((Fintype.linearIndependent_iff.mp hM0_li) _ h0')
      exact ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (sqVec_isoMat_eq_zero_iff τ).mp hsq0⟩,
        hMeq.symm⟩
  have hM_eq_12count : M_good.card = 12 * count := by
    rw [hcount_eq]
    have hpart : M_good.card = ∑ S ∈ GoodS, (M_good.filter (fun M => S_of_M M = S)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext M
        simp only [Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨fun hM => ⟨S_of_M M, hSM_good M hM, hM, rfl⟩, fun ⟨_, _, hM, _⟩ => hM⟩
      · intro S1 _ S2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro M h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hpart, Finset.sum_congr rfl hfiber12, Finset.sum_const, smul_eq_mul, mul_comm]
  -- Count N(A) = |{M : M.det = 0 ∧ πMat M = A}| for any A with F-linearly independent entries
  have hN_count : ∀ A : Matrix (Fin 2) (Fin 2) E,
      LinearIndependent F (matToVec A) →
      (Finset.univ.filter (fun M : Matrix (Fin 2) (Fin 2) K =>
        M.det = 0 ∧ πMat M = A)).card =
      (2 ^ k - q) * q ^ (2 * (m - 2)) + (if A.det = 0 then q ^ (2 * (m - 1)) else 0) := by
    intro A hA_li
    have hA_ne : ∀ i : Fin 4, matToVec A i ≠ 0 := fun i => hA_li.ne_zero i
    have hA00 : A 0 0 ≠ 0 := hA_ne 0
    -- Bijection with triples (t, x, y) in K x K x K
    let T_A : Finset (K × K × K) :=
      Finset.univ.filter (fun p : K × K × K =>
        π p.2.1 = A 0 0 ∧ π (p.1 * p.2.1) = A 0 1 ∧
        π p.2.2 = A 1 0 ∧ π (p.1 * p.2.2) = A 1 1)
    have hM_bij_T : (Finset.univ.filter (fun M : Matrix (Fin 2) (Fin 2) K =>
        M.det = 0 ∧ πMat M = A)).card = T_A.card := by
      refine Finset.card_bij (fun M _ => (M 0 1 * (M 0 0)⁻¹, M 0 0, M 1 0)) ?_ ?_ ?_
      · intro M hM
        rcases (Finset.mem_filter.mp hM).2 with ⟨hMdet, hMπ⟩
        have h00_π : π (M 0 0) = A 0 0 := congrFun (congrFun hMπ 0) 0
        have h01_π : π (M 0 1) = A 0 1 := congrFun (congrFun hMπ 0) 1
        have h10_π : π (M 1 0) = A 1 0 := congrFun (congrFun hMπ 1) 0
        have h11_π : π (M 1 1) = A 1 1 := congrFun (congrFun hMπ 1) 1
        have hM00 : M 0 0 ≠ 0 := fun h0 => hA00 (by rw [← h00_π, h0, map_zero])
        have hM11 : M 0 1 * (M 0 0)⁻¹ * M 1 0 = M 1 1 := by
          rw [Matrix.det_fin_two, sub_eq_add_char2] at hMdet
          have hmul : M 0 0 * M 1 1 = M 0 1 * M 1 0 := by
            have hc := char_two (M 0 1 * M 1 0)
            calc M 0 0 * M 1 1 = M 0 0 * M 1 1 + (M 0 1 * M 1 0 + M 0 1 * M 1 0) := by
                  rw [hc, add_zero]
              _ = (M 0 0 * M 1 1 + M 0 1 * M 1 0) + M 0 1 * M 1 0 := by ring
              _ = M 0 1 * M 1 0 := by rw [hMdet, zero_add]
          have : M 0 1 * (M 0 0)⁻¹ * M 1 0 = (M 0 1 * M 1 0) * (M 0 0)⁻¹ := by ring
          rw [this, ← hmul]
          field_simp [hM00]
        simp only [T_A, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨h00_π, ?_, h10_π, ?_⟩
        · rw [inv_mul_cancel_right₀ hM00]; exact h01_π
        · rw [hM11]; exact h11_π
      · intro M1 hM1 M2 hM2 heq
        rcases (Finset.mem_filter.mp hM1).2 with ⟨hdet1, hπ1⟩
        rcases (Finset.mem_filter.mp hM2).2 with ⟨hdet2, hπ2⟩
        have hM1_00 : M1 0 0 ≠ 0 := by
          intro h0
          have hp : π (M1 0 0) = A 0 0 := congrFun (congrFun hπ1 0) 0
          rw [h0, map_zero] at hp
          exact hA00 hp.symm
        have hM2_00 : M2 0 0 ≠ 0 := by
          intro h0
          have hp : π (M2 0 0) = A 0 0 := congrFun (congrFun hπ2 0) 0
          rw [h0, map_zero] at hp
          exact hA00 hp.symm
        have ht : M1 0 1 * (M1 0 0)⁻¹ = M2 0 1 * (M2 0 0)⁻¹ := congrArg Prod.fst heq
        have hx : M1 0 0 = M2 0 0 := congrArg (fun p => p.2.1) heq
        have hy : M1 1 0 = M2 1 0 := congrArg (fun p => p.2.2) heq
        have h01 : M1 0 1 = M2 0 1 := by
          have := congrArg (fun z => z * M1 0 0) ht
          rw [inv_mul_cancel_right₀ hM1_00, hx, inv_mul_cancel_right₀ hM2_00] at this
          exact this
        have h11 : M1 1 1 = M2 1 1 := by
          rw [Matrix.det_fin_two, sub_eq_add_char2] at hdet1 hdet2
          have h1 : M1 0 0 * M1 1 1 = M1 0 1 * M1 1 0 := by
            have hc := char_two (M1 0 1 * M1 1 0)
            calc M1 0 0 * M1 1 1 = (M1 0 0 * M1 1 1 + M1 0 1 * M1 1 0) + M1 0 1 * M1 1 0 := by
                  rw [add_assoc, hc, add_zero]
              _ = M1 0 1 * M1 1 0 := by rw [hdet1, zero_add]
          have h2 : M2 0 0 * M2 1 1 = M2 0 1 * M2 1 0 := by
            have hc := char_two (M2 0 1 * M2 1 0)
            calc M2 0 0 * M2 1 1 = (M2 0 0 * M2 1 1 + M2 0 1 * M2 1 0) + M2 0 1 * M2 1 0 := by
                  rw [add_assoc, hc, add_zero]
              _ = M2 0 1 * M2 1 0 := by rw [hdet2, zero_add]
          rw [← hx, ← h01, ← hy] at h2
          exact mul_left_cancel₀ hM1_00 (h1.trans h2.symm)
        ext i j; fin_cases i <;> fin_cases j <;> assumption
      · rintro ⟨t, x, y⟩ hp
        simp only [T_A, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rcases hp with ⟨hx0, hx1, hy0, hy1⟩
        have hx_ne : x ≠ 0 := fun h0 => hA00 (by rw [← hx0, h0, map_zero])
        let M : Matrix (Fin 2) (Fin 2) K := ![![x, t * x], ![y, t * y]]
        refine ⟨M, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
        · rw [Matrix.det_fin_two, sub_eq_add_char2]
          simp only [M, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
          have : x * (t * y) + t * x * y = (x * t * y) + (x * t * y) := by ring
          rw [this, char_two]
        · ext i j
          fin_cases i <;> fin_cases j <;> simp [πMat, M, hx0, hx1, hy0, hy1]
        · simp only [M, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
            mul_inv_cancel_right₀ hx_ne]
    rw [hM_bij_T]
    -- Partition T_A by t in K
    have hT_sum : T_A.card = ∑ t : K,
        (Finset.univ.filter (fun x : K => π x = A 0 0 ∧ π (t * x) = A 0 1)).card *
        (Finset.univ.filter (fun y : K => π y = A 1 0 ∧ π (t * y) = A 1 1)).card := by
      have hpart : T_A.card = ∑ t : K, (T_A.filter (fun p => p.1 = t)).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext p; simp
        · intro t1 _ t2 _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro p h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [hpart]
      apply Finset.sum_congr rfl
      intro t _
      rw [← Finset.card_product]
      refine Finset.card_bij (fun p _ => (p.2.1, p.2.2)) ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpT, rfl⟩
        rcases (Finset.mem_filter.mp hpT).2 with ⟨h1, h2, h3, h4⟩
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3, h4⟩⟩
      · intro p1 hp1 p2 hp2 heq
        have ht1 := (Finset.mem_filter.mp hp1).2
        have ht2 := (Finset.mem_filter.mp hp2).2
        rcases p1 with ⟨t1, x1, y1⟩; rcases p2 with ⟨t2, x2, y2⟩
        simp only at ht1 ht2 heq
        rcases Prod.ext_iff.mp heq with ⟨rfl, rfl⟩
        rw [ht1, ht2]
      · rintro ⟨x, y⟩ hxy
        rcases Finset.mem_product.mp hxy with ⟨hx, hy⟩
        rcases (Finset.mem_filter.mp hx).2 with ⟨h1, h2⟩
        rcases (Finset.mem_filter.mp hy).2 with ⟨h3, h4⟩
        exact ⟨(t, x, y), Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, h3, h4⟩, rfl⟩, rfl⟩
    rw [hT_sum]
    let imgE : Finset K := Finset.univ.image ι
    have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset K)
      (fun t => t ∈ imgE) (fun t =>
        (Finset.univ.filter (fun x : K => π x = A 0 0 ∧ π (t * x) = A 0 1)).card *
        (Finset.univ.filter (fun y : K => π y = A 1 0 ∧ π (t * y) = A 1 1)).card)).symm
    rw [hsplit, add_comm]
    congr 1
    · -- Case 1: t not in imgE
      have hoff_val : ∀ t ∈ Finset.univ.filter (fun t : K => t ∉ imgE),
          (Finset.univ.filter (fun x : K => π x = A 0 0 ∧ π (t * x) = A 0 1)).card *
          (Finset.univ.filter (fun y : K => π y = A 1 0 ∧ π (t * y) = A 1 1)).card =
          q ^ (2 * (m - 2)) := by
        intro t ht
        have ht_not : t ∉ Set.range ι := by
          rintro ⟨s, rfl⟩
          exact (Finset.mem_filter.mp ht).2 (Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩)
        let Ψ : K →ₗ[E] E × E :=
          { toFun := fun z => (π z, π (t * z))
            map_add' := fun z1 z2 => by ext <;> simp [mul_add, map_add]
            map_smul' := fun e z => by
              ext
              · simp
              · change π (t * (e • z)) = e * π (t * z)
                have : t * (e • z) = e • (t * z) := by rw [Algebra.smul_def, Algebra.smul_def]; ring
                rw [this, map_smul, smul_eq_mul] }
        have hΨ_surj : Function.Surjective Ψ := by
          obtain ⟨z0, hz0⟩ := hπ_surj 1
          let α : E := π (t * z0)
          by_cases hex : ∃ z1 : K, π z1 = 0 ∧ π (t * z1) ≠ 0
          · rcases hex with ⟨z1, hz10, hz1t⟩
            rintro ⟨u, v⟩
            refine ⟨u • z0 + ((v - u * α) * (π (t * z1))⁻¹) • z1, ?_⟩
            ext
            · change π (u • z0 + ((v - u * α) * (π (t * z1))⁻¹) • z1) = u
              rw [map_add, map_smul, map_smul, hz0, hz10]; simp
            · change π (t * (u • z0 + ((v - u * α) * (π (t * z1))⁻¹) • z1)) = v
              have hmul : t * (u • z0 + ((v - u * α) * (π (t * z1))⁻¹) • z1) =
                  u • (t * z0) + ((v - u * α) * (π (t * z1))⁻¹) • (t * z1) := by
                simp only [Algebra.smul_def]; ring
              rw [hmul, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
              change u * α + (v - u * α) * (π (t * z1))⁻¹ * π (t * z1) = v
              rw [inv_mul_cancel_right₀ hz1t]; ring
          · exfalso
            push Not at hex
            have hkill : ∀ z : K, π ((t - ι α) * z) = 0 := by
              intro z
              have hker : π (z - (π z) • z0) = 0 := by
                rw [map_sub, map_smul, hz0, smul_eq_mul, mul_one, sub_self]
              have h0 := hex (z - (π z) • z0) hker
              have hsub : t * (z - (π z) • z0) = t * z - (π z) • (t * z0) := by
                simp only [Algebra.smul_def]; ring
              rw [hsub, map_sub, map_smul, smul_eq_mul] at h0
              have heq : π (t * z) = α * π z := by
                have := sub_eq_zero.mp h0; rw [this, mul_comm]
              have h2 : (t - ι α) * z = t * z - α • z := by
                simp only [Algebra.smul_def, ι]; ring
              rw [h2, map_sub, map_smul, smul_eq_mul, heq, sub_self]
            have htα : t - ι α ≠ 0 := fun h0 => ht_not ⟨α, (sub_eq_zero.mp h0).symm⟩
            rcases hπ_ne with ⟨w0, hw0⟩
            have := hkill ((t - ι α)⁻¹ * w0)
            rw [mul_inv_cancel_left₀ htα] at this
            exact hw0 this
        have hfin2 : Module.finrank E (E × E) = 2 := by simp
        have hc1 : (Finset.univ.filter (fun x : K => π x = A 0 0 ∧ π (t * x) = A 0 1)).card =
            q ^ (m - 2) := by
          have h := card_fiber_surj_E Ψ hΨ_surj (A 0 0, A 0 1)
          rw [hcardE, hfin2] at h
          convert h using 2
          ext x; simp [Ψ, Prod.ext_iff]
        have hc2 : (Finset.univ.filter (fun y : K => π y = A 1 0 ∧ π (t * y) = A 1 1)).card =
            q ^ (m - 2) := by
          have h := card_fiber_surj_E Ψ hΨ_surj (A 1 0, A 1 1)
          rw [hcardE, hfin2] at h
          convert h using 2
          ext y; simp [Ψ, Prod.ext_iff]
        rw [hc1, hc2, ← pow_add, show m - 2 + (m - 2) = 2 * (m - 2) by omega]
      rw [Finset.sum_congr rfl hoff_val, Finset.sum_const, smul_eq_mul]
      congr 1
      have hcard_img : imgE.card = q := by
        rw [Finset.card_image_of_injective _ hι_inj, Finset.card_univ, hcardE]
      have hsum_c := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset K))
        (p := fun t => t ∈ imgE)
      have hfilt_eq : (Finset.univ.filter (fun t : K => t ∈ imgE)) = imgE := by
        ext t; simp
      rw [hfilt_eq, hcard_img, Finset.card_univ, hcardK] at hsum_c
      omega
    · -- Case 2: t in imgE
      have hfilt_eq : (Finset.univ.filter (fun t : K => t ∈ imgE)) = imgE := by
        ext t; simp
      rw [hfilt_eq, Finset.sum_image (fun a _ b _ h => hι_inj h)]
      have hterm : ∀ s : E,
          (Finset.univ.filter (fun x : K => π x = A 0 0 ∧ π (ι s * x) = A 0 1)).card *
          (Finset.univ.filter (fun y : K => π y = A 1 0 ∧ π (ι s * y) = A 1 1)).card =
          if s * A 0 0 = A 0 1 ∧ s * A 1 0 = A 1 1 then q ^ (2 * (m - 1)) else 0 := by
        intro s
        have hι_smul : ∀ z : K, π (ι s * z) = s * π z := by
          intro z
          have : ι s * z = s • z := (Algebra.smul_def s z).symm
          rw [this, map_smul, smul_eq_mul]
        by_cases hs : s * A 0 0 = A 0 1 ∧ s * A 1 0 = A 1 1
        · rw [if_pos hs]
          have hfin1 : Module.finrank E E = 1 := Module.finrank_self E
          have hc1 : (Finset.univ.filter (fun x : K => π x = A 0 0 ∧ π (ι s * x) = A 0 1)).card =
              q ^ (m - 1) := by
            have h := card_fiber_surj_E π hπ_surj (A 0 0)
            rw [hcardE, hfin1] at h
            convert h using 2
            ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, hι_smul]
            exact ⟨fun h => h.1, fun h => ⟨h, by rw [h, hs.1]⟩⟩
          have hc2 : (Finset.univ.filter (fun y : K => π y = A 1 0 ∧ π (ι s * y) = A 1 1)).card =
              q ^ (m - 1) := by
            have h := card_fiber_surj_E π hπ_surj (A 1 0)
            rw [hcardE, hfin1] at h
            convert h using 2
            ext y
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, hι_smul]
            exact ⟨fun h => h.1, fun h => ⟨h, by rw [h, hs.2]⟩⟩
          rw [hc1, hc2, ← pow_add, show m - 1 + (m - 1) = 2 * (m - 1) by omega]
        · rw [if_neg hs]
          by_cases h1 : s * A 0 0 = A 0 1
          · have h2 : s * A 1 0 ≠ A 1 1 := fun h => hs ⟨h1, h⟩
            have hemp : Finset.univ.filter (fun y : K => π y = A 1 0 ∧ π (ι s * y) = A 1 1) = ∅ := by
              ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                iff_false, hι_smul]
              rintro ⟨hy0, hy1⟩; rw [hy0] at hy1; exact h2 hy1
            rw [hemp, Finset.card_empty, mul_zero]
          · have hemp : Finset.univ.filter (fun x : K => π x = A 0 0 ∧ π (ι s * x) = A 0 1) = ∅ := by
              ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                iff_false, hι_smul]
              rintro ⟨hx0, hx1⟩; rw [hx0] at hx1; exact h1 hx1
            rw [hemp, Finset.card_empty, zero_mul]
      simp only [hterm]
      by_cases hAdet : A.det = 0
      · rw [if_pos hAdet]
        let s0 : E := A 0 1 * (A 0 0)⁻¹
        have hs_iff : ∀ s : E, (s * A 0 0 = A 0 1 ∧ s * A 1 0 = A 1 1) ↔ s = s0 := by
          intro s
          constructor
          · rintro ⟨h1, _⟩
            calc s = s * A 0 0 * (A 0 0)⁻¹ := (mul_inv_cancel_right₀ hA00 s).symm
              _ = A 0 1 * (A 0 0)⁻¹ := by rw [h1]
          · rintro rfl
            refine ⟨inv_mul_cancel_right₀ hA00 (A 0 1), ?_⟩
            rw [Matrix.det_fin_two, sub_eq_add_char2] at hAdet
            have hmul : A 0 0 * A 1 1 = A 0 1 * A 1 0 := by
              have hc := char_two (A 0 1 * A 1 0)
              calc A 0 0 * A 1 1 = (A 0 0 * A 1 1 + A 0 1 * A 1 0) + A 0 1 * A 1 0 := by
                    rw [add_assoc, hc, add_zero]
                _ = A 0 1 * A 1 0 := by rw [hAdet, zero_add]
            have : A 0 1 * (A 0 0)⁻¹ * A 1 0 = (A 0 1 * A 1 0) * (A 0 0)⁻¹ := by ring
            rw [this, ← hmul]
            field_simp [hA00]
        have hsum_single : ∑ s : E, (if s * A 0 0 = A 0 1 ∧ s * A 1 0 = A 1 1
            then q ^ (2 * (m - 1)) else 0) =
            ∑ s : E, (if s = s0 then q ^ (2 * (m - 1)) else 0) := by
          apply Finset.sum_congr rfl
          intro s _; simp only [hs_iff]
        rw [hsum_single]
        simp
      · rw [if_neg hAdet]
        apply Finset.sum_eq_zero
        intro s _
        rw [if_neg]
        rintro ⟨h1, h2⟩
        apply hAdet
        rw [Matrix.det_fin_two, sub_eq_add_char2]
        have hmul : A 0 0 * A 1 1 = A 0 1 * A 1 0 := by
          calc A 0 0 * A 1 1 = A 0 0 * (s * A 1 0) := by rw [h2]
            _ = (s * A 0 0) * A 1 0 := by ring
            _ = A 0 1 * A 1 0 := by rw [h1]
        rw [hmul, char_two]
  -- Partition M_good by πMat over the 120 local representatives matAct2 (isoMat σ) B
  have hB_orb_inj : Function.Injective (fun σ : Equiv.Perm (Fin 5) => matAct2 (isoMat σ) B) := by
    intro σ1 σ2 heq
    apply isoMat_inj
    ext i j
    have hv := congrFun (congrArg matToVec heq) i
    simp only [matToVec_matAct2, matAct] at hv
    have hdiff : ∑ r : Fin 4, (isoMat σ1 i r - isoMat σ2 i r) • matToVec B r = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, sub_eq_zero]
      exact hv
    exact sub_eq_zero.mp ((Fintype.linearIndependent_iff.mp hB_li4) _ hdiff j)
  have hB_orb_li : ∀ σ : Equiv.Perm (Fin 5), LinearIndependent F (matToVec (matAct2 (isoMat σ) B)) := by
    intro σ
    rw [← Lmat_surj_iff_li b hb]
    intro v
    obtain ⟨w, hw⟩ := hLB_surj ((isoMat σ⁻¹).mulVec v)
    refine ⟨w, ?_⟩
    rw [Lmat_matAct2, hw, Matrix.mulVec_mulVec, ← isoMat_mul, mul_inv_cancel, isoMat_one,
      Matrix.one_mulVec]
  have hB_orb_detE : ∀ (σ : Equiv.Perm (Fin 5)) (w : E),
      detector (matAct2 (isoMat σ) B) w = detector B w := by
    intro σ w
    dsimp only [detector]
    rw [← Q4z_Lmat_eq_detector, ← Q4z_Lmat_eq_detector, Lmat_matAct2, isoMat_Q4z]
  have hM_part : M_good.card =
      ∑ σ : Equiv.Perm (Fin 5),
        (Finset.univ.filter (fun M : Matrix (Fin 2) (Fin 2) K =>
          M.det = 0 ∧ πMat M = matAct2 (isoMat σ) B)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext M
      simp only [M_good, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · rintro ⟨hMdet, hMdetE⟩
        have hQeq : ∀ w : E, Q4 (Lmat b B w) = Q4 (Lmat b (πMat M) w) := by
          intro w
          rw [← Q4z_eq_iff, Q4z_Lmat_eq_detector, Q4z_Lmat_eq_detector]
          exact (hMdetE w).symm
        obtain ⟨σ, hσ, _⟩ := Q_factor_iso (Lmat b B) (Lmat b (πMat M)) hLB_surj hQeq
        refine ⟨σ, hMdet, ?_⟩
        apply Lmat_inj b hb
        intro w
        rw [Lmat_matAct2, hσ w]
      · rintro ⟨σ, hMdet, hπM⟩
        refine ⟨hMdet, fun w => ?_⟩
        rw [hπM, hB_orb_detE σ w]
    · intro σ1 _ σ2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro M h1 h2
      have hπ1 := (Finset.mem_filter.mp h1).2.2
      have hπ2 := (Finset.mem_filter.mp h2).2.2
      exact hne (hB_orb_inj (hπ1.symm.trans hπ2))
  have hM_sum : M_good.card =
      120 * ((2 ^ k - q) * q ^ (2 * (m - 2))) +
      ∑ σ : Equiv.Perm (Fin 5),
        if (matAct2 (isoMat σ) B).det = 0 then q ^ (2 * (m - 1)) else 0 := by
    rw [hM_part]
    have hrew : ∀ σ : Equiv.Perm (Fin 5),
        (Finset.univ.filter (fun M : Matrix (Fin 2) (Fin 2) K =>
          M.det = 0 ∧ πMat M = matAct2 (isoMat σ) B)).card =
        (2 ^ k - q) * q ^ (2 * (m - 2)) +
        (if (matAct2 (isoMat σ) B).det = 0 then q ^ (2 * (m - 1)) else 0) :=
      fun σ => hN_count (matAct2 (isoMat σ) B) (hB_orb_li σ)
    simp only [hrew, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have h120 : Fintype.card (Equiv.Perm (Fin 5)) = 120 := by
      simp [Fintype.card_perm, Nat.factorial]
    rw [h120]
  -- Finish both branches: singular and not singular
  constructor
  · intro hsing
    rcases hsing with ⟨A0, hA0_det, hA0_detE⟩
    have hQeq0 : ∀ w : E, Q4 (Lmat b B w) = Q4 (Lmat b A0 w) := by
      intro w
      rw [← Q4z_eq_iff, Q4z_Lmat_eq_detector, Q4z_Lmat_eq_detector]
      exact (hA0_detE w).symm
    obtain ⟨σ0, hσ0, _⟩ := Q_factor_iso (Lmat b B) (Lmat b A0) hLB_surj hQeq0
    have hA0_eq : A0 = matAct2 (isoMat σ0) B := by
      apply Lmat_inj b hb; intro w; rw [Lmat_matAct2, hσ0 w]
    have hA0_li : LinearIndependent F (matToVec A0) := by
      rw [hA0_eq]; exact hB_orb_li σ0
    have hsing_sum :
        (∑ σ : Equiv.Perm (Fin 5),
          if (matAct2 (isoMat σ) B).det = 0 then q ^ (2 * (m - 1)) else 0) =
        12 * q ^ (2 * (m - 1)) := by
      have hreindex :
          (∑ σ : Equiv.Perm (Fin 5),
            if (matAct2 (isoMat σ) B).det = 0 then q ^ (2 * (m - 1)) else 0) =
          (∑ τ : Equiv.Perm (Fin 5),
            if (matAct2 (isoMat (τ * σ0)) B).det = 0 then q ^ (2 * (m - 1)) else 0) :=
        (Equiv.sum_comp (Equiv.mulRight σ0) _).symm
      rw [hreindex]
      have hiff_det : ∀ τ : Equiv.Perm (Fin 5),
          (matAct2 (isoMat (τ * σ0)) B).det = 0 ↔ isStab23 τ := by
        intro τ
        rw [isoMat_mul, matAct2_mul, ← hA0_eq, det_eq_det4, matToVec_matAct2, det4_matAct,
          ← det_eq_det4, hA0_det, zero_add, sq_eq_zero_iff, ← sqVec_isoMat_eq_zero_iff]
        constructor
        · intro h0; exact funext ((Fintype.linearIndependent_iff.mp hA0_li) _ h0)
        · intro h0; rw [h0]; simp
      simp only [hiff_det, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
        smul_eq_mul, card_stab23]
    rw [hM_eq_12count, hsing_sum] at hM_sum
    have hbase : base = 10 * ((2 ^ k - q) * q ^ (2 * (m - 2))) := by
      dsimp only [base]; rw [mul_assoc]
    omega
  · intro hnsing
    have hzero_sum :
        (∑ σ : Equiv.Perm (Fin 5),
          if (matAct2 (isoMat σ) B).det = 0 then q ^ (2 * (m - 1)) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro σ _
      rw [if_neg]
      intro hdet0
      exact hnsing ⟨matAct2 (isoMat σ) B, hdet0, hB_orb_detE σ⟩
    rw [hM_eq_12count, hzero_sum, add_zero] at hM_sum
    have hbase : base = 10 * ((2 ^ k - q) * q ^ (2 * (m - 2))) := by
      dsimp only [base]; rw [mul_assoc]
    omega



namespace FC

open Finset

private abbrev B4 := Bool × Bool × Bool × Bool

private def bZero : B4 := (false, false, false, false)
private def b1 : B4 := (true, false, false, false)
private def b2 : B4 := (false, true, false, false)
private def b3 : B4 := (true, true, false, false)
private def b4 : B4 := (false, false, true, false)
private def b6 : B4 := (false, true, true, false)
private def b8 : B4 := (false, false, false, true)
private def b10 : B4 := (false, true, false, true)

private def badd (x y : B4) : B4 :=
  (xor x.1 y.1, xor x.2.1 y.2.1, xor x.2.2.1 y.2.2.1, xor x.2.2.2 y.2.2.2)

private def bsmul (c : ZMod 2) (x : B4) : B4 :=
  if c = 1 then x else bZero

private def Qb (v : B4) : Bool :=
  xor (xor (xor v.1 v.2.1) (v.1 && v.2.1)) (v.2.2.1 && v.2.2.2)

private def z2b (x : ZMod 2) : Bool := x == 1
private def b2z (b : Bool) : ZMod 2 := if b then 1 else 0

private lemma z2b_add (x y : ZMod 2) : z2b (x + y) = xor (z2b x) (z2b y) := by
  fin_cases x <;> fin_cases y <;> decide

private lemma z2b_b2z (b : Bool) : z2b (b2z b) = b := by
  cases b <;> decide

private lemma z2b_Q (a b c d : ZMod 2) :
    (a + (b + (a * b - c * d)) ≠ 0) ↔ Qb (z2b a, z2b b, z2b c, z2b d) = true := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide

private lemma badd_zero_left (x : B4) : badd bZero x = x := by
  rcases x with ⟨a, b, c, d⟩; cases a <;> cases b <;> cases c <;> cases d <;> rfl

private lemma badd_zero_right (x : B4) : badd x bZero = x := by
  rcases x with ⟨a, b, c, d⟩; cases a <;> cases b <;> cases c <;> cases d <;> rfl

private lemma badd_comm (x y : B4) : badd x y = badd y x := by
  rcases x with ⟨a1, b1, c1, d1⟩
  rcases y with ⟨a2, b2, c2, d2⟩
  simp [badd, Bool.xor_comm]

private lemma badd_assoc (x y z : B4) : badd (badd x y) z = badd x (badd y z) := by
  rcases x with ⟨a1, b1, c1, d1⟩
  rcases y with ⟨a2, b2, c2, d2⟩
  rcases z with ⟨a3, b3, c3, d3⟩
  simp [badd]

private lemma badd_self (x : B4) : badd x x = bZero := by
  rcases x with ⟨a, b, c, d⟩; cases a <;> cases b <;> cases c <;> cases d <;> rfl

private lemma zmod2_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c
  · left; rfl
  · right; rfl

private lemma bsmul_add (c1 c2 : ZMod 2) (x : B4) :
    bsmul (c1 + c2) x = badd (bsmul c1 x) (bsmul c2 x) := by
  rcases zmod2_eq_zero_or_one c1 with rfl | rfl <;> rcases zmod2_eq_zero_or_one c2 with rfl | rfl
  · change bsmul 0 x = badd (bsmul 0 x) (bsmul 0 x); simp [bsmul, badd_zero_left]
  · change bsmul 1 x = badd (bsmul 0 x) (bsmul 1 x); simp [bsmul, badd_zero_left]
  · change bsmul 1 x = badd (bsmul 1 x) (bsmul 0 x); simp [bsmul, badd_zero_right]
  · change bsmul 0 x = badd (bsmul 1 x) (bsmul 1 x); simp [bsmul, badd_self]

private lemma badd_ite_xor (p q : Bool) (m : B4) :
    badd (if p then m else bZero) (if q then m else bZero) = if xor p q then m else bZero := by
  cases p <;> cases q <;> simp [badd_zero_left, badd_zero_right, badd_self]

private lemma badd_four_swap (a b c d : B4) :
    badd (badd a b) (badd c d) = badd (badd a c) (badd b d) := by
  rw [badd_assoc, ← badd_assoc b c d, badd_comm b c, badd_assoc, ← badd_assoc]

private def lin4 (m0 m1 m2 m3 : B4) (v : B4) : B4 :=
  badd (badd (if v.1 then m0 else bZero) (if v.2.1 then m1 else bZero))
       (badd (if v.2.2.1 then m2 else bZero) (if v.2.2.2 then m3 else bZero))

private def onesB4 : Finset B4 := Finset.univ.filter (fun b => Qb b = true)
private def shiftsB4 : Finset B4 := {b2, b3, b6, b10}

private lemma onesB4_card : onesB4.card = 10 := by decide
private lemma shiftsB4_card : shiftsB4.card = 4 := by decide
private lemma bZero_notMem_onesB4 : bZero ∉ onesB4 := by decide
private lemma bZero_notMem_shiftsB4 : bZero ∉ shiftsB4 := by decide
private lemma b1_ne_bZero : b1 ≠ bZero := by decide
private lemma b4_ne_bZero : b4 ≠ bZero := by decide
private lemma b1_ne_b4 : b1 ≠ b4 := by decide
private lemma b1_notMem_shiftsB4 : b1 ∉ shiftsB4 := by decide
private lemma b4_notMem_shiftsB4 : b4 ∉ shiftsB4 := by decide
private lemma Qb_bZero : Qb bZero = false := by decide
private lemma Qb_b1 : Qb b1 = true := by decide
private lemma Qb_b4 : Qb b4 = false := by decide
private lemma Qb_b1_b4 : Qb (badd b1 b4) = true := by decide
private lemma Qb_shifts : ∀ s ∈ shiftsB4, Qb s = true ∧ Qb (badd b1 s) = true := by decide

private lemma shifts_pin_set : ∀ y : B4, (∀ s ∈ shiftsB4, Qb (badd y s) = true) → y = bZero ∨ y = b1 := by
  decide

private lemma lin4_zero (m0 m1 m2 m3 : B4) : lin4 m0 m1 m2 m3 bZero = bZero := by
  rfl

private lemma lin4_add (m0 m1 m2 m3 x y : B4) :
    lin4 m0 m1 m2 m3 (badd x y) = badd (lin4 m0 m1 m2 m3 x) (lin4 m0 m1 m2 m3 y) := by
  rcases x with ⟨x0, x1, x2, x3⟩
  rcases y with ⟨y0, y1, y2, y3⟩
  simp only [lin4]
  change badd (badd (if xor x0 y0 then m0 else bZero) (if xor x1 y1 then m1 else bZero))
              (badd (if xor x2 y2 then m2 else bZero) (if xor x3 y3 then m3 else bZero)) = _
  symm
  rw [badd_four_swap]
  congr 1 <;> rw [badd_four_swap, badd_ite_xor, badd_ite_xor]

private lemma lin4_id (v : B4) : lin4 b1 b2 b4 b8 v = v := by
  rcases v with ⟨a, b, c, d⟩; cases a <;> cases b <;> cases c <;> cases d <;> rfl

private lemma lin4_isometry_aux :
    ∀ m0 ∈ onesB4, ∀ m1 ∈ onesB4, Qb (badd m0 m1) = true →
    ∀ m2 : B4, Qb (badd m0 m2) = true → Qb (badd m1 m2) = true → Qb (badd (badd m0 m1) m2) = true →
    ∀ m3 : B4, Qb (badd m0 m3) = true → Qb (badd m1 m3) = true → Qb (badd (badd m0 m1) m3) = true →
      Qb (badd m2 m3) = true →
      (∀ v : B4, Qb (lin4 m0 m1 m2 m3 v) = Qb v) ∧
      (∀ v1 v2 : B4, lin4 m0 m1 m2 m3 v1 = lin4 m0 m1 m2 m3 v2 → v1 = v2) := by
  decide

private lemma lin4_isometry (m0 m1 m2 m3 : B4)
    (h : ∀ v ∈ onesB4, Qb (lin4 m0 m1 m2 m3 v) = true) :
    (∀ v : B4, Qb (lin4 m0 m1 m2 m3 v) = Qb v) ∧
    Function.Bijective (lin4 m0 m1 m2 m3) := by
  have hm0 : m0 ∈ onesB4 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [lin4, b1, badd_zero_left, badd_zero_right] using h b1 (by decide)⟩
  have hm1 : m1 ∈ onesB4 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [lin4, b2, badd_zero_left, badd_zero_right] using h b2 (by decide)⟩
  have hm01 : Qb (badd m0 m1) = true := by simpa [lin4, b3, badd_zero_left, badd_zero_right] using h b3 (by decide)
  have hm02 : Qb (badd m0 m2) = true := by simpa [lin4, badd_zero_left, badd_zero_right] using h (true, false, true, false) (by decide)
  have hm12 : Qb (badd m1 m2) = true := by simpa [lin4, b6, badd_zero_left, badd_zero_right] using h b6 (by decide)
  have hm012 : Qb (badd (badd m0 m1) m2) = true := by simpa [lin4, badd_zero_left, badd_zero_right] using h (true, true, true, false) (by decide)
  have hm03 : Qb (badd m0 m3) = true := by simpa [lin4, badd_zero_left, badd_zero_right] using h (true, false, false, true) (by decide)
  have hm13 : Qb (badd m1 m3) = true := by simpa [lin4, b10, badd_zero_left, badd_zero_right] using h b10 (by decide)
  have hm013 : Qb (badd (badd m0 m1) m3) = true := by simpa [lin4, badd_zero_left, badd_zero_right] using h (true, true, false, true) (by decide)
  have hm23 : Qb (badd m2 m3) = true := by simpa [lin4, badd_zero_left, badd_zero_right] using h (false, false, true, true) (by decide)
  obtain ⟨hQ, hinj⟩ := lin4_isometry_aux m0 hm0 m1 hm1 hm01 m2 hm02 hm12 hm012 m3 hm03 hm13 hm013 hm23
  exact ⟨hQ, hinj, Finite.injective_iff_surjective.mp hinj⟩


private def b5 : B4 := (true, false, true, false)
private def b9 : B4 := (true, false, false, true)

private def S3 : Finset B4 := {b1, b2, b5, b9}
private def S5 : Finset B4 := {b2, b3, b6, b9}
private def S35 : Finset B4 := {b3, b5}

private lemma S3_card : S3.card = 4 := by decide
private lemma S5_card : S5.card = 4 := by decide
private lemma S35_card : S35.card = 2 := by decide

private lemma S3_pin : ∀ y : B4,
    (∀ s ∈ S3, Qb (badd y s) = true) ↔ (y = bZero ∨ y = b3) := by
  decide

private lemma S5_pin : ∀ y : B4,
    (∀ s ∈ S5, Qb (badd y s) = true) ↔ (y = bZero ∨ y = b5) := by
  decide

private lemma S35_pin (y1 y2 : B4)
    (h1 : y1 = bZero ∨ y1 = b3) (h2 : y2 = bZero ∨ y2 = b5) :
    (∀ s ∈ S35, Qb (badd (badd y1 y2) s) = true) ↔
      ((y1 = bZero ∧ y2 = bZero) ∨ (y1 = b3 ∧ y2 = b5)) := by
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> decide

private def encQ (q : ZMod 2 × ZMod 2) : B4 :=
  badd (bsmul q.1 b3) (bsmul q.2 b5)

private lemma encQ_add (p q : ZMod 2 × ZMod 2) :
    encQ (p + q) = badd (encQ p) (encQ q) := by
  rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
  revert p1 p2 q1 q2; decide

private lemma encQ_inj : Function.Injective encQ := by
  rintro ⟨p1, p2⟩ ⟨q1, q2⟩ h
  revert p1 p2 q1 q2 h; decide

private lemma Qb_encQ_add (p q : ZMod 2 × ZMod 2) :
    Qb (badd (encQ p) (encQ q)) = true ↔ p ≠ q := by
  rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
  revert p1 p2 q1 q2; decide

private lemma badd_rot7 (a1 a2 a3 a4 a5 a6 a7 : B4) :
    badd a1 (badd a2 (badd a3 (badd a4 (badd a5 (badd a6 a7))))) =
    badd a5 (badd a6 (badd a1 (badd a2 (badd a3 (badd a4 a7))))) := by
  have hmove : ∀ x y z : B4, badd x (badd y z) = badd y (badd x z) := by
    intro x y z; rw [← badd_assoc, badd_comm x y, badd_assoc]
  calc badd a1 (badd a2 (badd a3 (badd a4 (badd a5 (badd a6 a7)))))
      = badd a1 (badd a2 (badd a3 (badd a5 (badd a4 (badd a6 a7))))) := by rw [hmove a4 a5]
    _ = badd a1 (badd a2 (badd a5 (badd a3 (badd a4 (badd a6 a7))))) := by rw [hmove a3 a5]
    _ = badd a1 (badd a5 (badd a2 (badd a3 (badd a4 (badd a6 a7))))) := by rw [hmove a2 a5]
    _ = badd a5 (badd a1 (badd a2 (badd a3 (badd a4 (badd a6 a7))))) := by rw [hmove a1 a5]
    _ = badd a5 (badd a1 (badd a2 (badd a3 (badd a6 (badd a4 a7))))) := by rw [hmove a4 a6]
    _ = badd a5 (badd a1 (badd a2 (badd a6 (badd a3 (badd a4 a7))))) := by rw [hmove a3 a6]
    _ = badd a5 (badd a1 (badd a6 (badd a2 (badd a3 (badd a4 a7))))) := by rw [hmove a2 a6]
    _ = badd a5 (badd a6 (badd a1 (badd a2 (badd a3 (badd a4 a7))))) := by rw [hmove a1 a6]

private lemma zmod2_prod_add_self (x : ZMod 2 × ZMod 2) : x + x = 0 := by
  rcases x with ⟨a, b⟩; revert a b; decide

private lemma permQ_sum_zero (σ : Equiv.Perm (ZMod 2 × ZMod 2)) :
    σ (0, 0) + σ (1, 0) + σ (0, 1) + σ (1, 1) = (0, 0) := by
  have hsum_all : ∑ x : ZMod 2 × ZMod 2, x = (0, 0) := by decide
  have hcomp : ∑ x : ZMod 2 × ZMod 2, σ x = (0, 0) := by
    rw [Equiv.sum_comp σ (fun x => x), hsum_all]
  have huniv : (Finset.univ : Finset (ZMod 2 × ZMod 2)) = {(0, 0), (1, 0), (0, 1), (1, 1)} := by
    decide
  rw [huniv] at hcomp
  have h0 : ((0 : ZMod 2), (0 : ZMod 2)) ∉ ({(1, 0), (0, 1), (1, 1)} : Finset (ZMod 2 × ZMod 2)) := by decide
  have h1 : ((1 : ZMod 2), (0 : ZMod 2)) ∉ ({(0, 1), (1, 1)} : Finset (ZMod 2 × ZMod 2)) := by decide
  have h2 : ((0 : ZMod 2), (1 : ZMod 2)) ∉ ({(1, 1)} : Finset (ZMod 2 × ZMod 2)) := by decide
  rw [Finset.sum_insert h0, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton] at hcomp
  simpa only [add_assoc] using hcomp

private lemma zmod2_four_solve : ∀ a b c d : ZMod 2,
    a + b + c + d = 0 → d = (b + a) + (c + a) + a := by
  decide

private lemma permQ_affine (σ : Equiv.Perm (ZMod 2 × ZMod 2)) (x : ZMod 2 × ZMod 2) :
    let c := σ (0, 0)
    let m0 := σ (1, 0) + c
    let m1 := σ (0, 1) + c
    σ x = (x.1 * m0.1 + x.2 * m1.1 + c.1, x.1 * m0.2 + x.2 * m1.2 + c.2) := by
  dsimp only
  have hz : ∀ a : ZMod 2, a + a = 0 := by decide
  rcases x with ⟨x0, x1⟩
  rcases zmod2_eq_zero_or_one x0 with rfl | rfl <;>
  rcases zmod2_eq_zero_or_one x1 with rfl | rfl
  · simp
  · ext <;> simp [add_assoc, hz]
  · ext <;> simp [add_assoc, hz]
  · have hsum := permQ_sum_zero σ
    have h1 : (σ (0, 0)).1 + (σ (1, 0)).1 + (σ (0, 1)).1 + (σ (1, 1)).1 = 0 :=
      congrArg Prod.fst hsum
    have h2 : (σ (0, 0)).2 + (σ (1, 0)).2 + (σ (0, 1)).2 + (σ (1, 1)).2 = 0 :=
      congrArg Prod.snd hsum
    ext
    · simp only [one_mul, Prod.fst_add]
      exact zmod2_four_solve _ _ _ _ h1
    · simp only [one_mul, Prod.snd_add]
      exact zmod2_four_solve _ _ _ _ h2

private lemma permQ_m0_ne_zero (σ : Equiv.Perm (ZMod 2 × ZMod 2)) :
    σ (1, 0) + σ (0, 0) ≠ (0, 0) := by
  intro h
  have heq : σ (1, 0) = σ (0, 0) := by
    have h1 := congrArg (fun p => p + σ (0, 0)) h
    simp only [add_assoc, zmod2_prod_add_self, add_zero] at h1
    change σ (1, 0) = (0 : ZMod 2 × ZMod 2) + σ (0, 0) at h1
    rwa [zero_add] at h1
  exact absurd (σ.injective heq) (by decide)

private abbrev Idx (n : ℕ) := Fin 4 ⊕ (Fin n × Fin 2 × Fin 2)

private def eIdx (n : ℕ) : Idx n ≃ Fin (4 + 4 * n) where
  toFun
    | Sum.inl j => ⟨j.val, by omega⟩
    | Sum.inr (v, t, c) => ⟨4 + 4 * v.val + 2 * t.val + c.val, by omega⟩
  invFun i :=
    if h : i.val < 4 then Sum.inl ⟨i.val, h⟩
    else Sum.inr (⟨(i.val - 4) / 4, by omega⟩,
                  ⟨((i.val - 4) % 4) / 2, by omega⟩,
                  ⟨(i.val - 4) % 2, by omega⟩)
  left_inv x := by
    rcases x with j | ⟨v, t, c⟩
    · simp [j.isLt]
    · have hge : ¬ (4 + 4 * v.val + 2 * t.val + c.val < 4) := by omega
      simp only [hge, ↓reduceDIte]
      congr 1
      apply Prod.ext
      · apply Fin.ext; dsimp only; omega
      · apply Prod.ext <;> (apply Fin.ext; dsimp only; omega)
  right_inv i := by
    by_cases h : i.val < 4
    · simp [h]
    · simp only [h, ↓reduceDIte]
      apply Fin.ext; dsimp only; omega

private def bCoord (b : B4) : Fin 4 → ZMod 2
  | 0 => b2z b.1
  | 1 => b2z b.2.1
  | 2 => b2z b.2.2.1
  | 3 => b2z b.2.2.2

private lemma bCoord_inj : Function.Injective bCoord := by
  rintro ⟨a1, b1', c1, d1⟩ ⟨a2, b2', c2, d2⟩ h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  simp only [bCoord] at h0 h1 h2 h3
  cases a1 <;> cases a2 <;> cases b1' <;> cases b2' <;>
  cases c1 <;> cases c2 <;> cases d1 <;> cases d2 <;>
  simp_all [b2z]

private def ancW (n : ℕ) (b : B4) : Idx n → ZMod 2 :=
  Sum.elim (bCoord b) (fun _ => 0)

private def dirW (n : ℕ) (v : Fin n) (t c : Fin 2) : Idx n → ZMod 2 :=
  Sum.elim (fun _ => 0) (fun p => if p = (v, t, c) then 1 else 0)

private def unaryW (n : ℕ) (p : Fin n × (ZMod 2 × ZMod 2)) : Idx n → ZMod 2 :=
  dirW n p.1 0 0 + dirW n p.1 1 1 + ancW n (encQ p.2)

private def edgeW (n : ℕ) (e : {p : Fin n × Fin n // p.1 < p.2} × Equiv.Perm (ZMod 2 × ZMod 2)) :
    Idx n → ZMod 2 :=
  let u := e.1.val.1
  let v := e.1.val.2
  let σ := e.2
  let c := σ (0, 0)
  let m0 := σ (1, 0) + c
  let m1 := σ (0, 1) + c
  m0.1 • dirW n u 0 0 + m0.2 • dirW n u 0 1 +
  m1.1 • dirW n u 1 0 + m1.2 • dirW n u 1 1 +
  dirW n v 0 0 + dirW n v 1 1 + ancW n (encQ c)

private def evalC {K : Type} [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (bv : Idx n → K) (w : Idx n → ZMod 2) : K :=
  ∑ idx : Idx n, w idx • bv idx

private lemma evalC_inj {K : Type} [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    {bv : Idx n → K} (hbv : LinearIndependent (ZMod 2) bv) :
    Function.Injective (evalC bv) := by
  intro w1 w2 h
  have h0 : ∑ idx : Idx n, (w1 idx - w2 idx) • bv idx = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr h
  funext idx
  exact sub_eq_zero.mp ((Fintype.linearIndependent_iff.mp hbv) _ h0 idx)

private lemma evalC_zero {K : Type} [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (bv : Idx n → K) : evalC bv 0 = 0 := by
  simp [evalC]

private lemma inv_evalC_ne_zero {K : Type} [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    {bv : Idx n → K} (hbv : LinearIndependent (ZMod 2) bv)
    {w : Idx n → ZMod 2} (hw : w ≠ 0) : (evalC bv w)⁻¹ ≠ 0 := by
  intro h0
  exact hw (evalC_inj hbv ((inv_eq_zero.mp h0).trans (evalC_zero bv).symm))

private lemma evalC_add {K : Type} [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (bv : Idx n → K) (w1 w2 : Idx n → ZMod 2) :
    evalC bv (w1 + w2) = evalC bv w1 + evalC bv w2 := by
  dsimp only [evalC]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro idx _; simp [add_smul]

private lemma evalC_smul {K : Type} [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (bv : Idx n → K) (c : ZMod 2) (w : Idx n → ZMod 2) :
    evalC bv (c • w) = c • evalC bv w := by
  dsimp only [evalC]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro idx _; simp [smul_smul]

private lemma evalC_dir {K : Type} [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (bv : Idx n → K) (v : Fin n) (t c : Fin 2) :
    evalC bv (dirW n v t c) = bv (Sum.inr (v, t, c)) := by
  dsimp only [evalC]
  rw [Fintype.sum_sum_type]
  have hl : ∑ j : Fin 4, dirW n v t c (Sum.inl j) • bv (Sum.inl j) = 0 := by
    apply Finset.sum_eq_zero; intro j _; simp [dirW]
  rw [hl, zero_add]
  rw [Finset.sum_eq_single (v, t, c)]
  · simp [dirW]
  · intro p _ hne; simp [dirW, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma bsmul_b2z' (c : Bool) (m : B4) : bsmul (b2z c) m = if c then m else bZero := by
  cases c <;> rfl

private lemma bsmul_mul_B4 (c d : ZMod 2) (x : B4) :
    bsmul c (bsmul d x) = bsmul (c * d) x := by
  rcases zmod2_eq_zero_or_one c with rfl | rfl <;>
  rcases zmod2_eq_zero_or_one d with rfl | rfl <;> simp [bsmul]

private lemma L_evalC_anc {K : Type} [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (L : K → B4) (hLadd : ∀ x y, L (x + y) = badd (L x) (L y))
    (hLsmul : ∀ (c : ZMod 2) (x : K), L (c • x) = bsmul c (L x))
    (bv : Idx n → K) (b : B4) :
    L (evalC bv (ancW n b)) =
      lin4 (L (bv (Sum.inl 0))) (L (bv (Sum.inl 1))) (L (bv (Sum.inl 2))) (L (bv (Sum.inl 3))) b := by
  dsimp only [evalC]
  rw [Fintype.sum_sum_type]
  have hr : ∑ p : Fin n × Fin 2 × Fin 2, ancW n b (Sum.inr p) • bv (Sum.inr p) = 0 := by
    apply Finset.sum_eq_zero; intro p _; simp [ancW]
  rw [hr, add_zero, Fin.sum_univ_four]
  simp only [ancW, Sum.elim_inl, bCoord, hLadd, hLsmul, bsmul_b2z', lin4]
  rw [badd_assoc]

private lemma ancW_inr (n : ℕ) (b : B4) (p : Fin n × Fin 2 × Fin 2) :
    ancW n b (Sum.inr p) = 0 := rfl

private lemma g1_inr (n : ℕ) (v : Fin n) (t : Fin 2) (s : B4) (p : Fin n × Fin 2 × Fin 2) :
    (dirW n v t 0 + ancW n s) (Sum.inr p) = if p = (v, t, 0) then 1 else 0 := by
  simp [dirW, ancW]

private lemma g2_inr (n : ℕ) (v : Fin n) (t : Fin 2) (s : B4) (p : Fin n × Fin 2 × Fin 2) :
    (dirW n v t 1 + ancW n s) (Sum.inr p) = if p = (v, t, 1) then 1 else 0 := by
  simp [dirW, ancW]

private lemma g3_inr (n : ℕ) (v : Fin n) (t : Fin 2) (s : B4) (p : Fin n × Fin 2 × Fin 2) :
    (dirW n v t 0 + dirW n v t 1 + ancW n s) (Sum.inr p) =
      (if p = (v, t, 0) then 1 else 0) + (if p = (v, t, 1) then 1 else 0) := by
  simp [dirW, ancW]

private lemma un_inr (n : ℕ) (p : Fin n × (ZMod 2 × ZMod 2)) (q : Fin n × Fin 2 × Fin 2) :
    unaryW n p (Sum.inr q) =
      (if q = (p.1, 0, 0) then 1 else 0) + (if q = (p.1, 1, 1) then 1 else 0) := by
  simp [unaryW, dirW, ancW]

private lemma ed_inr (n : ℕ)
    (e : {p : Fin n × Fin n // p.1 < p.2} × Equiv.Perm (ZMod 2 × ZMod 2))
    (q : Fin n × Fin 2 × Fin 2) :
    let u := e.1.val.1; let v := e.1.val.2; let σ := e.2
    let c := σ (0, 0); let m0 := σ (1, 0) + c; let m1 := σ (0, 1) + c
    edgeW n e (Sum.inr q) =
      m0.1 * (if q = (u, 0, 0) then 1 else 0) + m0.2 * (if q = (u, 0, 1) then 1 else 0) +
      m1.1 * (if q = (u, 1, 0) then 1 else 0) + m1.2 * (if q = (u, 1, 1) then 1 else 0) +
      (if q = (v, 0, 0) then 1 else 0) + (if q = (v, 1, 1) then 1 else 0) := by
  simp [edgeW, dirW, ancW, smul_eq_mul]

private def C_anc {K : Type} [Field K] [DecidableEq K] [Algebra (ZMod 2) K] {n : ℕ}
    (bv : Idx n → K) : Finset K :=
  onesB4.image (fun b => (evalC bv (ancW n b))⁻¹)

private def C_g1 {K : Type} [Field K] [DecidableEq K] [Algebra (ZMod 2) K] {n : ℕ}
    (bv : Idx n → K) : Finset K :=
  ((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin 2)) ×ˢ S3).image
    (fun x => (evalC bv (dirW n x.1 x.2.1 0 + ancW n x.2.2))⁻¹)

private def C_g2 {K : Type} [Field K] [DecidableEq K] [Algebra (ZMod 2) K] {n : ℕ}
    (bv : Idx n → K) : Finset K :=
  ((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin 2)) ×ˢ S5).image
    (fun x => (evalC bv (dirW n x.1 x.2.1 1 + ancW n x.2.2))⁻¹)

private def C_g3 {K : Type} [Field K] [DecidableEq K] [Algebra (ZMod 2) K] {n : ℕ}
    (bv : Idx n → K) : Finset K :=
  ((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin 2)) ×ˢ S35).image
    (fun x => (evalC bv (dirW n x.1 x.2.1 0 + dirW n x.1 x.2.1 1 + ancW n x.2.2))⁻¹)

private def C_all {K : Type} [Field K] [DecidableEq K] [Algebra (ZMod 2) K] {n : ℕ}
    (bv : Idx n → K) : Finset K :=
  C_anc bv ∪ C_g1 bv ∪ C_g2 bv ∪ C_g3 bv

private def unaryOf {K : Type} [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (bv : Idx n → K) (p : Fin n × (ZMod 2 × ZMod 2)) : K :=
  (evalC bv (unaryW n p))⁻¹

private def edgeOf {K : Type} [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (bv : Idx n → K) (e : {p : Fin n × Fin n // p.1 < p.2} × Equiv.Perm (ZMod 2 × ZMod 2)) : K :=
  (evalC bv (edgeW n e))⁻¹

private lemma part_card_nz {K : Type} [Field K] [DecidableEq K] [Algebra (ZMod 2) K] {n : ℕ}
    {bv : Idx n → K} (hbv : LinearIndependent (ZMod 2) bv) :
    (C_all bv).card = 10 + 20 * n ∧ ∀ z ∈ C_all bv, z ≠ 0 := by
  have hinj : Function.Injective (fun w : Idx n → ZMod 2 => (evalC bv w)⁻¹) :=
    inv_injective.comp (evalC_inj hbv)
  have hCanc : (C_anc bv).card = 10 := by
    rw [C_anc, Finset.card_image_of_injective, onesB4_card]
    intro b1 b2 h
    apply bCoord_inj; ext j; exact congrFun (hinj h) (Sum.inl j)
  have hCg1 : (C_g1 bv).card = 8 * n := by
    rw [C_g1, Finset.card_image_of_injective]
    · simp [Finset.card_product, S3_card]; ring
    · rintro ⟨v1, t1, s1⟩ ⟨v2, t2, s2⟩ h
      have hw := hinj h
      have h1 := congrFun hw (Sum.inr (v1, t1, 0))
      rw [g1_inr, g1_inr] at h1
      simp only [↓reduceIte] at h1
      have hvt : (v1, t1, (0 : Fin 2)) = (v2, t2, 0) := by
        by_contra hne; rw [if_neg hne] at h1; exact absurd h1 (by decide)
      rcases Prod.ext_iff.mp hvt with ⟨rfl, ht0⟩
      have : t1 = t2 := congrArg Prod.fst ht0
      subst this
      have hs : s1 = s2 := by
        apply bCoord_inj; ext j
        have := congrFun hw (Sum.inl j)
        simpa [dirW, ancW] using this
      rw [hs]
  have hCg2 : (C_g2 bv).card = 8 * n := by
    rw [C_g2, Finset.card_image_of_injective]
    · simp [Finset.card_product, S5_card]; ring
    · rintro ⟨v1, t1, s1⟩ ⟨v2, t2, s2⟩ h
      have hw := hinj h
      have h1 := congrFun hw (Sum.inr (v1, t1, 1))
      rw [g2_inr, g2_inr] at h1
      simp only [↓reduceIte] at h1
      have hvt : (v1, t1, (1 : Fin 2)) = (v2, t2, 1) := by
        by_contra hne; rw [if_neg hne] at h1; exact absurd h1 (by decide)
      rcases Prod.ext_iff.mp hvt with ⟨rfl, ht0⟩
      have : t1 = t2 := congrArg Prod.fst ht0
      subst this
      have hs : s1 = s2 := by
        apply bCoord_inj; ext j
        have := congrFun hw (Sum.inl j)
        simpa [dirW, ancW] using this
      rw [hs]
  have hCg3 : (C_g3 bv).card = 4 * n := by
    rw [C_g3, Finset.card_image_of_injective]
    · simp [Finset.card_product, S35_card]; ring
    · rintro ⟨v1, t1, s1⟩ ⟨v2, t2, s2⟩ h
      have hw := hinj h
      have h1 := congrFun hw (Sum.inr (v1, t1, 0))
      rw [g3_inr, g3_inr] at h1
      simp only [↓reduceIte, Prod.mk.injEq, show (0 : Fin 2) ≠ 1 by decide, and_false, add_zero] at h1
      have hvt : v1 = v2 ∧ t1 = t2 := by
        by_contra hne; simp [hne] at h1
      rcases hvt with ⟨rfl, rfl⟩
      have hs : s1 = s2 := by
        apply bCoord_inj; ext j
        have := congrFun hw (Sum.inl j)
        simpa [dirW, ancW] using this
      rw [hs]
  have hd_anc_g1 : Disjoint (C_anc bv) (C_g1 bv) := by
    rw [Finset.disjoint_left]; intro z h1 h2
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨⟨v, t, s⟩, _, heq⟩ := Finset.mem_image.mp h2
    have hw := congrFun (hinj heq) (Sum.inr (v, t, 0))
    rw [g1_inr, ancW_inr] at hw; simp at hw
  have hd_anc_g2 : Disjoint (C_anc bv) (C_g2 bv) := by
    rw [Finset.disjoint_left]; intro z h1 h2
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨⟨v, t, s⟩, _, heq⟩ := Finset.mem_image.mp h2
    have hw := congrFun (hinj heq) (Sum.inr (v, t, 1))
    rw [g2_inr, ancW_inr] at hw; simp at hw
  have hd_anc_g3 : Disjoint (C_anc bv) (C_g3 bv) := by
    rw [Finset.disjoint_left]; intro z h1 h2
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨⟨v, t, s⟩, _, heq⟩ := Finset.mem_image.mp h2
    have hw := congrFun (hinj heq) (Sum.inr (v, t, 0))
    rw [g3_inr, ancW_inr] at hw; simp at hw
  have hd_g1_g2 : Disjoint (C_g1 bv) (C_g2 bv) := by
    rw [Finset.disjoint_left]; intro z h1 h2
    obtain ⟨⟨v1, t1, s1⟩, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨⟨v2, t2, s2⟩, _, heq⟩ := Finset.mem_image.mp h2
    have hw := congrFun (hinj heq) (Sum.inr (v1, t1, 0))
    rw [g1_inr, g2_inr] at hw; simp at hw
  have hd_g1_g3 : Disjoint (C_g1 bv) (C_g3 bv) := by
    rw [Finset.disjoint_left]; intro z h1 h2
    obtain ⟨⟨v1, t1, s1⟩, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨⟨v2, t2, s2⟩, _, heq⟩ := Finset.mem_image.mp h2
    have hw := congrFun (hinj heq) (Sum.inr (v2, t2, 1))
    rw [g1_inr, g3_inr] at hw; simp at hw
  have hd_g2_g3 : Disjoint (C_g2 bv) (C_g3 bv) := by
    rw [Finset.disjoint_left]; intro z h1 h2
    obtain ⟨⟨v1, t1, s1⟩, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨⟨v2, t2, s2⟩, _, heq⟩ := Finset.mem_image.mp h2
    have hw := congrFun (hinj heq) (Sum.inr (v2, t2, 0))
    rw [g2_inr, g3_inr] at hw; simp at hw
  have hd12 : Disjoint (C_anc bv ∪ C_g1 bv) (C_g2 bv) :=
    Finset.disjoint_union_left.mpr ⟨hd_anc_g2, hd_g1_g2⟩
  have hd123 : Disjoint (C_anc bv ∪ C_g1 bv ∪ C_g2 bv) (C_g3 bv) :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hd_anc_g3, hd_g1_g3⟩, hd_g2_g3⟩
  constructor
  · rw [C_all, Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12,
      Finset.card_union_of_disjoint hd_anc_g1, hCanc, hCg1, hCg2, hCg3]
    omega
  · intro z hz
    simp only [C_all, Finset.mem_union] at hz
    rcases hz with ((hz | hz) | hz) | hz
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hz
      apply inv_evalC_ne_zero hbv
      intro h0
      have hb0 : b = bZero := bCoord_inj (by
        ext j
        have := congrFun h0 (Sum.inl j)
        fin_cases j <;> simpa [ancW, bCoord, bZero, b2z] using this)
      subst hb0; exact bZero_notMem_onesB4 hb
    · obtain ⟨⟨v, t, s⟩, _, rfl⟩ := Finset.mem_image.mp hz
      apply inv_evalC_ne_zero hbv
      intro h0; have := congrFun h0 (Sum.inr (v, t, 0)); rw [g1_inr] at this; simp at this
    · obtain ⟨⟨v, t, s⟩, _, rfl⟩ := Finset.mem_image.mp hz
      apply inv_evalC_ne_zero hbv
      intro h0; have := congrFun h0 (Sum.inr (v, t, 1)); rw [g2_inr] at this; simp at this
    · obtain ⟨⟨v, t, s⟩, _, rfl⟩ := Finset.mem_image.mp hz
      apply inv_evalC_ne_zero hbv
      intro h0; have := congrFun h0 (Sum.inr (v, t, 0)); rw [g3_inr] at this; simp at this

private lemma part_inj_disj {K : Type} [Field K] [DecidableEq K] [Algebra (ZMod 2) K] {n : ℕ}
    {bv : Idx n → K} (hbv : LinearIndependent (ZMod 2) bv) :
    Function.Injective (unaryOf bv) ∧
    Function.Injective (edgeOf bv) ∧
    (∀ p, unaryOf bv p ≠ 0 ∧ unaryOf bv p ∉ C_all bv) ∧
    (∀ e, edgeOf bv e ≠ 0 ∧ edgeOf bv e ∉ C_all bv ∧ ∀ p, edgeOf bv e ≠ unaryOf bv p) := by
  have hinj : Function.Injective (fun w : Idx n → ZMod 2 => (evalC bv w)⁻¹) :=
    inv_injective.comp (evalC_inj hbv)
  have hedge_supp : ∀ (e : {p : Fin n × Fin n // p.1 < p.2} × Equiv.Perm (ZMod 2 × ZMod 2)),
      (∃ t c, edgeW n e (Sum.inr (e.1.val.1, t, c)) ≠ 0) ∧
      edgeW n e (Sum.inr (e.1.val.2, 0, 0)) = 1 ∧
      ∀ w : Fin n, w ≠ e.1.val.1 → w ≠ e.1.val.2 → ∀ t c, edgeW n e (Sum.inr (w, t, c)) = 0 := by
    intro e
    have huv : e.1.val.1 ≠ e.1.val.2 := ne_of_lt e.1.property
    refine ⟨?_, ?_, ?_⟩
    · have hm0 := permQ_m0_ne_zero e.2
      by_cases h1 : (e.2 (1, 0) + e.2 (0, 0)).1 = 1
      · refine ⟨0, 0, ?_⟩
        rw [ed_inr]; simp [huv, h1]
      · have h2 : (e.2 (1, 0) + e.2 (0, 0)).2 = 1 := by
          rcases zmod2_eq_zero_or_one (e.2 (1, 0) + e.2 (0, 0)).1 with ha | ha
          · rcases zmod2_eq_zero_or_one (e.2 (1, 0) + e.2 (0, 0)).2 with hb | hb
            · exfalso; exact hm0 (Prod.ext ha hb)
            · exact hb
          · exact absurd ha h1
        refine ⟨0, 1, ?_⟩
        rw [ed_inr]; simp [huv, h2]
    · rw [ed_inr]; simp [huv.symm]
    · intro w hwu hwv t c
      rw [ed_inr]; simp [hwu, hwv]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨v1, q1⟩ ⟨v2, q2⟩ h
    have hw := hinj h
    have h1 := congrFun hw (Sum.inr (v1, 0, 0))
    rw [un_inr, un_inr] at h1
    simp only [↓reduceIte, Prod.mk.injEq, show (0 : Fin 2) ≠ 1 by decide, and_false, add_zero] at h1
    have hv : v1 = v2 := by
      by_contra hne; rw [if_neg (by simp [hne])] at h1; exact absurd h1 (by decide)
    subst hv
    have hq : q1 = q2 := by
      apply encQ_inj; apply bCoord_inj; ext j
      have := congrFun hw (Sum.inl j); simpa [unaryW, dirW, ancW] using this
    rw [hq]
  · intro e1 e2 h
    have hw := hinj h
    rcases hedge_supp e1 with ⟨⟨tu1, cu1, hu1nz⟩, hv1nz, _⟩
    rcases hedge_supp e2 with ⟨_, _, hzero2⟩
    have hu1_in : e1.1.val.1 = e2.1.val.1 ∨ e1.1.val.1 = e2.1.val.2 := by
      by_contra hnot; push Not at hnot
      have h0 := hzero2 e1.1.val.1 hnot.1 hnot.2 tu1 cu1
      rw [← congrFun hw (Sum.inr (e1.1.val.1, tu1, cu1))] at h0
      exact hu1nz h0
    have hv1_in : e1.1.val.2 = e2.1.val.1 ∨ e1.1.val.2 = e2.1.val.2 := by
      by_contra hnot; push Not at hnot
      have h0 := hzero2 e1.1.val.2 hnot.1 hnot.2 0 0
      rw [← congrFun hw (Sum.inr (e1.1.val.2, 0, 0)), hv1nz] at h0
      exact absurd h0 (by decide)
    have hp1 : e1.1 = e2.1 := by
      apply Subtype.ext; apply Prod.ext
      · rcases hu1_in with h1 | h1 <;> rcases hv1_in with h2 | h2
        · exact h1
        · exact h1
        · exfalso; have ha := e1.1.property; have hb := e2.1.property
          rw [h1, h2] at ha; exact lt_asymm ha hb
        · exfalso; have ha := e1.1.property; rw [h1, h2] at ha; exact lt_irrefl _ ha
      · rcases hu1_in with h1 | h1 <;> rcases hv1_in with h2 | h2
        · exfalso; have ha := e1.1.property; rw [h1, h2] at ha; exact lt_irrefl _ ha
        · exact h2
        · exfalso; have ha := e1.1.property; have hb := e2.1.property
          rw [h1, h2] at ha; exact lt_asymm ha hb
        · exact h2
    rcases e1 with ⟨p1, σ1⟩; rcases e2 with ⟨p2, σ2⟩
    dsimp only at hp1; subst hp1
    have huv : p1.val.1 ≠ p1.val.2 := ne_of_lt p1.property
    have hc_eq : σ1 (0, 0) = σ2 (0, 0) := by
      apply encQ_inj; apply bCoord_inj; ext j
      have := congrFun hw (Sum.inl j); simpa [edgeW, dirW, ancW] using this
    have hread : ∀ (σ : Equiv.Perm (ZMod 2 × ZMod 2)),
        edgeW n (p1, σ) (Sum.inr (p1.val.1, 0, 0)) = (σ (1, 0) + σ (0, 0)).1 ∧
        edgeW n (p1, σ) (Sum.inr (p1.val.1, 0, 1)) = (σ (1, 0) + σ (0, 0)).2 ∧
        edgeW n (p1, σ) (Sum.inr (p1.val.1, 1, 0)) = (σ (0, 1) + σ (0, 0)).1 ∧
        edgeW n (p1, σ) (Sum.inr (p1.val.1, 1, 1)) = (σ (0, 1) + σ (0, 0)).2 := by
      intro σ
      refine ⟨?_, ?_, ?_, ?_⟩ <;> (rw [ed_inr]; simp [huv])
    have hm0_eq : σ1 (1, 0) + σ1 (0, 0) = σ2 (1, 0) + σ2 (0, 0) := by
      apply Prod.ext
      · rw [← (hread σ1).1, ← (hread σ2).1]; exact congrFun hw (Sum.inr (p1.val.1, 0, 0))
      · rw [← (hread σ1).2.1, ← (hread σ2).2.1]; exact congrFun hw (Sum.inr (p1.val.1, 0, 1))
    have hm1_eq : σ1 (0, 1) + σ1 (0, 0) = σ2 (0, 1) + σ2 (0, 0) := by
      apply Prod.ext
      · rw [← (hread σ1).2.2.1, ← (hread σ2).2.2.1]; exact congrFun hw (Sum.inr (p1.val.1, 1, 0))
      · rw [← (hread σ1).2.2.2, ← (hread σ2).2.2.2]; exact congrFun hw (Sum.inr (p1.val.1, 1, 1))
    have hσ_eq : σ1 = σ2 := by
      apply Equiv.ext; intro x
      rw [permQ_affine σ1 x, permQ_affine σ2 x, hm0_eq, hm1_eq, hc_eq]
    rw [hσ_eq]
  · intro p
    constructor
    · apply inv_evalC_ne_zero hbv
      intro h0; have := congrFun h0 (Sum.inr (p.1, 0, 0)); rw [un_inr] at this; simp at this
    · intro hmem
      simp only [C_all, Finset.mem_union] at hmem
      rcases hmem with ((hmem | hmem) | hmem) | hmem
      · obtain ⟨b, _, heq⟩ := Finset.mem_image.mp hmem
        have hw := congrFun (hinj heq) (Sum.inr (p.1, 0, 0))
        rw [ancW_inr, un_inr] at hw; simp at hw
      · obtain ⟨⟨v, t, s⟩, _, heq⟩ := Finset.mem_image.mp hmem
        have hw := congrFun (hinj heq) (Sum.inr (p.1, 1, 1))
        rw [g1_inr, un_inr] at hw; simp at hw
      · obtain ⟨⟨v, t, s⟩, _, heq⟩ := Finset.mem_image.mp hmem
        have hw := congrFun (hinj heq) (Sum.inr (p.1, 0, 0))
        rw [g2_inr, un_inr] at hw; simp at hw
      · obtain ⟨⟨v, t, s⟩, _, heq⟩ := Finset.mem_image.mp hmem
        have hw0 := congrFun (hinj heq) (Sum.inr (p.1, 0, 0))
        have hw1 := congrFun (hinj heq) (Sum.inr (p.1, 1, 1))
        rw [g3_inr, un_inr] at hw0 hw1
        simp only [↓reduceIte, Prod.mk.injEq, show (0 : Fin 2) ≠ 1 by decide,
          show (1 : Fin 2) ≠ 0 by decide, and_false, add_zero, zero_add] at hw0 hw1
        have ht0 : t = 0 := by
          by_contra hne; simp [Ne.symm hne] at hw0
        have ht1 : t = 1 := by
          by_contra hne; simp [Ne.symm hne] at hw1
        rw [ht0] at ht1; exact absurd ht1 (by decide)
  · intro e
    rcases hedge_supp e with ⟨⟨tu, cu, hunz⟩, hvnz, _⟩
    have huv : e.1.val.1 ≠ e.1.val.2 := ne_of_lt e.1.property
    refine ⟨?_, ?_, ?_⟩
    · apply inv_evalC_ne_zero hbv
      intro h0
      have := congrFun h0 (Sum.inr (e.1.val.2, 0, 0))
      rw [hvnz] at this; simp at this
    · intro hmem
      simp only [C_all, Finset.mem_union] at hmem
      rcases hmem with ((hmem | hmem) | hmem) | hmem
      · obtain ⟨b, _, heq⟩ := Finset.mem_image.mp hmem
        have hw := congrFun (hinj heq) (Sum.inr (e.1.val.2, 0, 0))
        rw [ancW_inr, hvnz] at hw; simp at hw
      · obtain ⟨⟨v, t, s⟩, _, heq⟩ := Finset.mem_image.mp hmem
        by_cases hv : v = e.1.val.2
        · have hw := congrFun (hinj heq) (Sum.inr (e.1.val.1, tu, cu))
          rw [g1_inr] at hw; simp [hv, huv] at hw; exact hunz hw.symm
        · have hw := congrFun (hinj heq) (Sum.inr (e.1.val.2, 0, 0))
          rw [g1_inr, hvnz] at hw; simp [Ne.symm hv] at hw
      · obtain ⟨⟨v, t, s⟩, _, heq⟩ := Finset.mem_image.mp hmem
        by_cases hv : v = e.1.val.2
        · have hw := congrFun (hinj heq) (Sum.inr (e.1.val.1, tu, cu))
          rw [g2_inr] at hw; simp [hv, huv] at hw; exact hunz hw.symm
        · have hw := congrFun (hinj heq) (Sum.inr (e.1.val.2, 0, 0))
          rw [g2_inr, hvnz] at hw; simp [Ne.symm hv] at hw
      · obtain ⟨⟨v, t, s⟩, _, heq⟩ := Finset.mem_image.mp hmem
        by_cases hv : v = e.1.val.2
        · have hw := congrFun (hinj heq) (Sum.inr (e.1.val.1, tu, cu))
          rw [g3_inr] at hw; simp [hv, huv] at hw; exact hunz hw.symm
        · have hw := congrFun (hinj heq) (Sum.inr (e.1.val.2, 0, 0))
          rw [g3_inr, hvnz] at hw; simp [Ne.symm hv] at hw
    · intro p heq
      have hw := hinj heq
      by_cases hv : p.1 = e.1.val.2
      · have h1 := congrFun hw (Sum.inr (e.1.val.1, tu, cu))
        rw [un_inr] at h1; simp [hv, huv] at h1; exact hunz h1
      · have h1 := congrFun hw (Sum.inr (e.1.val.2, 0, 0))
        rw [un_inr, hvnz] at h1; simp [Ne.symm hv] at h1



private lemma evalC_anc_b1 {K : Type} [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (bv : Idx n → K) : evalC bv (ancW n b1) = bv (Sum.inl 0) := by
  dsimp only [evalC]
  rw [Fintype.sum_sum_type]
  have hr : ∑ p : Fin n × Fin 2 × Fin 2, ancW n b1 (Sum.inr p) • bv (Sum.inr p) = 0 := by
    apply Finset.sum_eq_zero; intro p _; simp [ancW]
  rw [hr, add_zero, Fin.sum_univ_four]
  simp [ancW, bCoord, b1, b2z]

private lemma evalC_anc_b2 {K : Type} [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (bv : Idx n → K) : evalC bv (ancW n b2) = bv (Sum.inl 1) := by
  dsimp only [evalC]
  rw [Fintype.sum_sum_type]
  have hr : ∑ p : Fin n × Fin 2 × Fin 2, ancW n b2 (Sum.inr p) • bv (Sum.inr p) = 0 := by
    apply Finset.sum_eq_zero; intro p _; simp [ancW]
  rw [hr, add_zero, Fin.sum_univ_four]
  simp [ancW, bCoord, b2, b2z]

private lemma evalC_anc_b4 {K : Type} [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (bv : Idx n → K) : evalC bv (ancW n b4) = bv (Sum.inl 2) := by
  dsimp only [evalC]
  rw [Fintype.sum_sum_type]
  have hr : ∑ p : Fin n × Fin 2 × Fin 2, ancW n b4 (Sum.inr p) • bv (Sum.inr p) = 0 := by
    apply Finset.sum_eq_zero; intro p _; simp [ancW]
  rw [hr, add_zero, Fin.sum_univ_four]
  simp [ancW, bCoord, b4, b2z]

private lemma evalC_anc_b8 {K : Type} [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (bv : Idx n → K) : evalC bv (ancW n b8) = bv (Sum.inl 3) := by
  dsimp only [evalC]
  rw [Fintype.sum_sum_type]
  have hr : ∑ p : Fin n × Fin 2 × Fin 2, ancW n b8 (Sum.inr p) • bv (Sum.inr p) = 0 := by
    apply Finset.sum_eq_zero; intro p _; simp [ancW]
  rw [hr, add_zero, Fin.sum_univ_four]
  simp [ancW, bCoord, b8, b2z]

private lemma part_forward_linear {K : Type} [Field K] [DecidableEq K] [Algebra (ZMod 2) K] {n : ℕ}
    (bv : Idx n → K)
    (U : Finset (Fin n × (ZMod 2 × ZMod 2)))
    (A : Finset ({p : Fin n × Fin n // p.1 < p.2} × Equiv.Perm (ZMod 2 × ZMod 2)))
    (L : K → B4)
    (hL0 : L 0 = bZero)
    (hLadd : ∀ x y, L (x + y) = badd (L x) (L y))
    (hLsmul : ∀ (c : ZMod 2) (x : K), L (c • x) = bsmul c (L x))
    (hY : ∀ z ∈ C_all bv ∪ U.image (unaryOf bv) ∪ A.image (edgeOf bv),
      Qb (L z⁻¹) = true) :
    ∃ (L' : K → B4) (f : Fin n → ZMod 2 × ZMod 2),
      (∀ x, Qb (L' x) = Qb (L x)) ∧
      L' 0 = bZero ∧
      (∀ x y, L' (x + y) = badd (L' x) (L' y)) ∧
      (∀ (c : ZMod 2) (x : K), L' (c • x) = bsmul c (L' x)) ∧
      L' (bv (Sum.inl 0)) = b1 ∧
      L' (bv (Sum.inl 1)) = b2 ∧
      L' (bv (Sum.inl 2)) = b4 ∧
      L' (bv (Sum.inl 3)) = b8 ∧
      (∀ v t, L' (bv (Sum.inr (v, t, 0))) = bsmul (if t = 0 then (f v).1 else (f v).2) b3) ∧
      (∀ v t, L' (bv (Sum.inr (v, t, 1))) = bsmul (if t = 0 then (f v).1 else (f v).2) b5) ∧
      (∀ p ∈ U, f p.1 ≠ p.2) ∧
      (∀ e ∈ A, f e.1.val.2 ≠ e.2 (f e.1.val.1)) := by
  let m0 := L (bv (Sum.inl 0))
  let m1 := L (bv (Sum.inl 1))
  let m2 := L (bv (Sum.inl 2))
  let m3 := L (bv (Sum.inl 3))
  have hLanc : ∀ b : B4, L (evalC bv (ancW n b)) = lin4 m0 m1 m2 m3 b :=
    fun b => L_evalC_anc L hLadd hLsmul bv b
  have hones : ∀ b ∈ onesB4, Qb (lin4 m0 m1 m2 m3 b) = true := by
    intro b hb
    rw [← hLanc b]
    have hz : (evalC bv (ancW n b))⁻¹ ∈ C_all bv ∪ U.image (unaryOf bv) ∪ A.image (edgeOf bv) :=
      Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ hb)))))
    have hq := hY _ hz
    rwa [inv_inv] at hq
  obtain ⟨hΦQ, hΦbij⟩ := lin4_isometry m0 m1 m2 m3 hones
  let Φe : Equiv.Perm B4 := Equiv.ofBijective (lin4 m0 m1 m2 m3) hΦbij
  let L' : K → B4 := fun x => Φe.symm (L x)
  have hL'Q : ∀ x : K, Qb (L' x) = Qb (L x) := by
    intro x
    have h1 : Φe (L' x) = L x := Φe.apply_symm_apply (L x)
    rw [← h1]; exact (hΦQ (L' x)).symm
  have hL'0 : L' 0 = bZero := by
    apply Φe.injective; rw [Φe.apply_symm_apply, hL0]; exact (lin4_zero m0 m1 m2 m3).symm
  have hL'add : ∀ x y : K, L' (x + y) = badd (L' x) (L' y) := by
    intro x y
    apply Φe.injective
    rw [Φe.apply_symm_apply, hLadd]
    change badd (L x) (L y) = lin4 m0 m1 m2 m3 (badd (L' x) (L' y))
    rw [lin4_add]
    have hx : lin4 m0 m1 m2 m3 (L' x) = L x := Φe.apply_symm_apply (L x)
    have hy : lin4 m0 m1 m2 m3 (L' y) = L y := Φe.apply_symm_apply (L y)
    rw [hx, hy]
  have hL'smul : ∀ (c : ZMod 2) (x : K), L' (c • x) = bsmul c (L' x) := by
    intro c x
    rcases zmod2_eq_zero_or_one c with rfl | rfl
    · rw [zero_smul, hL'0]; rfl
    · rw [one_smul]; rfl
  have hL'anc : ∀ b : B4, L' (evalC bv (ancW n b)) = b := by
    intro b; apply Φe.injective; rw [Φe.apply_symm_apply]; exact hLanc b
  have hY' : ∀ z ∈ C_all bv ∪ U.image (unaryOf bv) ∪ A.image (edgeOf bv),
      Qb (L' z⁻¹) = true := fun z hz => by rw [hL'Q]; exact hY z hz
  have hpin : ∀ (v : Fin n) (t : Fin 2),
      (L' (bv (Sum.inr (v, t, 0))) = bZero ∧ L' (bv (Sum.inr (v, t, 1))) = bZero) ∨
      (L' (bv (Sum.inr (v, t, 0))) = b3 ∧ L' (bv (Sum.inr (v, t, 1))) = b5) := by
    intro v t
    have h0 : L' (bv (Sum.inr (v, t, 0))) = bZero ∨ L' (bv (Sum.inr (v, t, 0))) = b3 := by
      rw [← S3_pin]
      intro s hs
      have hz : (evalC bv (dirW n v t 0 + ancW n s))⁻¹ ∈
          C_all bv ∪ U.image (unaryOf bv) ∪ A.image (edgeOf bv) := by
        refine Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))))
        exact Finset.mem_image.mpr ⟨(v, t, s),
          Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨Finset.mem_univ _, hs⟩⟩, rfl⟩
      have hq := hY' _ hz
      rw [inv_inv, evalC_add, hL'add, evalC_dir, hL'anc] at hq
      exact hq
    have h1 : L' (bv (Sum.inr (v, t, 1))) = bZero ∨ L' (bv (Sum.inr (v, t, 1))) = b5 := by
      rw [← S5_pin]
      intro s hs
      have hz : (evalC bv (dirW n v t 1 + ancW n s))⁻¹ ∈
          C_all bv ∪ U.image (unaryOf bv) ∪ A.image (edgeOf bv) := by
        refine Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_union_right _ ?_)))
        exact Finset.mem_image.mpr ⟨(v, t, s),
          Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨Finset.mem_univ _, hs⟩⟩, rfl⟩
      have hq := hY' _ hz
      rw [inv_inv, evalC_add, hL'add, evalC_dir, hL'anc] at hq
      exact hq
    rw [← S35_pin _ _ h0 h1]
    intro s hs
    have hz : (evalC bv (dirW n v t 0 + dirW n v t 1 + ancW n s))⁻¹ ∈
        C_all bv ∪ U.image (unaryOf bv) ∪ A.image (edgeOf bv) := by
      refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
      exact Finset.mem_image.mpr ⟨(v, t, s),
        Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨Finset.mem_univ _, hs⟩⟩, rfl⟩
    have hq := hY' _ hz
    rw [inv_inv, evalC_add, evalC_add, hL'add, hL'add, evalC_dir, evalC_dir, hL'anc] at hq
    exact hq
  let bitVal : Fin n → Fin 2 → ZMod 2 :=
    fun v t => if L' (bv (Sum.inr (v, t, 0))) = b3 then 1 else 0
  have hdir0 : ∀ v t, L' (bv (Sum.inr (v, t, 0))) = bsmul (bitVal v t) b3 := by
    intro v t
    rcases hpin v t with ⟨h0, _⟩ | ⟨h0, _⟩
    · have hne : bZero ≠ b3 := by decide
      simp [bitVal, h0, hne, bsmul]
    · simp [bitVal, h0, bsmul]
  have hdir1 : ∀ v t, L' (bv (Sum.inr (v, t, 1))) = bsmul (bitVal v t) b5 := by
    intro v t
    rcases hpin v t with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · have hne : bZero ≠ b3 := by decide
      simp [bitVal, h0, h1, hne, bsmul]
    · simp [bitVal, h0, h1, bsmul]
  let f : Fin n → ZMod 2 × ZMod 2 := fun v => (bitVal v 0, bitVal v 1)
  refine ⟨L', f, hL'Q, hL'0, hL'add, hL'smul, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← evalC_anc_b1 bv]; exact hL'anc b1
  · rw [← evalC_anc_b2 bv]; exact hL'anc b2
  · rw [← evalC_anc_b4 bv]; exact hL'anc b4
  · rw [← evalC_anc_b8 bv]; exact hL'anc b8
  · intro v t; fin_cases t <;> exact hdir0 v _
  · intro v t; fin_cases t <;> exact hdir1 v _
  · intro p hp
    have hz : unaryOf bv p ∈ C_all bv ∪ U.image (unaryOf bv) ∪ A.image (edgeOf bv) :=
      Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))
    have hq := hY' _ hz
    dsimp only [unaryOf, unaryW] at hq
    rw [inv_inv, evalC_add, evalC_add, hL'add, hL'add, evalC_dir, evalC_dir,
      hL'anc, hdir0, hdir1] at hq
    exact (Qb_encQ_add (f p.1) p.2).mp hq
  · intro e he
    have hz : edgeOf bv e ∈ C_all bv ∪ U.image (unaryOf bv) ∪ A.image (edgeOf bv) :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)
    have hq := hY' _ hz
    let u0 := e.1.val.1; let v0 := e.1.val.2; let σ := e.2
    let c := σ (0, 0); let m0 := σ (1, 0) + c; let m1 := σ (0, 1) + c
    have hL'edge : L' (evalC bv (edgeW n e)) = badd (encQ (f v0)) (encQ (σ (f u0))) := by
      dsimp only [edgeW]
      simp only [evalC_add, evalC_smul, hL'add, hL'smul, evalC_dir, hL'anc, hdir0, hdir1,
        bsmul_mul_B4]
      have hpart0 : badd (bsmul (m0.1 * bitVal u0 0) b3) (bsmul (m0.2 * bitVal u0 0) b5) =
          encQ (bitVal u0 0 * m0.1, bitVal u0 0 * m0.2) := by
        simp only [encQ, mul_comm]
      have hpart1 : badd (bsmul (m1.1 * bitVal u0 1) b3) (bsmul (m1.2 * bitVal u0 1) b5) =
          encQ (bitVal u0 1 * m1.1, bitVal u0 1 * m1.2) := by
        simp only [encQ, mul_comm]
      have hpartv : badd (bsmul (bitVal v0 0) b3) (bsmul (bitVal v0 1) b5) = encQ (f v0) := rfl
      have hσ_eq : encQ (σ (f u0)) =
          badd (badd (encQ (bitVal u0 0 * m0.1, bitVal u0 0 * m0.2))
                     (encQ (bitVal u0 1 * m1.1, bitVal u0 1 * m1.2)))
               (encQ c) := by
        rw [permQ_affine σ (f u0), ← encQ_add, ← encQ_add]
        rfl
      rw [hσ_eq, ← hpart0, ← hpart1, ← hpartv]
      simp only [badd_assoc]
      exact badd_rot7 _ _ _ _ _ _ _
    dsimp only [edgeOf] at hq
    rw [inv_inv, hL'edge] at hq
    exact (Qb_encQ_add (f v0) (σ (f u0))).mp hq

private lemma part_backward_linear {K : Type} [Field K] [DecidableEq K] [Algebra (ZMod 2) K] {n : ℕ}
    (bv : Idx n → K)
    (U : Finset (Fin n × (ZMod 2 × ZMod 2)))
    (A : Finset ({p : Fin n × Fin n // p.1 < p.2} × Equiv.Perm (ZMod 2 × ZMod 2)))
    (f : Fin n → ZMod 2 × ZMod 2)
    (hU : ∀ p ∈ U, f p.1 ≠ p.2)
    (hA : ∀ e ∈ A, f e.1.val.2 ≠ e.2 (f e.1.val.1))
    (L : K → B4)
    (hLadd : ∀ x y, L (x + y) = badd (L x) (L y))
    (hLsmul : ∀ (c : ZMod 2) (x : K), L (c • x) = bsmul c (L x))
    (hL0 : L (bv (Sum.inl 0)) = b1)
    (hL1 : L (bv (Sum.inl 1)) = b2)
    (hL2 : L (bv (Sum.inl 2)) = b4)
    (hL3 : L (bv (Sum.inl 3)) = b8)
    (hL_dir0 : ∀ v t, L (bv (Sum.inr (v, t, 0))) = bsmul (if t = 0 then (f v).1 else (f v).2) b3)
    (hL_dir1 : ∀ v t, L (bv (Sum.inr (v, t, 1))) = bsmul (if t = 0 then (f v).1 else (f v).2) b5) :
    ∀ z ∈ C_all bv ∪ U.image (unaryOf bv) ∪ A.image (edgeOf bv),
      Qb (L z⁻¹) = true := by
  have hL_anc : ∀ b : B4, L (evalC bv (ancW n b)) = b := by
    intro b
    rw [L_evalC_anc L hLadd hLsmul bv b, hL0, hL1, hL2, hL3]
    exact lin4_id b
  intro z hz
  simp only [C_all, C_anc, C_g1, C_g2, C_g3, Finset.mem_union, Finset.mem_image] at hz
  rcases hz with ((((⟨b, hb, rfl⟩ | ⟨⟨v, t, s⟩, hmem, rfl⟩) | ⟨⟨v, t, s⟩, hmem, rfl⟩) |
      ⟨⟨v, t, s⟩, hmem, rfl⟩) | ⟨p, hp, rfl⟩) | ⟨e, he, rfl⟩
  · rw [inv_inv]; change Qb (L (evalC bv (ancW n b))) = true
    rw [hL_anc]; exact (Finset.mem_filter.mp hb).2
  · have hs : s ∈ S3 := (Finset.mem_product.mp (Finset.mem_product.mp hmem).2).2
    rw [inv_inv]; change Qb (L (evalC bv (dirW n v t 0 + ancW n s))) = true
    rw [evalC_add, hLadd, evalC_dir, hL_anc, hL_dir0]
    have hpin_s : bsmul (if t = 0 then (f v).1 else (f v).2) b3 = bZero ∨
        bsmul (if t = 0 then (f v).1 else (f v).2) b3 = b3 := by
      rcases zmod2_eq_zero_or_one (if t = 0 then (f v).1 else (f v).2) with h | h <;> simp [h, bsmul]
    exact (S3_pin _).mpr hpin_s s hs
  · have hs : s ∈ S5 := (Finset.mem_product.mp (Finset.mem_product.mp hmem).2).2
    rw [inv_inv]; change Qb (L (evalC bv (dirW n v t 1 + ancW n s))) = true
    rw [evalC_add, hLadd, evalC_dir, hL_anc, hL_dir1]
    have hpin_s : bsmul (if t = 0 then (f v).1 else (f v).2) b5 = bZero ∨
        bsmul (if t = 0 then (f v).1 else (f v).2) b5 = b5 := by
      rcases zmod2_eq_zero_or_one (if t = 0 then (f v).1 else (f v).2) with h | h <;> simp [h, bsmul]
    exact (S5_pin _).mpr hpin_s s hs
  · have hs : s ∈ S35 := (Finset.mem_product.mp (Finset.mem_product.mp hmem).2).2
    rw [inv_inv]; change Qb (L (evalC bv (dirW n v t 0 + dirW n v t 1 + ancW n s))) = true
    rw [evalC_add, evalC_add, hLadd, hLadd, evalC_dir, evalC_dir, hL_anc, hL_dir0, hL_dir1]
    rcases zmod2_eq_zero_or_one (if t = 0 then (f v).1 else (f v).2) with h | h
    · rw [h]; exact ((S35_pin bZero bZero (Or.inl rfl) (Or.inl rfl)).mpr (Or.inl ⟨rfl, rfl⟩)) s hs
    · rw [h]; exact ((S35_pin b3 b5 (Or.inr rfl) (Or.inr rfl)).mpr (Or.inr ⟨rfl, rfl⟩)) s hs
  · rw [unaryOf, inv_inv]; change Qb (L (evalC bv (unaryW n p))) = true
    dsimp only [unaryW]
    rw [evalC_add, evalC_add, hLadd, hLadd, evalC_dir, evalC_dir, hL_anc, hL_dir0, hL_dir1]
    simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
    exact (Qb_encQ_add (f p.1) p.2).mpr (hU p hp)
  · rw [edgeOf, inv_inv]; change Qb (L (evalC bv (edgeW n e))) = true
    let u0 := e.1.val.1; let v0 := e.1.val.2; let σ := e.2
    let c := σ (0, 0); let m0 := σ (1, 0) + c; let m1 := σ (0, 1) + c
    have hLedge : L (evalC bv (edgeW n e)) = badd (encQ (f v0)) (encQ (σ (f u0))) := by
      dsimp only [edgeW]
      simp only [evalC_add, evalC_smul, hLadd, hLsmul, evalC_dir, hL_anc, hL_dir0, hL_dir1,
        ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, bsmul_mul_B4]
      have hpart0 : badd (bsmul (m0.1 * (f u0).1) b3) (bsmul (m0.2 * (f u0).1) b5) =
          encQ ((f u0).1 * m0.1, (f u0).1 * m0.2) := by
        simp only [encQ, mul_comm]
      have hpart1 : badd (bsmul (m1.1 * (f u0).2) b3) (bsmul (m1.2 * (f u0).2) b5) =
          encQ ((f u0).2 * m1.1, (f u0).2 * m1.2) := by
        simp only [encQ, mul_comm]
      have hpartv : badd (bsmul (f v0).1 b3) (bsmul (f v0).2 b5) = encQ (f v0) := rfl
      have hσ_eq : encQ (σ (f u0)) =
          badd (badd (encQ ((f u0).1 * m0.1, (f u0).1 * m0.2))
                     (encQ ((f u0).2 * m1.1, (f u0).2 * m1.2)))
               (encQ c) := by
        rw [permQ_affine σ (f u0), ← encQ_add, ← encQ_add]
        rfl
      rw [hσ_eq, ← hpart0, ← hpart1, ← hpartv]
      simp only [badd_assoc]
      exact badd_rot7 _ _ _ _ _ _ _
    rw [hLedge]
    exact (Qb_encQ_add (f v0) (σ (f u0))).mpr (hA e he)

end FC

private def v4ToB4 (v : V4) : FC.B4 :=
  (z2b (v 0), z2b (v 3), z2b (v 1), z2b (v 2))

private def b4ToV4 (x : FC.B4) : V4 :=
  ![b2z x.1, b2z x.2.2.1, b2z x.2.2.2, b2z x.2.1]

private lemma z2b_add' (x y : ZMod 2) : z2b (x + y) = xor (z2b x) (z2b y) := by
  fin_cases x <;> fin_cases y <;> decide

private lemma v4ToB4_b4ToV4 (x : FC.B4) : v4ToB4 (b4ToV4 x) = x := by
  rcases x with ⟨a, b, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private lemma b4ToV4_v4ToB4_vec :
    ∀ a b c d : ZMod 2, b4ToV4 (v4ToB4 ![a, b, c, d]) = ![a, b, c, d] := by
  decide

private lemma b4ToV4_v4ToB4 (v : V4) : b4ToV4 (v4ToB4 v) = v := by
  have hv : v = ![v 0, v 1, v 2, v 3] := by ext j; fin_cases j <;> rfl
  conv_lhs => rw [hv]
  conv_rhs => rw [hv]
  exact b4ToV4_v4ToB4_vec (v 0) (v 1) (v 2) (v 3)

private lemma v4ToB4_zero : v4ToB4 0 = FC.bZero := by decide

private lemma v4ToB4_add (u v : V4) : v4ToB4 (u + v) = FC.badd (v4ToB4 u) (v4ToB4 v) := by
  simp only [v4ToB4, FC.badd, Pi.add_apply, z2b_add']

private lemma v4ToB4_smul (c : ZMod 2) (v : V4) : v4ToB4 (c • v) = FC.bsmul c (v4ToB4 v) := by
  rcases zmod2_cases c with rfl | rfl
  · simp [FC.bsmul, v4ToB4_zero]
  · simp [FC.bsmul]

private lemma Qb_v4ToB4_vec :
    ∀ a b c d : ZMod 2, FC.Qb (v4ToB4 ![a, b, c, d]) = Q4 ![a, b, c, d] := by
  decide

private lemma Qb_v4ToB4 (v : V4) : FC.Qb (v4ToB4 v) = Q4 v := by
  have hv : v = ![v 0, v 1, v 2, v 3] := by ext j; fin_cases j <;> rfl
  rw [hv]
  exact Qb_v4ToB4_vec (v 0) (v 1) (v 2) (v 3)

private lemma Q4_b4ToV4 (x : FC.B4) : Q4 (b4ToV4 x) = FC.Qb x := by
  rw [← Qb_v4ToB4, v4ToB4_b4ToV4]

private lemma b4ToV4_badd (x y : FC.B4) : b4ToV4 (FC.badd x y) = b4ToV4 x + b4ToV4 y := by
  have h := v4ToB4_add (b4ToV4 x) (b4ToV4 y)
  rw [v4ToB4_b4ToV4, v4ToB4_b4ToV4] at h
  rw [← h, b4ToV4_v4ToB4]

private lemma b4ToV4_bsmul (c : ZMod 2) (x : FC.B4) : b4ToV4 (FC.bsmul c x) = c • b4ToV4 x := by
  have h := v4ToB4_smul c (b4ToV4 x)
  rw [v4ToB4_b4ToV4] at h
  rw [← h, b4ToV4_v4ToB4]

private lemma b4ToV4_inj : Function.Injective b4ToV4 :=
  Function.LeftInverse.injective v4ToB4_b4ToV4

private lemma mulVec_eq_self_of_basis (M : Matrix (Fin 4) (Fin 4) (ZMod 2))
    (h1 : M.mulVec (b4ToV4 FC.b1) = b4ToV4 FC.b1)
    (h2 : M.mulVec (b4ToV4 FC.b2) = b4ToV4 FC.b2)
    (h4 : M.mulVec (b4ToV4 FC.b4) = b4ToV4 FC.b4)
    (h8 : M.mulVec (b4ToV4 FC.b8) = b4ToV4 FC.b8) : M = 1 := by
  ext i j
  fin_cases j
  · have := congrFun h1 i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, b4ToV4, FC.b1, b2z,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at this
    fin_cases i <;> simpa using this
  · have := congrFun h4 i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, b4ToV4, FC.b4, b2z,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at this
    fin_cases i <;> simpa using this
  · have := congrFun h8 i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, b4ToV4, FC.b8, b2z,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at this
    fin_cases i <;> simpa using this
  · have := congrFun h2 i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, b4ToV4, FC.b2, b2z,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at this
    fin_cases i <;> simpa using this

private def eBasis (n d : ℕ) (hd : d = 4 * n + 5) : FC.Idx n ⊕ Unit ≃ Fin d where
  toFun
    | Sum.inl idx => ⟨(FC.eIdx n idx).val, by have := (FC.eIdx n idx).isLt; omega⟩
    | Sum.inr () => ⟨4 + 4 * n, by omega⟩
  invFun i :=
    if h : i.val < 4 + 4 * n then Sum.inl ((FC.eIdx n).symm ⟨i.val, h⟩) else Sum.inr ()
  left_inv x := by
    cases x with
    | inl idx =>
      have hlt : (FC.eIdx n idx).val < 4 + 4 * n := (FC.eIdx n idx).isLt
      simp only [hlt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
    | inr u =>
      cases u
      have hnlt : ¬ (4 + 4 * n < 4 + 4 * n) := by omega
      simp only [hnlt, ↓reduceDIte]
  right_inv i := by
    by_cases h : i.val < 4 + 4 * n
    · simp only [h, ↓reduceDIte, Equiv.apply_symm_apply, Fin.eta]
    · simp only [h, ↓reduceDIte]
      apply Fin.ext; change 4 + 4 * n = i.val; have := i.isLt; omega

private lemma dvd_unique_of_lt {n q N a b : ℕ}
    (hn : 1 ≤ n) (hq : q = 2 ^ (4 * n + 5))
    (hab : a ≤ b) (hb : b ≤ 4 ^ n)
    (hda : q ^ 4 ∣ N + 160 * q ^ 3 * a)
    (hdb : q ^ 4 ∣ N + 160 * q ^ 3 * b) : a = b := by
  have hsum : N + 160 * q ^ 3 * b = (N + 160 * q ^ 3 * a) + 160 * q ^ 3 * (b - a) := by
    have : 160 * q ^ 3 * a + 160 * q ^ 3 * (b - a) = 160 * q ^ 3 * b := by
      rw [← Nat.mul_add, Nat.add_sub_of_le hab]
    omega
  rw [hsum] at hdb
  have hdiff : q ^ 4 ∣ 160 * q ^ 3 * (b - a) := (Nat.dvd_add_right hda).mp hdb
  have hqpos : 0 < q := by rw [hq]; positivity
  have hq3pos : 0 < q ^ 3 := pow_pos hqpos 3
  have hq_dvd : q ∣ 160 * (b - a) := by
    have h1 : q ^ 3 * q ∣ q ^ 3 * (160 * (b - a)) := by
      have hl : q ^ 3 * q = q ^ 4 := by ring
      have hr : q ^ 3 * (160 * (b - a)) = 160 * q ^ 3 * (b - a) := by ring
      rw [hl, hr]; exact hdiff
    exact Nat.dvd_of_mul_dvd_mul_left hq3pos h1
  have hq32 : q = 32 * 16 ^ n := by
    rw [hq, pow_add, show 2 ^ (4 * n) = (2 ^ 4) ^ n by rw [← pow_mul],
      show (2 ^ 4 : ℕ) = 16 by decide, show (2 ^ 5 : ℕ) = 32 by decide]
    ring
  have h16_dvd_5 : 16 ^ n ∣ 5 * (b - a) := by
    have h1 : 32 * 16 ^ n ∣ 32 * (5 * (b - a)) := by
      rw [← hq32, show 32 * (5 * (b - a)) = 160 * (b - a) by ring]
      exact hq_dvd
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 32) h1
  have hcop : Nat.Coprime (16 ^ n) 5 := Nat.Coprime.pow_left n (by decide : Nat.Coprime 16 5)
  have h16_dvd : 16 ^ n ∣ b - a := hcop.dvd_of_dvd_mul_left h16_dvd_5
  have h4lt16 : 4 ^ n < 16 ^ n := Nat.pow_lt_pow_left (by decide : 4 < 16) (by omega : n ≠ 0)
  have hblt : b - a < 16 ^ n := by omega
  have hsub0 : b - a = 0 := Nat.eq_zero_of_dvd_of_lt h16_dvd hblt
  omega

private theorem main_60751 :
let nonlinear := fun (g : PEqualNP.CircuitLowerBounds.Gate) =>
  (g.inputs.length == 2) &&
  xor (xor (g.op.eval [false, false]) (g.op.eval [false, true]))
      (xor (g.op.eval [true, false]) (g.op.eval [true, true]))
let depths := fun (width : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit) =>
  C.gates.foldl (fun (ds : List ℕ) g =>
    ds ++ [(g.inputs.map (fun a => ds.getD a 0)).foldr max 0 + (nonlinear g).toNat])
    (List.replicate width 0)
let fits := fun (n m q : ℕ) (G : Fin q → Fin n → Fin m → Bool) (t : ℕ) =>
  ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin q → ℕ),
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+m) C ∧
    (∀ g ∈ C.gates, g.inputs.length ≤ 2) ∧ C.gates.countP nonlinear ≤ t ∧
    ∀ j : Fin q, (depths (n+m) C).getD (tap j) 0 ≤ 1 ∧
      PEqualNP.Represents.Represents (G j) ⟨C.gates, tap j⟩

let F := ZMod 2
∀ (K : Type) [Field K] [DecidableEq K] [Algebra F K] [FiniteDimensional F K],
  let k := Module.finrank F K
  let serves := fun (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F) (Y : Finset K) =>
    let n := k+1
    let point : Fin n → K := Fin.cases 0 basis
    let mult := fun (z : K) (x y : Fin n) => decide (bit (z * point x * point y) ≠ 0)
    let residual := fun {g : ℕ} (T : Fin g → Fin n → Fin n → Bool) (S : Finset (Fin g))
        (z : K) (x y : Fin n) => xor (mult z x y) (((S.filter (fun i => T i x y)).card % 2) == 1)
    ∃ (p : ℕ) (T : Fin p → Fin n → Fin n → Bool),
      fits n n p T 1 ∧ ∀ z ∈ Y, ∃ S : Finset (Fin p),
        fits n n 1 (fun _ => residual T S z) (k/2)
  let maximal := fun (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F) (Z : Finset K) =>
    (0 : K) ∉ Z ∧ serves basis bit Z ∧
      ∀ z : K, z ≠ 0 → z ∉ Z → ¬ serves basis bit (insert z Z)
  ∀ (E : Type) [Field E] [DecidableEq E] [Algebra F E] [FiniteDimensional F E]
    [Algebra E K] [IsScalarTower F E K] [FiniteDimensional E K],
    ∀ n : ℕ, 1 ≤ n → Module.finrank F E = 4*n+5 → Module.finrank E K = 3 →
      let Q := F × F
      let Pair := {e : Fin n × Fin n // e.1 < e.2}
      let Edge := Pair × Equiv.Perm Q
      let q : ℕ := 2^(4*n+5)
      ∃ (C : Finset E) (unary : Fin n × Q → E) (edge : Edge → E),
        C.card = 10+20*n ∧ (∀ z ∈ C, z ≠ 0) ∧
        Function.Injective unary ∧ Function.Injective edge ∧
        (∀ p, unary p ≠ 0 ∧ unary p ∉ C) ∧
        (∀ e, edge e ≠ 0 ∧ edge e ∉ C ∧ ∀ p, edge e ≠ unary p) ∧
        ∀ (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F), bit ≠ 0 →
          ∀ (U : Finset (Fin n × Q)) (A : Finset Edge),
            let Y := (C ∪ U.image unary ∪ A.image edge).image (algebraMap E K)
            let N := Nat.card {S : Finset K // maximal basis bit S ∧ Y ⊆ S}
            let L := Nat.card {f : Fin n → Q //
              (∀ p ∈ U, f p.1 ≠ p.2) ∧ ∀ e ∈ A, f e.1.val.2 ≠ e.2 (f e.1.val.1)}
            ∀ j : ℕ, j ≤ 4^n → (q^4 ∣ N+160*q^3*j ↔ j = L) := by
  intro nonlinear depths fits F K _ _ _ _ k serves maximal
    E _ _ _ _ _ _ _ n hn hfinE hfinK Q Pair Edge q
  classical
  let d := Module.finrank F E
  let m := Module.finrank E K
  have hd : d = 4 * n + 5 := hfinE
  have hm : m = 3 := hfinK
  have hdm : d * m = k := Module.finrank_mul_finrank F E K
  have hk_eq : k = (4 * n + 5) * 3 := by rw [← hdm, hd, hm]
  have hk_odd : k % 2 = 1 := by omega
  have hm3 : 3 ≤ m := by omega
  let bE : Module.Basis (FC.Idx n ⊕ Unit) F E :=
    (Module.finBasis F E).reindex (eBasis n d hd).symm
  let bv : FC.Idx n → E := fun idx => bE (Sum.inl idx)
  let eFree : E := bE (Sum.inr ())
  have hbv_li : LinearIndependent F bv := bE.linearIndependent.comp Sum.inl Sum.inl_injective
  obtain ⟨hC_card, hC_nz⟩ := FC.part_card_nz hbv_li
  obtain ⟨hun_inj, hed_inj, hun_disj, hed_disj⟩ := FC.part_inj_disj hbv_li
  refine ⟨FC.C_all bv, FC.unaryOf bv, FC.edgeOf bv,
    hC_card, hC_nz, hun_inj, hed_inj, hun_disj, hed_disj, ?_⟩
  intro basis bit hbit U A Y N L
  letI : Fintype E := Fintype.ofEquiv (Fin d → F) (Module.finBasis F E).equivFun.symm
  letI : Fintype K := Fintype.ofEquiv (Fin k → F) basis.equivFun.symm
  let ι : E →+* K := algebraMap E K
  let b : E →ₗ[F] F := bE.coord (Sum.inr ())
  have hb : b ≠ 0 := by
    intro h0
    have h1 := LinearMap.congr_fun h0 eFree
    simp only [b, eFree, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_eq_same, LinearMap.zero_apply] at h1
    exact one_ne_zero h1
  let detector : Matrix (Fin 2) (Fin 2) E → E → F := fun B w =>
    let H : Matrix (Fin 2) (Fin 2) F := fun i j => b (B i j * w)
    Matrix.trace H + Matrix.det H
  -- Construct nonzero E-linear projection pi : K ->_E E
  have hπ_ex : ∀ x : K, ∃ a : E, ∀ w : E, b (a * w) = bit (x * ι w) := by
    intro x
    let g : E →ₗ[F] F :=
      { toFun := fun w => bit (x * ι w)
        map_add' := fun w1 w2 => by rw [map_add, mul_add, map_add]
        map_smul' := fun c w => by
          have hsc : ι (c • w) = c • ι w := by
            rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply F E K]
          rw [hsc, mul_smul_comm, map_smul]; rfl }
    obtain ⟨a, ha⟩ := bitMul_surjective b hb g
    exact ⟨a, fun w => by simpa [bitMul, g] using LinearMap.congr_fun ha w⟩
  choose πFun hπFun using hπ_ex
  let π : K →ₗ[E] E :=
    { toFun := πFun
      map_add' := fun x y => by
        apply bitMul_injective b hb
        ext w
        rw [map_add, LinearMap.add_apply]
        change b (πFun (x + y) * w) = b (πFun x * w) + b (πFun y * w)
        rw [hπFun (x + y) w, hπFun x w, hπFun y w, add_mul, map_add]
      map_smul' := fun e x => by
        apply bitMul_injective b hb
        ext w
        change b (πFun (e • x) * w) = b ((e * πFun x) * w)
        rw [hπFun (e • x) w, show e * πFun x * w = πFun x * (e * w) by ring, hπFun x (e * w)]
        have : (e • x) * ι w = x * ι (e * w) := by
          rw [Algebra.smul_def, map_mul]; ring
        rw [this] }
  have hπ_spec : ∀ (x : K) (w : E), b (π x * w) = bit (x * ι w) := hπFun
  let πMat : Matrix (Fin 2) (Fin 2) K → Matrix (Fin 2) (Fin 2) E := fun M i j => π (M i j)
  have hLmat_π : ∀ (M : Matrix (Fin 2) (Fin 2) K) (w : E),
      Lmat b (πMat M) w = Lmat bit M (ι w) := by
    intro M w; ext i; fin_cases i <;> exact hπ_spec _ w
  -- S_of_M and characterization of maximal sets
  let S_of_M : Matrix (Fin 2) (Fin 2) K → Finset K :=
    fun M => (Finset.univ.filter (fun x : K => Q4 (Lmat bit M x) = true)).image (·⁻¹)
  have h0_not_SM : ∀ M : Matrix (Fin 2) (Fin 2) K, (0 : K) ∉ S_of_M M := by
    intro M h0
    obtain ⟨x, hx, hx0⟩ := Finset.mem_image.mp h0
    have : x = 0 := inv_eq_zero.mp hx0
    subst this
    have hq := (Finset.mem_filter.mp hx).2
    rw [map_zero, Q4_zero] at hq
    contradiction
  have hmem_SM : ∀ (M : Matrix (Fin 2) (Fin 2) K) (x : K),
      x⁻¹ ∈ S_of_M M ↔ Q4 (Lmat bit M x) = true := by
    intro M x
    constructor
    · intro hx
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hx
      have : y = x := inv_injective hyx
      subst this
      exact (Finset.mem_filter.mp hy).2
    · intro hq
      exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩, rfl⟩
  have hSM_serves : ∀ M : Matrix (Fin 2) (Fin 2) K, M.det = 0 →
      serves basis bit (S_of_M M) := by
    intro M hdet
    obtain ⟨v, u, hM⟩ := (det_eq_zero_iff_outer M).mp hdet
    refine (M29768.bridge_29768 K k basis bit hbit hk_odd 1 (S_of_M M) (h0_not_SM M)).mpr ?_
    refine ⟨fun p => u p.2, fun p => bitMul bit (v p.2), ?_⟩
    intro z hz
    have hz' : Q4 (Lmat bit M z⁻¹) = true := by
      rw [← hmem_SM M z⁻¹, inv_inv]; exact hz
    refine (minorSum_one_iff _).mpr ?_
    have heq : ![bitMul bit (v 0) (z⁻¹ * u 0), bitMul bit (v 0) (z⁻¹ * u 1),
        bitMul bit (v 1) (z⁻¹ * u 0), bitMul bit (v 1) (z⁻¹ * u 1)] = Lmat bit M z⁻¹ := by
      ext i
      fin_cases i
      · change bit (v 0 * (z⁻¹ * u 0)) = bit (M 0 0 * z⁻¹); rw [hM]; congr 1; ring
      · change bit (v 0 * (z⁻¹ * u 1)) = bit (M 0 1 * z⁻¹); rw [hM]; congr 1; ring
      · change bit (v 1 * (z⁻¹ * u 0)) = bit (M 1 0 * z⁻¹); rw [hM]; congr 1; ring
      · change bit (v 1 * (z⁻¹ * u 1)) = bit (M 1 1 * z⁻¹); rw [hM]; congr 1; ring
    rwa [heq]
  have hserves_sub : ∀ Z : Finset K, (0 : K) ∉ Z → serves basis bit Z →
      ∃ M : Matrix (Fin 2) (Fin 2) K, M.det = 0 ∧ Z ⊆ S_of_M M := by
    intro Z h0Z hserv
    obtain ⟨u, f, huf⟩ := (M29768.bridge_29768 K k basis bit hbit hk_odd 1 Z h0Z).mp hserv
    have hv_ex : ∀ i : Fin 2, ∃ v : K, bitMul bit v = f (0, i) :=
      fun i => bitMul_surjective bit hbit (f (0, i))
    choose v hv using hv_ex
    let M : Matrix (Fin 2) (Fin 2) K := fun i j => v i * u (0, j)
    refine ⟨M, (det_eq_zero_iff_outer M).mpr ⟨v, fun j => u (0, j), fun _ _ => rfl⟩, ?_⟩
    intro z hz
    have hq := (minorSum_one_iff _).mp (huf z hz)
    have heq : ![f (0, 0) (z⁻¹ * u (0, 0)), f (0, 0) (z⁻¹ * u (0, 1)),
        f (0, 1) (z⁻¹ * u (0, 0)), f (0, 1) (z⁻¹ * u (0, 1))] = Lmat bit M z⁻¹ := by
      ext i
      fin_cases i
      · change f (0, 0) (z⁻¹ * u (0, 0)) = bit (v 0 * u (0, 0) * z⁻¹)
        rw [← hv 0]; change bit (v 0 * (z⁻¹ * u (0, 0))) = bit (v 0 * u (0, 0) * z⁻¹); congr 1; ring
      · change f (0, 0) (z⁻¹ * u (0, 1)) = bit (v 0 * u (0, 1) * z⁻¹)
        rw [← hv 0]; change bit (v 0 * (z⁻¹ * u (0, 1))) = bit (v 0 * u (0, 1) * z⁻¹); congr 1; ring
      · change f (0, 1) (z⁻¹ * u (0, 0)) = bit (v 1 * u (0, 0) * z⁻¹)
        rw [← hv 1]; change bit (v 1 * (z⁻¹ * u (0, 0))) = bit (v 1 * u (0, 0) * z⁻¹); congr 1; ring
      · change f (0, 1) (z⁻¹ * u (0, 1)) = bit (v 1 * u (0, 1) * z⁻¹)
        rw [← hv 1]; change bit (v 1 * (z⁻¹ * u (0, 1))) = bit (v 1 * u (0, 1) * z⁻¹); congr 1; ring
    rw [heq] at hq
    have := (hmem_SM M z⁻¹).mpr hq
    rwa [inv_inv] at this
  have hmax_M : ∀ S : Finset K, maximal basis bit S →
      ∃ M : Matrix (Fin 2) (Fin 2) K, M.det = 0 ∧ S_of_M M = S := by
    intro S ⟨h0S, hservS, hmaxS⟩
    obtain ⟨M, hMdet, hsub⟩ := hserves_sub S h0S hservS
    refine ⟨M, hMdet, ?_⟩
    ext z
    constructor
    · intro hzM
      by_contra hzn
      have hz0 : z ≠ 0 := fun h0 => h0_not_SM M (h0 ▸ hzM)
      have hins_sub : insert z S ⊆ S_of_M M := Finset.insert_subset hzM hsub
      have hserv_ins : serves basis bit (insert z S) := by
        rcases hSM_serves M hMdet with ⟨p, T, hfit, hres⟩
        exact ⟨p, T, hfit, fun y hy => hres y (hins_sub hy)⟩
      exact hmaxS z hz0 hzn hserv_ins
    · exact fun hz => hsub hz
  -- Construct L_fc and B_fc for each coloring f and free direction c
  let targetFC : (Fin n → Q) → FC.B4 → FC.Idx n ⊕ Unit → FC.B4 := fun f c x =>
    match x with
    | Sum.inl (Sum.inl 0) => FC.b1
    | Sum.inl (Sum.inl 1) => FC.b2
    | Sum.inl (Sum.inl 2) => FC.b4
    | Sum.inl (Sum.inl 3) => FC.b8
    | Sum.inl (Sum.inr (v, 0, 0)) => FC.bsmul (f v).1 FC.b3
    | Sum.inl (Sum.inr (v, 0, 1)) => FC.bsmul (f v).1 FC.b5
    | Sum.inl (Sum.inr (v, 1, 0)) => FC.bsmul (f v).2 FC.b3
    | Sum.inl (Sum.inr (v, 1, 1)) => FC.bsmul (f v).2 FC.b5
    | Sum.inr () => c
  let L_fc : (Fin n → Q) → FC.B4 → (E →ₗ[F] V4) :=
    fun f c => bE.constr F (fun x => b4ToV4 (targetFC f c x))
  have hL_fc_basis : ∀ f c x, L_fc f c (bE x) = b4ToV4 (targetFC f c x) :=
    fun f c x => bE.constr_basis F _ x
  have hL_fc_surj : ∀ f c, Function.Surjective (L_fc f c) := by
    intro f c v
    refine ⟨FC.evalC bv (FC.ancW n (v4ToB4 v)), ?_⟩
    have h1 : v4ToB4 (L_fc f c (FC.evalC bv (FC.ancW n (v4ToB4 v)))) = v4ToB4 v := by
      have hadd : ∀ x y, v4ToB4 (L_fc f c (x + y)) =
          FC.badd (v4ToB4 (L_fc f c x)) (v4ToB4 (L_fc f c y)) := by
        intro x y; rw [map_add, v4ToB4_add]
      have hsmul : ∀ (a : ZMod 2) (x : E), v4ToB4 (L_fc f c (a • x)) =
          FC.bsmul a (v4ToB4 (L_fc f c x)) := by
        intro a x; rw [map_smul, v4ToB4_smul]
      rw [FC.L_evalC_anc (fun x => v4ToB4 (L_fc f c x)) hadd hsmul bv (v4ToB4 v)]
      have ha0 : v4ToB4 (L_fc f c (bv (Sum.inl 0))) = FC.b1 := by
        dsimp only [bv]; rw [hL_fc_basis, v4ToB4_b4ToV4]
      have ha1 : v4ToB4 (L_fc f c (bv (Sum.inl 1))) = FC.b2 := by
        dsimp only [bv]; rw [hL_fc_basis, v4ToB4_b4ToV4]
      have ha2 : v4ToB4 (L_fc f c (bv (Sum.inl 2))) = FC.b4 := by
        dsimp only [bv]; rw [hL_fc_basis, v4ToB4_b4ToV4]
      have ha3 : v4ToB4 (L_fc f c (bv (Sum.inl 3))) = FC.b8 := by
        dsimp only [bv]; rw [hL_fc_basis, v4ToB4_b4ToV4]
      rw [ha0, ha1, ha2, ha3]
      exact FC.lin4_id (v4ToB4 v)
    have := congrArg b4ToV4 h1
    rwa [b4ToV4_v4ToB4, b4ToV4_v4ToB4] at this
  have hB_ex : ∀ (f : Fin n → Q) (c : FC.B4),
      ∃ B : Matrix (Fin 2) (Fin 2) E, ∀ w : E, Lmat b B w = L_fc f c w := by
    intro f c
    have ha_ex : ∀ i : Fin 4, ∃ a : E, bitMul b a = (LinearMap.proj i).comp (L_fc f c) :=
      fun i => bitMul_surjective b hb ((LinearMap.proj i).comp (L_fc f c))
    choose a ha using ha_ex
    refine ⟨vecToMat a, fun w => ?_⟩
    ext i
    have hi : b (a i * w) = L_fc f c w i := LinearMap.congr_fun (ha i) w
    fin_cases i <;> exact hi
  choose B_fc hB_fc using hB_ex
  have hB_fc_li : ∀ f c, LinearIndependent F (fun ij : Fin 2 × Fin 2 => B_fc f c ij.1 ij.2) := by
    intro f c
    have hsurj : Function.Surjective (Lmat b (B_fc f c)) := by
      intro v; obtain ⟨w, hw⟩ := hL_fc_surj f c v; exact ⟨w, by rw [hB_fc, hw]⟩
    have hli4 : LinearIndependent F (matToVec (B_fc f c)) :=
      (Lmat_surj_iff_li b hb (B_fc f c)).mp hsurj
    let e24 : Fin 2 × Fin 2 ≃ Fin 4 :=
      { toFun := fun p => match p with | (0, 0) => 0 | (0, 1) => 1 | (1, 0) => 2 | (1, 1) => 3
        invFun := fun i => match i with | 0 => (0, 0) | 1 => (0, 1) | 2 => (1, 0) | 3 => (1, 1)
        left_inv := fun p => by rcases p with ⟨i, j⟩; fin_cases i <;> fin_cases j <;> rfl
        right_inv := fun i => by fin_cases i <;> rfl }
    have hcomp : (fun ij : Fin 2 × Fin 2 => B_fc f c ij.1 ij.2) = matToVec (B_fc f c) ∘ e24 := by
      ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> rfl
    rw [hcomp]
    exact hli4.comp e24 e24.injective
  have hfc_inj : ∀ f1 c1 f2 c2,
      (∀ w : E, detector (B_fc f1 c1) w = detector (B_fc f2 c2) w) →
      f1 = f2 ∧ c1 = c2 := by
    intro f1 c1 f2 c2 hdet_eq
    have hQeq : ∀ w : E, Q4 (L_fc f1 c1 w) = Q4 (L_fc f2 c2 w) := by
      intro w
      rw [← Q4z_eq_iff, ← hB_fc f1 c1 w, ← hB_fc f2 c2 w,
        Q4z_Lmat_eq_detector, Q4z_Lmat_eq_detector]
      exact hdet_eq w
    obtain ⟨σ, hσ, _⟩ := Q_factor_iso (L_fc f1 c1) (L_fc f2 c2) (hL_fc_surj f1 c1) hQeq
    have hM1 : isoMat σ = 1 := by
      apply mulVec_eq_self_of_basis
      · have h := hσ (bv (Sum.inl 0))
        dsimp only [bv] at h; rw [hL_fc_basis, hL_fc_basis] at h; exact h.symm
      · have h := hσ (bv (Sum.inl 1))
        dsimp only [bv] at h; rw [hL_fc_basis, hL_fc_basis] at h; exact h.symm
      · have h := hσ (bv (Sum.inl 2))
        dsimp only [bv] at h; rw [hL_fc_basis, hL_fc_basis] at h; exact h.symm
      · have h := hσ (bv (Sum.inl 3))
        dsimp only [bv] at h; rw [hL_fc_basis, hL_fc_basis] at h; exact h.symm
    have hLeq : ∀ w : E, L_fc f2 c2 w = L_fc f1 c1 w := by
      intro w; rw [hσ w, hM1, Matrix.one_mulVec]
    have hc_eq : c1 = c2 := by
      have h := hLeq eFree
      dsimp only [eFree] at h
      rw [hL_fc_basis, hL_fc_basis] at h
      exact (b4ToV4_inj h).symm
    have hf_eq : f1 = f2 := by
      funext v
      have h0 := hLeq (bv (Sum.inr (v, 0, 0)))
      have h1 := hLeq (bv (Sum.inr (v, 1, 0)))
      dsimp only [bv] at h0 h1
      rw [hL_fc_basis, hL_fc_basis] at h0 h1
      have hb0 := b4ToV4_inj h0
      have hb1 := b4ToV4_inj h1
      change FC.bsmul (f2 v).1 FC.b3 = FC.bsmul (f1 v).1 FC.b3 at hb0
      change FC.bsmul (f2 v).2 FC.b3 = FC.bsmul (f1 v).2 FC.b3 at hb1
      have hne : FC.b3 ≠ FC.bZero := by decide
      ext
      · rcases zmod2_cases (f1 v).1 with h1a | h1a <;>
        rcases zmod2_cases (f2 v).1 with h2a | h2a <;>
        simp [h1a, h2a, FC.bsmul, hne, hne.symm] at hb0 ⊢
      · rcases zmod2_cases (f1 v).2 with h1b | h1b <;>
        rcases zmod2_cases (f2 v).2 with h2b | h2b <;>
        simp [h1b, h2b, FC.bsmul, hne, hne.symm] at hb1 ⊢
    exact ⟨hf_eq, hc_eq⟩
  -- Define GoodColor, GoodS_Y, GoodS_fc
  let GoodColor : Finset (Fin n → Q) :=
    Finset.univ.filter (fun f : Fin n → Q =>
      (∀ p ∈ U, f p.1 ≠ p.2) ∧ ∀ e ∈ A, f e.1.val.2 ≠ e.2 (f e.1.val.1))
  have hL_card : L = GoodColor.card := by
    change Nat.card {f : Fin n → Q //
      (∀ p ∈ U, f p.1 ≠ p.2) ∧ ∀ e ∈ A, f e.1.val.2 ≠ e.2 (f e.1.val.1)} = GoodColor.card
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hL_le : L ≤ 4 ^ n := by
    rw [hL_card]
    calc GoodColor.card ≤ (Finset.univ : Finset (Fin n → Q)).card := Finset.card_le_univ _
      _ = Fintype.card (Fin n → Q) := Finset.card_univ
      _ = 4 ^ n := by simp [Q, F]
  let GoodS_Y : Finset (Finset K) :=
    Finset.univ.filter (fun S : Finset K => maximal basis bit S ∧ Y ⊆ S)
  have hN_card : N = GoodS_Y.card := by
    change Nat.card {S : Finset K // maximal basis bit S ∧ Y ⊆ S} = GoodS_Y.card
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let GoodS_fc : (Fin n → Q) × FC.B4 → Finset (Finset K) := fun fc =>
    Finset.univ.filter (fun S : Finset K =>
      maximal basis bit S ∧ ∀ w : E, detector (B_fc fc.1 fc.2) w = 1 ↔ (ι w)⁻¹ ∈ S)
  let Pairs : Finset ((Fin n → Q) × FC.B4) := GoodColor ×ˢ (Finset.univ : Finset FC.B4)
  -- Partition GoodS_Y = biUnion over Pairs of GoodS_fc
  have hGoodS_part : GoodS_Y = Pairs.biUnion GoodS_fc := by
    ext S
    simp only [GoodS_Y, GoodS_fc, Pairs, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion, Finset.mem_product]
    constructor
    · rintro ⟨hmaxS, hYS⟩
      obtain ⟨M, _, hMS⟩ := hmax_M S hmaxS
      let L_M : E → FC.B4 := fun w => v4ToB4 (Lmat b (πMat M) w)
      have hLM0 : L_M 0 = FC.bZero := by
        dsimp only [L_M]; rw [map_zero, v4ToB4_zero]
      have hLMadd : ∀ x y, L_M (x + y) = FC.badd (L_M x) (L_M y) := by
        intro x y; dsimp only [L_M]; rw [map_add, v4ToB4_add]
      have hLMsmul : ∀ (a : ZMod 2) (x : E), L_M (a • x) = FC.bsmul a (L_M x) := by
        intro a x; dsimp only [L_M]; rw [map_smul, v4ToB4_smul]
      have hLM_Y : ∀ z ∈ FC.C_all bv ∪ U.image (FC.unaryOf bv) ∪ A.image (FC.edgeOf bv),
          FC.Qb (L_M z⁻¹) = true := by
        intro z hz
        have hιz : ι z ∈ S := hYS (Finset.mem_image_of_mem ι hz)
        rw [← hMS] at hιz
        have hιz' : (ι z⁻¹)⁻¹ ∈ S_of_M M := by rwa [map_inv₀, inv_inv]
        have hq : Q4 (Lmat bit M (ι z⁻¹)) = true := (hmem_SM M (ι z⁻¹)).mp hιz'
        dsimp only [L_M]
        rw [Qb_v4ToB4, hLmat_π M z⁻¹]
        exact hq
      obtain ⟨L', f, hL'Q, hL'0, hL'add, hL'smul, hL'a0, hL'a1, hL'a2, hL'a3,
        hL'd0, hL'd1, hfU, hfA⟩ := FC.part_forward_linear bv U A L_M hLM0 hLMadd hLMsmul hLM_Y
      let c : FC.B4 := L' eFree
      have hfGood : f ∈ GoodColor :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfU, hfA⟩
      let L'_lin : E →ₗ[F] V4 :=
        { toFun := fun w => b4ToV4 (L' w)
          map_add' := fun x y => by rw [hL'add, b4ToV4_badd]
          map_smul' := fun a x => by rw [hL'smul, b4ToV4_bsmul]; rfl }
      have hL'_eq : L'_lin = L_fc f c := by
        apply bE.ext
        intro x
        rw [hL_fc_basis]
        cases x with
        | inl idx =>
          cases idx with
          | inl j =>
            fin_cases j
            · exact congrArg b4ToV4 hL'a0
            · exact congrArg b4ToV4 hL'a1
            · exact congrArg b4ToV4 hL'a2
            · exact congrArg b4ToV4 hL'a3
          | inr vtc =>
            rcases vtc with ⟨v, t, cc⟩
            fin_cases t <;> fin_cases cc
            · exact congrArg b4ToV4 (by simpa using hL'd0 v 0)
            · exact congrArg b4ToV4 (by simpa using hL'd1 v 0)
            · exact congrArg b4ToV4 (by simpa using hL'd0 v 1)
            · exact congrArg b4ToV4 (by simpa using hL'd1 v 1)
        | inr u =>
          cases u; rfl
      refine ⟨(f, c), ⟨hfGood, trivial⟩, hmaxS, fun w => ?_⟩
      dsimp only [detector]
      rw [← Q4z_Lmat_eq_detector, hB_fc f c w, ← hL'_eq]
      change Q4z (b4ToV4 (L' w)) = 1 ↔ (ι w)⁻¹ ∈ S
      rw [← Q4_eq_true_iff, Q4_b4ToV4, hL'Q w]
      dsimp only [L_M]
      rw [Qb_v4ToB4, hLmat_π M w, ← hmem_SM M (ι w), hMS]
    · rintro ⟨⟨f, c⟩, ⟨hfGood, _⟩, hmaxS, hagrees⟩
      rcases (Finset.mem_filter.mp hfGood).2 with ⟨hfU, hfA⟩
      refine ⟨hmaxS, ?_⟩
      intro y hy
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
      let L0 : E → FC.B4 := fun w => v4ToB4 (L_fc f c w)
      have hL0add : ∀ x1 x2, L0 (x1 + x2) = FC.badd (L0 x1) (L0 x2) := by
        intro x1 x2; dsimp only [L0]; rw [map_add, v4ToB4_add]
      have hL0smul : ∀ (a : ZMod 2) (x1 : E), L0 (a • x1) = FC.bsmul a (L0 x1) := by
        intro a x1; dsimp only [L0]; rw [map_smul, v4ToB4_smul]
      have hQb_z : FC.Qb (L0 z⁻¹) = true := by
        refine FC.part_backward_linear bv U A f hfU hfA L0 hL0add hL0smul ?_ ?_ ?_ ?_ ?_ ?_ z hz
        · dsimp only [L0, bv]; rw [hL_fc_basis, v4ToB4_b4ToV4]
        · dsimp only [L0, bv]; rw [hL_fc_basis, v4ToB4_b4ToV4]
        · dsimp only [L0, bv]; rw [hL_fc_basis, v4ToB4_b4ToV4]
        · dsimp only [L0, bv]; rw [hL_fc_basis, v4ToB4_b4ToV4]
        · intro v t; dsimp only [L0, bv]; rw [hL_fc_basis, v4ToB4_b4ToV4]
          fin_cases t <;> rfl
        · intro v t; dsimp only [L0, bv]; rw [hL_fc_basis, v4ToB4_b4ToV4]
          fin_cases t <;> rfl
      have hdet1 : detector (B_fc f c) z⁻¹ = 1 := by
        dsimp only [detector]
        rw [← Q4z_Lmat_eq_detector, hB_fc f c z⁻¹, ← Q4_eq_true_iff, ← Qb_v4ToB4]
        exact hQb_z
      have hmem := (hagrees z⁻¹).mp hdet1
      rwa [map_inv₀, inv_inv] at hmem
  have hGoodS_disj : Set.PairwiseDisjoint (↑Pairs : Set ((Fin n → Q) × FC.B4)) GoodS_fc := by
    intro p1 _ p2 _ hne
    change Disjoint (GoodS_fc p1) (GoodS_fc p2)
    rw [Finset.disjoint_left]
    intro S h1 h2
    have ha1 := (Finset.mem_filter.mp h1).2.2
    have ha2 := (Finset.mem_filter.mp h2).2.2
    have hdet_eq : ∀ w : E, detector (B_fc p1.1 p1.2) w = detector (B_fc p2.1 p2.2) w := by
      intro w
      have hiff : detector (B_fc p1.1 p1.2) w = 1 ↔ detector (B_fc p2.1 p2.2) w = 1 :=
        (ha1 w).trans (ha2 w).symm
      rcases zmod2_cases (detector (B_fc p1.1 p1.2) w) with h1w | h1w <;>
      rcases zmod2_cases (detector (B_fc p2.1 p2.2) w) with h2w | h2w
      · rw [h1w, h2w]
      · exact absurd (hiff.mpr h2w) (by rw [h1w]; decide)
      · exact absurd (hiff.mp h1w) (by rw [h2w]; decide)
      · rw [h1w, h2w]
    obtain ⟨hf, hc⟩ := hfc_inj p1.1 p1.2 p2.1 p2.2 hdet_eq
    exact hne (Prod.ext hf hc)
  have hN_sum : N = ∑ fc ∈ Pairs, (GoodS_fc fc).card := by
    rw [hN_card, hGoodS_part, Finset.card_biUnion hGoodS_disj]
  -- Apply main_60595 to every pair fc in Pairs
  have hq_le_q3 : q ≤ q ^ 3 := by
    calc q = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ 3 := Nat.pow_le_pow_right (Nat.one_le_pow (4 * n + 5) 2 (by decide)) (by decide)
  have hbase_add : 10 * (q ^ 3 - q) * q ^ 2 + 10 * q ^ 3 = q ^ 4 * (10 * q) := by
    zify [hq_le_q3]; ring
  have hterm_dvd : ∀ fc ∈ Pairs, q ^ 4 ∣ (GoodS_fc fc).card + 10 * q ^ 3 := by
    intro fc _
    have h595 := main_60595 K E hk_odd hm3 b hb (B_fc fc.1 fc.2) (hB_fc_li fc.1 fc.2) basis bit hbit
    have hcard_fc : (GoodS_fc fc).card =
        Nat.card {S : Finset K // maximal basis bit S ∧
          ∀ w : E, detector (B_fc fc.1 fc.2) w = 1 ↔ (ι w)⁻¹ ∈ S} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have h2k_eq : 2 ^ k = q ^ 3 := by rw [hk_eq, pow_mul]
    have h2d_eq : 2 ^ d = q := by rw [hd]
    have hm2_eq : 2 * (m - 2) = 2 := by omega
    have hm1_eq : 2 * (m - 1) = 4 := by omega
    have h595' :
        ((∃ A : Matrix (Fin 2) (Fin 2) E, A.det = 0 ∧
            ∀ w : E, detector A w = detector (B_fc fc.1 fc.2) w) →
          Nat.card {S : Finset K // maximal basis bit S ∧
            ∀ w : E, detector (B_fc fc.1 fc.2) w = 1 ↔ (ι w)⁻¹ ∈ S} =
          10 * (2 ^ k - 2 ^ d) * (2 ^ d) ^ (2 * (m - 2)) + (2 ^ d) ^ (2 * (m - 1))) ∧
        ((¬ ∃ A : Matrix (Fin 2) (Fin 2) E, A.det = 0 ∧
            ∀ w : E, detector A w = detector (B_fc fc.1 fc.2) w) →
          Nat.card {S : Finset K // maximal basis bit S ∧
            ∀ w : E, detector (B_fc fc.1 fc.2) w = 1 ↔ (ι w)⁻¹ ∈ S} =
          10 * (2 ^ k - 2 ^ d) * (2 ^ d) ^ (2 * (m - 2))) := h595
    rw [← hcard_fc, h2k_eq, h2d_eq, hm2_eq, hm1_eq] at h595'
    by_cases hsing : ∃ A : Matrix (Fin 2) (Fin 2) E,
        A.det = 0 ∧ ∀ w : E, detector A w = detector (B_fc fc.1 fc.2) w
    · have hc := h595'.1 hsing
      rw [hc]
      refine ⟨10 * q + 1, ?_⟩
      calc 10 * (q ^ 3 - q) * q ^ 2 + q ^ 4 + 10 * q ^ 3
          = (10 * (q ^ 3 - q) * q ^ 2 + 10 * q ^ 3) + q ^ 4 := by ring
        _ = q ^ 4 * (10 * q) + q ^ 4 := by rw [hbase_add]
        _ = q ^ 4 * (10 * q + 1) := by ring
    · have hc := h595'.2 hsing
      rw [hc, hbase_add]
      exact dvd_mul_right (q ^ 4) (10 * q)
  have hL_dvd : q ^ 4 ∣ N + 160 * q ^ 3 * L := by
    have hB4_card : (Finset.univ : Finset FC.B4).card = 16 := by decide
    have hPairs_card : Pairs.card = 16 * L := by
      dsimp only [Pairs]
      rw [Finset.card_product, hB4_card, ← hL_card, mul_comm]
    have hsum_eq : ∑ fc ∈ Pairs, ((GoodS_fc fc).card + 10 * q ^ 3) = N + 160 * q ^ 3 * L := by
      rw [Finset.sum_add_distrib, ← hN_sum, Finset.sum_const, smul_eq_mul, hPairs_card]
      ring
    rw [← hsum_eq]
    exact Finset.dvd_sum hterm_dvd
  intro j hj
  constructor
  · intro hj_dvd
    rcases le_total j L with hjl | hlj
    · exact dvd_unique_of_lt hn rfl hjl hL_le hj_dvd hL_dvd
    · exact (dvd_unique_of_lt hn rfl hlj hj hL_dvd hj_dvd).symm
  · rintro rfl
    exact hL_dvd

end PEqualNP.Outside.L_meta_60751_aux

theorem PEqualNP.Outside.L_meta_60751 :
let nonlinear := fun (g : PEqualNP.CircuitLowerBounds.Gate) =>
  (g.inputs.length == 2) &&
  xor (xor (g.op.eval [false, false]) (g.op.eval [false, true]))
      (xor (g.op.eval [true, false]) (g.op.eval [true, true]))
let depths := fun (width : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit) =>
  C.gates.foldl (fun (ds : List ℕ) g =>
    ds ++ [(g.inputs.map (fun a => ds.getD a 0)).foldr max 0 + (nonlinear g).toNat])
    (List.replicate width 0)
let fits := fun (n m q : ℕ) (G : Fin q → Fin n → Fin m → Bool) (t : ℕ) =>
  ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin q → ℕ),
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+m) C ∧
    (∀ g ∈ C.gates, g.inputs.length ≤ 2) ∧ C.gates.countP nonlinear ≤ t ∧
    ∀ j : Fin q, (depths (n+m) C).getD (tap j) 0 ≤ 1 ∧
      PEqualNP.Represents.Represents (G j) ⟨C.gates, tap j⟩

let F := ZMod 2
∀ (K : Type) [Field K] [DecidableEq K] [Algebra F K] [FiniteDimensional F K],
  let k := Module.finrank F K
  let serves := fun (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F) (Y : Finset K) =>
    let n := k+1
    let point : Fin n → K := Fin.cases 0 basis
    let mult := fun (z : K) (x y : Fin n) => decide (bit (z * point x * point y) ≠ 0)
    let residual := fun {g : ℕ} (T : Fin g → Fin n → Fin n → Bool) (S : Finset (Fin g))
        (z : K) (x y : Fin n) => xor (mult z x y) (((S.filter (fun i => T i x y)).card % 2) == 1)
    ∃ (p : ℕ) (T : Fin p → Fin n → Fin n → Bool),
      fits n n p T 1 ∧ ∀ z ∈ Y, ∃ S : Finset (Fin p),
        fits n n 1 (fun _ => residual T S z) (k/2)
  let maximal := fun (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F) (Z : Finset K) =>
    (0 : K) ∉ Z ∧ serves basis bit Z ∧
      ∀ z : K, z ≠ 0 → z ∉ Z → ¬ serves basis bit (insert z Z)
  ∀ (E : Type) [Field E] [DecidableEq E] [Algebra F E] [FiniteDimensional F E]
    [Algebra E K] [IsScalarTower F E K] [FiniteDimensional E K],
    ∀ n : ℕ, 1 ≤ n → Module.finrank F E = 4*n+5 → Module.finrank E K = 3 →
      let Q := F × F
      let Pair := {e : Fin n × Fin n // e.1 < e.2}
      let Edge := Pair × Equiv.Perm Q
      let q : ℕ := 2^(4*n+5)
      ∃ (C : Finset E) (unary : Fin n × Q → E) (edge : Edge → E),
        C.card = 10+20*n ∧ (∀ z ∈ C, z ≠ 0) ∧
        Function.Injective unary ∧ Function.Injective edge ∧
        (∀ p, unary p ≠ 0 ∧ unary p ∉ C) ∧
        (∀ e, edge e ≠ 0 ∧ edge e ∉ C ∧ ∀ p, edge e ≠ unary p) ∧
        ∀ (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F), bit ≠ 0 →
          ∀ (U : Finset (Fin n × Q)) (A : Finset Edge),
            let Y := (C ∪ U.image unary ∪ A.image edge).image (algebraMap E K)
            let N := Nat.card {S : Finset K // maximal basis bit S ∧ Y ⊆ S}
            let L := Nat.card {f : Fin n → Q //
              (∀ p ∈ U, f p.1 ≠ p.2) ∧ ∀ e ∈ A, f e.1.val.2 ≠ e.2 (f e.1.val.1)}
            ∀ j : ℕ, j ≤ 4^n → (q^4 ∣ N+160*q^3*j ↔ j = L) :=
  PEqualNP.Outside.L_meta_60751_aux.main_60751
