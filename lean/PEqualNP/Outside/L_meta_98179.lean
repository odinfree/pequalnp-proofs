import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_98179
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def hcsGateVal {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    BitVec rows :=
  let args := g.inputs.map fun i => bank.getD i 0
  match g.op with
  | PEqualNP.CircuitLowerBounds.GateOp.and => args.foldr (· &&& ·) (BitVec.allOnes rows)
  | PEqualNP.CircuitLowerBounds.GateOp.or => args.foldr (· ||| ·) 0
  | PEqualNP.CircuitLowerBounds.GateOp.not => ~~~(args.headD 0)
  | _ => 0

def hcsStep {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    List (BitVec rows) :=
  bank ++ [hcsGateVal bank g]

theorem hcsGetDBit {rows : Nat} (bank : List (BitVec rows)) (i : Nat) (k : Nat) :
    (bank.getD k 0).getLsbD i = (bank.map fun w => w.getLsbD i).getD k false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases bank[k]? <;> simp

theorem hcsAndBit {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· &&& ·) (BitVec.allOnes rows)).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).all id := by
  induction xs with
  | nil => simp [i.isLt]
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_and, List.map_cons, List.all_cons, id_eq, ih]

theorem hcsOrBit {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· ||| ·) 0).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).any id := by
  induction xs with
  | nil => simp
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_or, List.map_cons, List.any_cons, id_eq, ih]

theorem hcsGateBit {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp)) :
    (hcsGateVal bank g).getLsbD i.val =
      g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false) := by
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with rfl | rfl | rfl
  · simp only [hcsGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, hcsAndBit, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    exact hcsGetDBit bank i.val k
  · simp only [hcsGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, hcsOrBit, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    exact hcsGetDBit bank i.val k
  · simp only [hcsGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, BitVec.getLsbD_not, i.isLt,
      decide_true, Bool.true_and]
    cases ins with
    | nil => simp
    | cons k _ => simp only [List.map_cons, List.headD_cons, hcsGetDBit]

theorem hcsFoldBits {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (hfan : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2) :
    (gs.foldl hcsStep bank).map (fun w => w.getLsbD i.val) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
        (bank.map fun w => w.getLsbD i.val) := by
  induction gs generalizing bank with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hstep : (hcsStep bank g).map (fun w => w.getLsbD i.val) =
        (bank.map fun w => w.getLsbD i.val) ++
          [g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false)] := by
      simp only [hcsStep, List.map_append, List.map_cons, List.map_nil,
        hcsGateBit bank i g (hfan g List.mem_cons_self).1]
    rw [ih (hcsStep bank g) (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')), hstep]


def proper {n : Nat} (v : BitVec n) := v ≠ 0 ∧ v ≠ BitVec.allOnes n

def joinWord {n : Nat} (d : Bool) (a b : BitVec n) :=
  if d then a ||| b else a &&& b

inductive Plan {n : Nat} (goals : Finset (BitVec n)) : Nat → Finset (BitVec n) → Prop
  | stop : Plan goals 0 goals
  | step {k U a b d} (pa : proper a) (pb : proper b) (ab : a ≠ b)
      (fresh : joinWord d a b ∉ insert a (insert b U))
      (tail : Plan goals k (insert (joinWord d a b) U)) :
      Plan goals (k+1) (insert a (insert b U))

theorem planProper {n k} {G S : Finset (BitVec n)} (hg : ∀ v ∈ G, proper v)
    (p : Plan G k S) : ∀ v ∈ S, proper v := by
  induction p with
  | stop => exact hg
  | step ha hb ab hf tail ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun v hv => ih v (Finset.mem_insert_of_mem hv)⟩

theorem planSize {n k} {G S : Finset (BitVec n)} (p : Plan G k S) : S.card ≤ k + G.card := by
  induction p with
  | stop => simp
  | @step k U a b d pa pb ab fresh tail ih =>
    have hn : joinWord d a b ∉ U := fun h => fresh (by simp [h])
    rw [Finset.card_insert_of_notMem hn] at ih
    have := Finset.card_insert_le (a := a) (s := insert b U)
    have := Finset.card_insert_le (a := b) (s := U)
    omega

theorem getMem {n} (bank : List (BitVec n)) (j : Nat) :
    bank.getD j 0 = 0 ∨ bank.getD j 0 ∈ bank := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : bank[j]? with
  | none => simp
  | some a => exact Or.inr (List.mem_of_getElem? h)

theorem binaryInputs {n} (bank : List (BitVec n)) (g : Gate)
    (hm : g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hp : proper (hcsGateVal bank g)) (new : hcsGateVal bank g ∉ bank) :
    ∃ a ∈ bank, ∃ b ∈ bank, ∃ d, proper a ∧ proper b ∧ a ≠ b ∧ hcsGateVal bank g = joinWord d a b := by
  obtain ⟨op,ins⟩ := g
  obtain ⟨hop,hlen⟩ := hm
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  cases ins with
  | nil =>
    rcases hop with rfl | rfl <;> simp [proper,hcsGateVal] at hp
  | cons i rest =>
    cases rest with
    | nil =>
      rcases hop with rfl | rfl <;> simp [hcsGateVal] at hp new <;>
        rcases getMem bank i with h | h <;> simp_all [proper]
    | cons j rest =>
      cases rest with
      | cons h t => simp at hlen
      | nil =>
        let a := bank.getD i 0
        let b := bank.getD j 0
        have classify (d : Bool) (eq : hcsGateVal bank ⟨op,[i,j]⟩ = joinWord d a b) :
            ∃ a ∈ bank, ∃ b ∈ bank, ∃ d, proper a ∧ proper b ∧ a ≠ b ∧ hcsGateVal bank ⟨op,[i,j]⟩ = joinWord d a b := by
          rw [eq] at new hp
          have ha : a = 0 ∨ a ∈ bank := getMem bank i
          have hb : b = 0 ∨ b ∈ bank := getMem bank j
          have pa : proper a := by
            constructor <;> intro h <;> cases d <;> rcases hb with hb | hb <;> simp_all [proper,joinWord]
          have pb : proper b := by
            constructor <;> intro h <;> cases d <;> rcases ha with ha | ha <;> simp_all [proper,joinWord]
          have am := ha.resolve_left pa.1
          have bm := hb.resolve_left pb.1
          exact ⟨a,am,b,bm,d,pa,pb,by intro h; cases d <;> simp_all [joinWord],eq⟩
        rcases hop with rfl | rfl
        · apply classify false; simp [a,b,hcsGateVal,joinWord]
        · apply classify true; simp [a,b,hcsGateVal,joinWord]

theorem extract {n} (G : Finset (BitVec n)) (good : ∀ v ∈ G, proper v)
    (bank : List (BitVec n)) (gs : List Gate)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (goals : ∀ v ∈ G, v ∈ gs.foldl hcsStep bank) :
    ∃ k S, k ≤ gs.length ∧ Plan G k S ∧ ∀ v ∈ S, v ∈ bank := by
  induction gs generalizing bank with
  | nil => exact ⟨0,G,by simp,.stop,goals⟩
  | cons g gs ih =>
    let z := hcsGateVal bank g
    obtain ⟨k,S,hk,tail,hs⟩ := ih (hcsStep bank g) (fun t h => legal t (List.mem_cons_of_mem _ h)) goals
    have members (v) (h : v ∈ S) : v ∈ bank ∨ v = z := by simpa [hcsStep,z] using hs v h
    by_cases needed : z ∈ S
    swap
    · exact ⟨k,S,by simp; omega,tail,fun v h => (members v h).resolve_right (fun eq => needed (eq ▸ h))⟩
    by_cases old : z ∈ bank
    · exact ⟨k,S,by simp; omega,tail,fun v h => (members v h).elim id (fun eq => eq ▸ old)⟩
    obtain ⟨a,ha,b,hb,d,pa,pb,ab,eq⟩ := binaryInputs bank g (legal g List.mem_cons_self)
      (planProper good tail z needed) old
    let U := S.erase z
    have sub (v) (h : v ∈ U) : v ∈ bank :=
      (members _ (Finset.mem_erase.mp h).2).resolve_right (Finset.mem_erase.mp h).1
    have undo : insert (joinWord d a b) U = S := by rw [← eq]; exact Finset.insert_erase needed
    have bank' : ∀ v ∈ insert a (insert b U), v ∈ bank := by simpa using ⟨ha,hb,sub⟩
    exact ⟨k+1,_,by simp; omega,Plan.step pa pb ab (fun h => old (by rw [show z = joinWord d a b from eq]; exact bank' _ h)) (undo ▸ tail),bank'⟩



def rise {n : Nat} (w : BitVec n) (i j : Nat) := w.getLsbD i = false ∧ w.getLsbD j = true

theorem riseJoin {n i j} {a b : BitVec n} {d} (h : rise (joinWord d a b) i j) :
    rise a i j ∨ rise b i j := by
  cases d <;> simp only [rise,joinWord,Bool.false_eq_true,ite_false,ite_true,BitVec.getLsbD_or,BitVec.getLsbD_and] at h ⊢ <;> grind

theorem backwardRise {n k i j} {G S : Finset (BitVec n)} (p : Plan G k S)
    (hit : ∃ w ∈ G, rise w i j) : ∃ w ∈ S, rise w i j := by
  induction p with
  | stop => exact hit
  | @step k U a b d pa pb ab fresh tail ih =>
    obtain ⟨w,hw,h⟩ := ih
    rcases Finset.mem_insert.mp hw with rfl | hw
    · rcases riseJoin h with ha | hb
      · exact ⟨a,by simp,ha⟩
      · exact ⟨b,by simp,hb⟩
    · exact ⟨w,by simp [hw],h⟩

def uniqueAt {n} (S : Finset (BitVec n)) (x w : BitVec n) : Prop :=
  ∃ i j, rise w i j ∧ ∀ z ∈ S, rise z i j → z = x

def tripleAt {n} (G S : Finset (BitVec n)) (x y : BitVec n) : Prop :=
  ∃ i j l, (∃ w ∈ G, rise w i j) ∧ (∃ w ∈ G, rise w j l) ∧
    ∀ z ∈ S, rise z i j ∨ rise z j l → z = x ∨ z = y

theorem degree {n : Nat} {g h : BitVec n} (different : g ≠ h)
    {k : Nat} {S F : Finset (BitVec n)} (p : Plan {g,h} k S)
    (single : ∀ x ∈ F, ∀ w ∈ ({g,h} : Finset _), uniqueAt S x w)
    (pairs : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → tripleAt {g,h} S x y) :
    F.card + S.card ≤ k + 2 := by
  induction p generalizing F with
  | stop =>
    have empty : F = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨_,_,hg,one⟩ := single x hx g (by simp)
      obtain ⟨_,_,hh,two⟩ := single x hx h (by simp)
      exact different ((one g (by simp) hg).trans (two h (by simp) hh).symm)
    simp [empty,different]
  | @step k U a b d pa pb ab fresh tail ih =>
    classical
    let P : Finset (BitVec n) := {a,b}
    let kept := P ∩ U
    let E := F \ kept
    let z := joinWord d a b
    let tag (x : BitVec n) := if x ∈ P then z else x
    have fsub {x} (hx : x ∈ E) : x ∈ F := (Finset.mem_sdiff.mp hx).1
    have pass {w i j} (hw : w ∈ insert z U) (up : rise w i j) :
        ∃ v ∈ insert a (insert b U), rise v i j ∧ ∀ x ∈ E, v = x → w = tag x := by
      rcases Finset.mem_insert.mp hw with rfl | hu
      · rcases riseJoin up with ha | hb
        · exact ⟨a,by simp,ha,fun x _ eq => by subst x; simp [tag,P]⟩
        · exact ⟨b,by simp,hb,fun x _ eq => by subst x; simp [tag,P]⟩
      · refine ⟨w,by simp [hu],up,?_⟩
        intro x hx eq
        subst x
        have hP : w ∉ P := fun hp => (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mpr ⟨hp,hu⟩)
        simp [tag,hP]
    have one {x goal} (hx : x ∈ E) (req : uniqueAt (insert a (insert b U)) x goal) :
        uniqueAt (insert z U) (tag x) goal := by
      obtain ⟨i,j,hg,only⟩ := req
      refine ⟨i,j,hg,?_⟩
      intro w hw hup
      obtain ⟨v,hv,up,route⟩ := pass hw hup
      exact route x hx (only v hv up)
    have two {x y} (hx : x ∈ E) (hy : y ∈ E) (ne : x ≠ y) :
        tripleAt {g,h} (insert z U) (tag x) (tag y) := by
      obtain ⟨i,j,l,first,last,both⟩ := pairs x (fsub hx) y (fsub hy) ne
      refine ⟨i,j,l,first,last,?_⟩
      intro w hw hup
      rcases hup with f | s
      · obtain ⟨v,hv,up,route⟩ := pass hw f
        exact (both v hv (Or.inl up)).imp (route x hx) (route y hy)
      · obtain ⟨v,hv,up,route⟩ := pass hw s
        exact (both v hv (Or.inr up)).imp (route x hx) (route y hy)
    have inj : Set.InjOn tag E := by
      intro x hx y hy eq
      by_contra ne
      obtain ⟨i,j,l,first,last,both⟩ := two hx hy ne
      obtain ⟨v,hv,up⟩ := backwardRise tail first
      obtain ⟨w,hw,dn⟩ := backwardRise tail last
      have ev := both v hv (Or.inl up)
      have ew := both w hw (Or.inr dn)
      have vw : v = w := by grind
      subst w
      exact Bool.noConfusion (up.2.symm.trans dn.1)
    have next := ih (F := E.image tag) (by
      intro v hv w hw
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
      exact one hx (single x (fsub hx) w hw)) (by
      intro v hv w hw ne
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hw
      exact two hx hy (fun e => ne (congrArg tag e)))
    have cardTag : (E.image tag).card = E.card := Finset.card_image_of_injOn inj
    have hzu : z ∉ U := fun hz => fresh (by simp [z] at hz; simp [hz])
    rw [cardTag,Finset.card_insert_of_notMem hzu] at next
    have split := Finset.card_sdiff_add_card_inter F kept
    have small : (F ∩ kept).card ≤ kept.card := Finset.card_le_card Finset.inter_subset_right
    have both := Finset.card_union_add_card_inter P U
    have pc : P.card = 2 := by simp [P,ab]
    have eq : P ∪ U = insert a (insert b U) := by ext; simp [P,or_assoc]
    change E.card + (F ∩ kept).card = F.card at split
    change (P ∪ U).card + kept.card = P.card + U.card at both
    rw [eq,pc] at both
    omega
def kept {n} (a b : BitVec n) (ka kb : Bool) (xs : List (BitVec n)) :=
  xs.filter fun x => (ka || x != a) && (kb || x != b)

theorem keptSet {n} {a b : BitVec n} {U : Finset (BitVec n)} {xs : List (BitVec n)}
    (eq : xs.toFinset = insert a (insert b U)) (ab : a ≠ b) :
    (kept a b (decide (a ∈ U)) (decide (b ∈ U)) xs).toFinset = U := by
  ext x
  simp only [kept,List.mem_toFinset,List.mem_filter,Bool.and_eq_true,Bool.or_eq_true,
    decide_eq_true_eq,bne_iff_ne]
  have hx : x ∈ xs ↔ x = a ∨ x = b ∨ x ∈ U := by rw [← List.mem_toFinset,eq]; simp
  grind

def branchChoices {n} (xs : List (BitVec n)) (visit : BitVec n → BitVec n → Bool → Bool → Bool → List (BitVec n) → Bool) :=
  xs.any fun a => xs.any fun b => a.toNat < b.toNat &&
    [false,true].any fun d =>
      let z := joinWord d a b
      !(xs.contains z) && (z != 0 && z != BitVec.allOnes n) &&
      [false,true].any fun ka => [false,true].any fun kb =>
        visit a b d ka kb (z :: kept a b ka kb xs)

theorem joinComm {n} (d : Bool) (a b : BitVec n) : joinWord d a b = joinWord d b a := by
  cases d <;> simp [joinWord,BitVec.and_comm,BitVec.or_comm]

theorem stepBranches {n k} {G : Finset (BitVec n)} {xs : List (BitVec n)}
    (p : Plan G (k+1) xs.toFinset) (good : ∀ w ∈ G, proper w) (nd : xs.Nodup)
    (visit : BitVec n → BitVec n → Bool → Bool → Bool → List (BitVec n) → Bool)
    (ih : ∀ a b d ka kb ys, ys.Nodup → Plan G k ys.toFinset → visit a b d ka kb ys = true) :
    branchChoices xs visit = true := by
  generalize heq : xs.toFinset = S at p
  cases p with
  | @step _ U a b d pa pb ab fresh tail =>
    have advance (a b : BitVec n) (ab : a.toNat < b.toNat) (eq : xs.toFinset = insert a (insert b U))
        (fresh : joinWord d a b ∉ insert a (insert b U))
        (tail : Plan G k (insert (joinWord d a b) U)) : branchChoices xs visit = true := by
      let z := joinWord d a b
      have hp := planProper good tail z (Finset.mem_insert_self ..)
      have xa : a ∈ xs := by rw [← List.mem_toFinset,eq]; simp
      have xb : b ∈ xs := by rw [← List.mem_toFinset,eq]; simp
      have hz : z ∉ xs := by simpa only [← List.mem_toFinset,eq] using fresh
      simp only [branchChoices,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,
        Bool.not_eq_true',bne_iff_ne]
      have hzf : xs.contains (joinWord d a b) = false := by simpa [z] using hz
      have ne : a ≠ b := fun e => (ne_of_lt ab) (congrArg BitVec.toNat e)
      refine ⟨a,xa,b,xb,ab,d,by cases d <;> simp,⟨hzf,hp⟩,decide (a ∈ U),by cases h : decide (a ∈ U) <;> simp,
        decide (b ∈ U),by cases h : decide (b ∈ U) <;> simp,?_⟩
      apply ih
      · apply List.nodup_cons.mpr
        exact ⟨fun h => hz (List.mem_filter.mp h).1,nd.filter _⟩
      · simpa only [List.toFinset_cons,keptSet eq ne] using tail
    have abn : a.toNat ≠ b.toNat := fun e => ab (BitVec.eq_of_toNat_eq e)
    rcases lt_or_gt_of_ne abn with h | h
    · exact advance a b h heq fresh tail
    · apply advance b a h
      · simpa [Finset.insert_comm] using heq
      · simpa only [joinComm d b a,Finset.insert_comm b a] using fresh
      · rwa [joinComm d b a]

theorem stopWords {n} {g h : BitVec n} {xs : List (BitVec n)} (p : Plan {g,h} 0 xs.toFinset) :
    (xs.contains g && xs.contains h) = true := by
  generalize eq : xs.toFinset = S at p
  cases p
  simp only [Bool.and_eq_true,List.contains_iff_mem,← List.mem_toFinset,eq]; simp


def field (w offset width : Nat) := (w >>> offset) % (2^width)

def riseB {n} (w : BitVec n) (i j : Nat) := !w.getLsbD i && w.getLsbD j

theorem riseSpec {n} {w : BitVec n} {i j} : riseB w i j = true ↔ rise w i j := by
  simp [riseB,rise]

def singleOK {n} (xs : List (BitVec n)) (x g : BitVec n) (code : Nat) :=
  let i := field code 0 6
  let j := field code 6 6
  riseB g i j && xs.all (fun w => !(riseB w i j) || w == x)

theorem singleSound {n xs x g c} (ok : @singleOK n xs x g c = true) :
    uniqueAt xs.toFinset x g := by
  simp only [singleOK,Bool.and_eq_true,riseSpec,List.all_eq_true] at ok
  refine ⟨_,_,ok.1,?_⟩
  intro w hw up
  have test := ok.2 w (List.mem_toFinset.mp hw)
  simpa [riseSpec.mpr up] using test

def tripleOK {n} (xs : List (BitVec n)) (x y g h : BitVec n) (code : Nat) :=
  let i := field code 0 6
  let j := field code 6 6
  let l := field code 12 6
  (riseB g i j || riseB h i j) && (riseB g j l || riseB h j l) &&
    xs.all (fun w => !(riseB w i j || riseB w j l) || (w == x || w == y))

theorem tripleSound {n xs x y g h c} (ok : @tripleOK n xs x y g h c = true) :
    tripleAt {g,h} xs.toFinset x y := by
  simp only [tripleOK,Bool.and_eq_true,Bool.or_eq_true,riseSpec,List.all_eq_true] at ok
  refine ⟨field c 0 6,field c 6 6,field c 12 6,?_,?_,?_⟩
  · exact ok.1.1.elim (fun h => ⟨g,by simp,h⟩) (fun e => ⟨h,by simp,e⟩)
  · exact ok.1.2.elim (fun h => ⟨g,by simp,h⟩) (fun e => ⟨h,by simp,e⟩)
  · intro w hw up
    have H := ok.2 w (List.mem_toFinset.mp hw)
    rcases up with up | up <;> simpa [riseSpec.mpr up] using H

def pairIndex (i j : Nat) := (max i j) * ((max i j)-1) / 2 + min i j

def rejected {n} (g h : BitVec n) (fuel : Nat) (xs : List (BitVec n)) (c : Nat) :=
  if xs.length > fuel + 2 then true
  else if c % 4 == 1 then
    let i := field c 2 6
    let j := field c 8 6
    (riseB g i j || riseB h i j) && xs.all (fun w => !(riseB w i j))
  else if c % 4 == 2 then
    let fs := xs.filter (fun w => c.testBit (2 + xs.idxOf w))
    (fs.length + xs.length > fuel+2) &&
      (fs.all fun w =>
        let i := fs.idxOf w
        singleOK xs w g (c >>> (18 + i*24)) && singleOK xs w h (c >>> (30+i*24))) &&
      (fs.all fun x => fs.all fun y =>
        x == y || tripleOK xs x y g h (c >>> (18+24*fs.length+18*pairIndex (fs.idxOf x) (fs.idxOf y))))
  else false

theorem rejectSound {n} {g h : BitVec n} {xs : List (BitVec n)} {k cap c : Nat}
    (ne : g ≠ h) (nd : xs.Nodup) (hk : k ≤ cap) (p : Plan {g,h} k xs.toFinset) :
    rejected g h cap xs c = false := by
  have size := planSize p
  have gc : ({g,h} : Finset _).card ≤ 2 := Finset.card_le_two
  rw [List.toFinset_card_of_nodup nd] at size
  unfold rejected
  split
  · omega
  split
  · apply Bool.eq_false_iff.mpr
    intro check
    simp only [Bool.and_eq_true,Bool.or_eq_true,riseSpec,List.all_eq_true,Bool.not_eq_true'] at check
    obtain ⟨hit,absent⟩ := check
    have reach := backwardRise p (hit.elim (fun hg => ⟨g,by simp,hg⟩) (fun hh => ⟨h,by simp,hh⟩))
    obtain ⟨w,hw,up⟩ := reach
    simpa [absent w (List.mem_toFinset.mp hw)] using riseSpec.mpr up
  split
  · apply Bool.eq_false_iff.mpr
    intro check
    let fs := xs.filter fun w => c.testBit (2 + xs.idxOf w)
    simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,beq_iff_eq] at check
    obtain ⟨⟨excess,each⟩,two⟩ := check
    have proof := degree (F := fs.toFinset) ne p (by
      intro x hx w hw
      have checks := each x (List.mem_toFinset.mp hx)
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact singleSound checks.1
      · obtain rfl := Finset.mem_singleton.mp hw
        exact singleSound checks.2) (by
      intro x hx y hy hxy
      exact tripleSound ((two x (List.mem_toFinset.mp hx) y (List.mem_toFinset.mp hy)).resolve_left hxy))
    rw [List.toFinset_card_of_nodup nd,List.toFinset_card_of_nodup (nd.filter _)] at proof
    change fs.length + xs.length > cap+2 at excess
    change fs.length + xs.length ≤ k+2 at proof
    omega
  · rfl

def Excluded {n} (g h : BitVec n) (fuel : Nat) (xs : List (BitVec n)) :=
  ∀ k, k ≤ fuel → Plan {g,h} k xs.toFinset → False

def branchKey {n} (xs : List (BitVec n)) (a b : BitVec n) (d ka kb : Bool) :=
  (((xs.idxOf a * xs.length + xs.idxOf b)*2 + d.toNat)*2 + ka.toNat)*2 + kb.toNat

def scan {n} (g h : BitVec n) (cap : Nat) (xs : List (BitVec n)) (data : Array Nat)
    (known : List (List (BitVec n))) :=
  branchChoices xs (fun a b d ka kb ys =>
    !(rejected g h cap ys (data[branchKey xs a b d ka kb]?.getD 0)) && !(known.contains ys))

theorem nodeExcluded {n} {g h : BitVec n} {cap : Nat} {xs : List (BitVec n)} {data known}
    (ne : g ≠ h) (good : ∀ v ∈ ({g,h} : Finset _), proper v) (nd : xs.Nodup)
    (stop : (xs.contains g && xs.contains h) = false)
    (next : ∀ ys ∈ known, Excluded g h cap ys)
    (checked : scan g h cap xs data known = false) : Excluded g h (cap+1) xs := by
  intro k hk run
  cases k with
  | zero => have := stopWords run; simp_all
  | succ k =>
    have search := stepBranches run good nd
      (fun a b d ka kb ys => !(rejected g h cap ys (data[branchKey xs a b d ka kb]?.getD 0)) && !(known.contains ys))
      (by
        intro a b d ka kb ys hnd hp
        have no := rejectSound (c := (data[branchKey xs a b d ka kb]?.getD 0)) ne hnd (by omega : k ≤ cap) hp
        have absent : ys ∉ known := fun mem => next _ mem k (by omega) hp
        simp [no,absent])
    change scan g h cap xs data known = true at search
    simp_all


def goal : BitVec 64 := 0xa8a8a888a8888888
def restricted : BitVec 64 := 0xa8a8888888888888
def raw : List (BitVec 64) := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
theorem different : goal ≠ restricted := by decide
theorem properGoals : ∀ v ∈ ({goal,restricted} : Finset _), proper v := by
  simp only [Finset.mem_insert,Finset.mem_singleton]
  rintro v (rfl|rfl) <;> unfold proper <;> decide

def bank0 : List (BitVec 64) := [0xffffccccffffcccc, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffffffff00000000]
def codes0 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x1d35,0x1d35,0x2d35,0xdd383443443083080032,0x3555,0x3595,0x3555,0xd6db030830b597594001a,0x2db1,0x2db1,0xdd675b690dd375c5d64344347595d340036,0xdd675c5d643443440062,0x309,0x309,0x1d35,0xd6db830830b595d34001a,0,0,0,0,0,0,0,0,0x1d39,0x1d39,0xd6db0374e0dd37599d3b595d34344344001e,0xd6db3599d3b595d34001a,0x309,0x309,0x345,0xd6db830830b595d34001a,0x309,0x309,0xdd343759d6da4344347595d375c5d64002e,0xdd34344347595d34002a,0x319,0x319,0x1d65,0xd6db031831b595d34001a,0x309,0x309,0xdd675b690dd375c5d64344347595d34006a,0xdd34344347595d34002a,0x329,0x329,0x1d55,0xd6db032832b595d34001a,0x309,0x309,0xd6da75759d5d375c5d67595d37556d34004e,0xdd34344347595d34002a,0x2d35,0x389,0x2d35,0xd6db038838b595d34001a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x345,0x345,0x1d65,0xd6db030830b595d34001a,0x355,0x355,0xdd343759d6da4354357595d375c5d64002e,0xd6db030830b595d34001a,0x345,0x345,0x1d55,0xd6db030830b595d34001a,0x365,0x365,0xdd18374dd6d9836436430830b595d34003a,0xd6db030830b595d34001a,0x2d35,0x345,0x2d35,0xd6db030830b595d34001a,0x3c5,0x3c5,0xd6d3b574ed5d3430830b595d37556d34001e,0xd6db030830b595d34001a,0x2da5,0x2da5,0xdd38374dd6db030430430830b595d34001e,0xdd383443443083080032,0x1d35,0x1d65,0x1d35,0xd6db030830b595d34001a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x35c5,0x35c5,0xdd38374dd6db034434430830b595d34003a,0xd6db030830b595d34001a,0x1d55,0x1d65,0x1d55,0xd6db030830b595d34001a,0x1d65,0x1d65,0xd6db3574ed5d3430830b595d37556d34001e,0xd6db030830b595d34001a,0x2d35,0x2da5,0x2d35,0xd6db030830b595d34001a,0x2d95,0x2d95,0x3595,0xd6db030830b597594001a,0x1d35,0x1d55,0x1d35,0xd6db030830b5b5d34001a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x1d55,0x1d55,0x3555,0xd6db030830b595d34001a,0x2d35,0x2d95,0x2d35,0xd6db030830b595d34001a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded0 : Excluded goal restricted 7 bank0 := by
  apply nodeExcluded (data := codes0) (known := []) different properGoals (by decide) (by decide)
  · simp
  · decide +kernel

def bank1 : List (BitVec 64) := [0xffffccccffffcccc, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
def codes1 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x2d35,0xdd70304304308308001a,0x2d35,0x3083080012,0x3555,0xdd70344344308308001a,0x3555,0x3083080012,0x2db1,0x2db1,0xdd675c5d643443440032,0x3443440022,0x309,0x309,0xdd70304304308308001a,0x3083080012,0,0,0,0,0,0,0,0,0x1d71,0x1d71,0xdd735d1d703443440016,0x35d1d700012,0x309,0x309,0x345,0x3083080012,0x309,0x309,0xdd643443475c5d640026,0x3083080012,0x319,0x319,0x1d65,0x3183180012,0x309,0x309,0xdd675c5d643443440062,0x3083080012,0x329,0x329,0x1d55,0x3283280012,0x309,0x309,0xdd675c5d643443440062,0x3083080012,0x349,0x349,0xd6df034834b595d34001a,0x3483480012,0x309,0x309,0xd5d7030830b556d340016,0x3083080012,0x2d35,0x389,0x2d35,0x3883880012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x345,0x345,0x1d65,0x3083080012,0x355,0x355,0xdd643543575c5d640026,0x3083080012,0x345,0x345,0x1d55,0x3083080012,0x365,0x365,0xdd583643643083080032,0x3083080012,0x345,0x345,0xd6db030830b595d34001a,0x3083080012,0,0,0,0,0x2d35,0x345,0x2d35,0x3083080012,0x3c5,0x3c5,0xd5d7030830b556d340016,0x3083080012,0x2da5,0x2da5,0xdd70304304308308001a,0x3083080012,0x1d65,0x1d65,0xdd70314314308308001a,0x3083080012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x35c5,0x35c5,0xdd703443443083080032,0x3083080012,0x1d55,0x1d65,0x1d55,0x3083080012,0x2da5,0x2da5,0xdd703443443083080032,0x3083080012,0x1d65,0x1d65,0xd6db030830b595d34001a,0x3083080012,0x1d65,0x1d65,0xd5d7030830b556d340016,0x3083080012,0x2d35,0x2da5,0x2d35,0x3083080012,0x2d95,0x2d95,0xdd70304304308308001a,0x3083080012,0x1d55,0x1d55,0xdd70324324308308001a,0x3083080012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x2d95,0x2d95,0xd6db030830b597594001a,0x3083080012,0x1d55,0x1d55,0xd6db030830b5b5d34001a,0x3083080012,0x1d55,0x1d55,0x3555,0x3083080012,0x2d35,0x2d95,0x2d35,0x3083080012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x2d35,0xdd383443443083080032,0x2d35,0x3083080012,0x3555,0xd6db030830b597594001a,0x3555,0x3083080012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded1 : Excluded goal restricted 7 bank1 := by
  apply nodeExcluded (data := codes1) (known := []) different properGoals (by decide) (by decide)
  · simp
  · decide +kernel

def bank2 : List (BitVec 64) := [0xffffffffcccccccc, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000]
def codes2 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x1d71,0x1d71,0xeda757590ed375c5d64384387556d340036,0xeda75c5d643843840062,0x309,0x309,0x2d35,0xd5d7830830b556d34001a,0,0,0,0,0,0,0,0,0x2d39,0x2d39,0xd5d703b4e0ed3755ad3b556d34384384001e,0xd5d7355ad3b556d34001a,0x309,0x309,0x385,0xd5d7830830b556d34001a,0x309,0x309,0xed343b69d5d64384387556d375c5d64002e,0xed34384387556d34002a,0x319,0x319,0x1d65,0xd5d7031831b556d34001a,0x309,0x309,0xeda757590ed375c5d64384387556d34006a,0xed34384387556d34002a,0x329,0x329,0x1d55,0xd5d7032832b556d34001a,0x309,0x309,0xd5d675b69d5d375c5d67556d37595d34004e,0xed34384387556d34002a,0x1d35,0x349,0x1d35,0xd5d7034834b556d34001a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x1d65,0x385,0x1d65,0xd5d7030830b556d34001a,0x395,0x395,0xed343b69d5d64394397556d375c5d64002e,0xd5d7030830b556d34001a,0x1d55,0x385,0x1d55,0xd5d7030830b556d34001a,0x3a5,0x3a5,0xed183b4dd5d583a43a430830b556d34003a,0xd5d7030830b556d34001a,0x1d35,0x385,0x1d35,0xd5d7030830b556d34001a,0x3c5,0x3c5,0xd5d3b5b4ed5d3430830b556d37595d34001e,0xd5d7030830b556d34001a,0x1d65,0x1d65,0xdd703b4dd5d7030430430830b556d34001e,0xed383843843083080032,0x2d35,0x2da5,0x2d35,0xd5d7030830b556d34001a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x35c5,0x35c5,0xed383b4dd5d7038438430830b556d34003a,0xd5d7030830b556d34001a,0x1d55,0x1d65,0x1d55,0xd5d7030830b556d34001a,0x2da5,0x2da5,0xd5d735b4ed5d3430830b556d37595d34001e,0xd5d7030830b556d34001a,0x1d35,0x1d65,0x1d35,0xd5d7030830b556d34001a,0x1d55,0x1d55,0x3555,0xd5d7030830b557554001a,0x2d35,0x2d95,0x2d35,0xd5d7030830b576d34001a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x2d95,0x2d95,0x3595,0xd5d7030830b556d34001a,0x1d35,0x1d55,0x1d35,0xd5d7030830b556d34001a,0x1d35,0x1d35,0x2d35,0xed383843843083080032,0x3555,0x3595,0x3555,0xd5d7030830b557554001a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded2 : Excluded goal restricted 7 bank2 := by
  apply nodeExcluded (data := codes2) (known := []) different properGoals (by decide) (by decide)
  · simp
  · decide +kernel

def bank3 : List (BitVec 64) := [0xffffffffcccccccc, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
def codes3 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x1d71,0x1d71,0xeda75c5d643843840032,0x3843840022,0x309,0x309,0xdd78304304308308001a,0x3083080012,0,0,0,0,0,0,0,0,0x1d71,0x1d71,0xedb35d1d703843840016,0x35d1d700012,0x309,0x309,0x385,0x3083080012,0x309,0x309,0xeda43843875c5d640026,0x3083080012,0x319,0x319,0x1d65,0x3183180012,0x309,0x309,0xeda75c5d643843840062,0x3083080012,0x329,0x329,0x1d55,0x3283280012,0x309,0x309,0xd6db030830b595d340016,0x3083080012,0x1d35,0x349,0x1d35,0x3483480012,0x309,0x309,0xeda75c5d643843840062,0x3083080012,0x389,0x389,0xd5df038838b556d34001a,0x3883880012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x1d65,0x385,0x1d65,0x3083080012,0x395,0x395,0xeda43943975c5d640026,0x3083080012,0x1d55,0x385,0x1d55,0x3083080012,0x3a5,0x3a5,0xed983a43a43083080032,0x3083080012,0x1d35,0x385,0x1d35,0x3083080012,0x3c5,0x3c5,0xd6db030830b595d340016,0x3083080012,0x385,0x385,0xd5d7030830b556d34001a,0x3083080012,0,0,0,0,0x1d65,0x1d65,0xdd70304304308308001a,0x3083080012,0x2da5,0x2da5,0xdd70314314308308001a,0x3083080012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x35c5,0x35c5,0xedb03843843083080032,0x3083080012,0x1d55,0x1d65,0x1d55,0x3083080012,0x2da5,0x2da5,0xd6db030830b595d340016,0x3083080012,0x1d35,0x1d65,0x1d35,0x3083080012,0x1d65,0x1d65,0xedb03843843083080032,0x3083080012,0x2da5,0x2da5,0xd5d7030830b556d34001a,0x3083080012,0x1d55,0x1d55,0xdd70304304308308001a,0x3083080012,0x2d95,0x2d95,0xdd70324324308308001a,0x3083080012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x2d95,0x2d95,0x3595,0x3083080012,0x1d35,0x1d55,0x1d35,0x3083080012,0x1d55,0x1d55,0xd5d7030830b557554001a,0x3083080012,0x2d95,0x2d95,0xd5d7030830b576d34001a,0x3083080012,0x1d35,0x1d35,0xdd70304304308308001a,0x3083080012,0x3595,0x3595,0xdd70344344308308001a,0x3083080012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x1d35,0x1d35,0xed383843843083080032,0x3083080012,0x3595,0x3595,0xd5d7030830b557554001a,0x3083080012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded3 : Excluded goal restricted 7 bank3 := by
  apply nodeExcluded (data := codes3) (known := []) different properGoals (by decide) (by decide)
  · simp
  · decide +kernel

def bank4 : List (BitVec 64) := [0xffffcccccccccccc, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
def codes4 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x2d35,0x308308000a,0x2d35,0,0xd5d7030830b556d34000e,0x308308000a,0x3083080012,0,0x1d71,0x1d71,0x3c43c40012,0,0x309,0x309,0x308308000a,0,0,0,0,0,0,0,0,0,0x1d71,0x1d71,0x3c43c40006,0,0x309,0x309,0x3c5,0,0x309,0x309,0x35c5d640006,0,0x319,0x319,0x1d65,0,0x309,0x309,0x3083080012,0,0x329,0x329,0x1d55,0,0x309,0x309,0x3083080012,0,0x1d35,0x349,0x1d35,0,0x309,0x309,0x3083080012,0,0x2d35,0x389,0x2d35,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x1d65,0x3c5,0x1d65,0,0xdd643143143c5d64000e,0x3c43c40006,0x35c5d640006,0,0x1d55,0x3c5,0x1d55,0,0x3e5,0x3e5,0x3083080012,0,0x1d35,0x3c5,0x1d35,0,0x3c5,0x3c5,0x3083080012,0,0x2d35,0x3c5,0x2d35,0,0x3c5,0x3c5,0x3083080012,0,0x1d65,0x1d65,0x308308000a,0,0x35c5,0x35c5,0x308308000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x35c5,0x35c5,0x3083080012,0,0x1d55,0x1d65,0x1d55,0,0x2da5,0x2da5,0x3083080012,0,0x1d35,0x1d65,0x1d35,0,0x1d65,0x1d65,0x3083080012,0,0x2d35,0x2da5,0x2d35,0,0x1d55,0x1d55,0x308308000a,0,0xdd58324324308308001a,0x3083080012,0x308308000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x2d95,0x2d95,0x3597594000a,0,0x1d35,0x1d55,0x1d35,0,0x1d55,0x1d55,0x3557554000a,0,0x2d35,0x2d95,0x2d35,0,0x1d35,0x1d35,0x308308000a,0,0xd6db030830b595d34000e,0x3083080012,0x308308000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x1d35,0x1d35,0x2d35,0,0xd5d7030830b557554001a,0x3597594000a,0x3557554000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded4 : Excluded goal restricted 6 bank4 := by
  apply nodeExcluded (data := codes4) (known := []) different properGoals (by decide) (by decide)
  · simp
  · decide +kernel

def bank5 : List (BitVec 64) := [0xf0f0f0f0f0f00000, 0xffff000000000000, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00]
def codes5 : Array Nat := #[0,0,0,0,0,0,0,0,0x1d25,0x1d25,0xd5d7030830b5575540016,0x3083080022,0x3555,0x35c5,0x3555,0x35c75c4000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x35c5,0x35c5,0xd5d7030830b5575540032,0x35c75c4000a,0x1d25,0x1d25,0x1d55,0x35e5d24000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x309,0x309,0xd5d275575575c5d24000e,0x35575540012,0x1d25,0x359,0x1d25,0x35c5d24000a,0x309,0x309,0xd5d275c5d27557554000e,0x35c5d24000a,0x3555,0x3c9,0x3555,0x35c5d24000a,0,0,0,0,0,0,0,0,0x1d71,0x1d71,0xdd275c5d24304304000e,0x35c5d24000a,0x305,0x309,0x305,0x35c5d24000a,0x309,0x309,0xd5d275575575c5d24001a,0x35c5d24000a,0x329,0x329,0x1d55,0x35c5d24000a,0x305,0x305,0x1d25,0x35c5d24000a,0x355,0x355,0xd5d275575575c5d24000e,0x35575540012,0x305,0x305,0x3555,0x35c5d24000a,0x3c5,0x3c5,0xd5d275c5d27557554000e,0x35c5d24000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x305,0x305,0x1d55,0x35c5d24000a,0x325,0x325,0xd5d275575575c5d24001a,0x35c5d24000a,0,0,0,0,0,0,0,0,0x1d55,0x1d55,0x3555,0x35c5d24000a,0x3575,0xdd243043075c5d24004a,0x3575,0x35c5d24000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded5 : Excluded goal restricted 5 bank5 := by
  apply nodeExcluded (data := codes5) (known := []) different properGoals (by decide) (by decide)
  · simp
  · decide +kernel

def bank6 : List (BitVec 64) := [0xff00ff00ff000000, 0xffff000000000000, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0]
def codes6 : Array Nat := #[0,0,0,0,0,0,0,0,0x1d15,0x1d15,0x3515,0x35175140012,0x3575,0xdd703043043083080032,0x3575,0x3083080022,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x309,0x309,0xd5d675c5d67517514004a,0x35175140012,0x1d15,0x369,0x1d15,0x35175140012,0x309,0x309,0xd5d7030830b5175140016,0x3083080022,0x3515,0x3c9,0x3515,0x35175140012,0,0,0,0,0,0,0,0,0x1d71,0x1d71,0xdd735d1d703043040026,0x35175140012,0x305,0x309,0x305,0x35175140012,0x309,0x309,0xd5d675175175c5d640016,0x35175140012,0x319,0x319,0x1d65,0x35175140012,0x305,0x305,0x1d15,0x35175140012,0x365,0x365,0xd5d1830830b517514001a,0x35175140012,0x305,0x305,0x3515,0x35175140012,0x3c5,0x3c5,0xd5d7030830b5175140016,0x3083080022,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x305,0x305,0x1d65,0x35175140012,0x315,0x315,0xd5d675175175c5d640016,0x35175140012,0x35c5,0x35c5,0xd5d7030830b517514001a,0x35175140012,0x1d15,0x1d65,0x1d15,0x35175140012,0x1d65,0x1d65,0xd5d7030830b5175140016,0x3083080022,0x3515,0x35c5,0x3515,0x35175140012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded6 : Excluded goal restricted 5 bank6 := by
  apply nodeExcluded (data := codes6) (known := []) different properGoals (by decide) (by decide)
  · simp
  · decide +kernel

def bank7 : List (BitVec 64) := [0xffffffffffff0000, 0xffff000000000000, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
def codes7 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x309,0x309,0xd5d675c5d67557554004a,0x35575540012,0x1d35,0x349,0x1d35,0x35575540012,0x309,0x309,0xd5d7030830b5575540016,0x3083080022,0x3555,0x3c9,0x3555,0x35575540012,0,0,0,0,0,0,0,0,0x1d71,0x1d71,0xdd735d1d703043040026,0x35575540012,0x305,0x309,0x305,0x35575540012,0x309,0x309,0xd5d675575575c5d640016,0x35575540012,0x319,0x319,0x1d65,0x35575540012,0x309,0x309,0xd5d675c5d675575540092,0x35575540012,0x329,0x329,0x1d55,0x35575540012,0x305,0x305,0x1d35,0x35575540012,0x345,0x345,0xd5d3830830b557554001a,0x35575540012,0x305,0x305,0x3555,0x35575540012,0x3c5,0x3c5,0xd5d7030830b5575540016,0x3083080022,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x305,0x305,0x1d65,0x35575540012,0x315,0x315,0xd5d675575575c5d640016,0x35575540012,0x305,0x305,0x1d55,0x35575540012,0x325,0x325,0xd5d5830830b5575540032,0x35575540012,0,0xd5d675575575c5d640016,0xd5d7030830b557554001a,0x35575540012,0x1d35,0x1d65,0x1d35,0x35575540012,0x1d65,0x1d65,0xd5d7030830b5575540016,0x3083080022,0x3555,0x35c5,0x3555,0x35575540012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x35c5,0x35c5,0xd5d7030830b5575540032,0x35575540012,0x1d55,0x1d65,0x1d55,0x35575540012,0,0xd5d7030830b5575540032,0xd5d7030830b517514001a,0x35575540012,0x1d35,0x1d55,0x1d35,0x35575540012,0x1d55,0x1d55,0x3555,0x35575540012,0x3575,0xdd703043043083080062,0x3575,0x3083080022,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded7 : Excluded goal restricted 6 bank7 := by
  apply nodeExcluded (data := codes7) (known := [bank5, bank6]) different properGoals (by decide) (by decide)
  · intro ys hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl | rfl
    · exact excluded5
    · exact excluded6
  · decide +kernel

def bank8 : List (BitVec 64) := [0xffff000000000000, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
def codes8 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x309,0x309,0xdd70304304308308001a,0x3083080012,0x3c9,0x3c9,0xddf03043043c83c8001a,0x3c83c80012,0,0,0,0,0,0,0,0,0x1d71,0x1d71,0xdd735d1d703043040016,0x35d1d700012,0x305,0x309,0x305,0x3083080012,0x309,0x309,0xdd643043075c5d640026,0x3083080012,0x319,0x319,0x1d65,0x3183180012,0x309,0x309,0xdd675c5d643043040062,0x3083080012,0x329,0x329,0x1d55,0x3283280012,0x309,0x309,0xedb03043043083080032,0x3083080012,0x1d35,0x349,0x1d35,0x3483480012,0x309,0x309,0xdd703043043083080032,0x3083080012,0x2d35,0x389,0x2d35,0x3883880012,0x305,0x305,0xdd70304304308308001a,0x3083080012,0x3c5,0x3c5,0,0x3083080012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x305,0x305,0x1d65,0x3083080012,0x315,0x315,0xdd643143175c5d640026,0x3083080012,0x305,0x305,0x1d55,0x3083080012,0x325,0x325,0xdd583243243083080032,0x3083080012,0x305,0x305,0x1d35,0x3083080012,0x345,0x345,0xdd383443443083080032,0x3083080012,0x305,0x305,0x2d35,0x3083080012,0x385,0x385,0xed383843843083080032,0x3083080012,0x1d65,0x1d65,0xdd70304304308308001a,0x3083080012,0x35c5,0x35c5,0xdd70304304308308001a,0x3083080012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x35c5,0x35c5,0xdd703043043083080032,0x3083080012,0x1d55,0x1d65,0x1d55,0x3083080012,0x2da5,0x2da5,0xdd703043043083080032,0x3083080012,0x1d35,0x1d65,0x1d35,0x3083080012,0x1d65,0x1d65,0xdd703043043083080032,0x3083080012,0x2d35,0x2da5,0x2d35,0x3083080012,0x1d55,0x1d55,0xdd70304304308308001a,0x3083080012,0xdd375b6c0dd735b5d34304304308308005a,0xdd703043043083080032,0xdd70304304308308001a,0x3083080012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x2d95,0x2d95,0xd6db030830b597594001a,0x3083080012,0x1d35,0x1d55,0x1d35,0x3083080012,0x1d55,0x1d55,0xd5d7030830b557554001a,0x3083080012,0x2d35,0x2d95,0x2d35,0x3083080012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd6db030830b597594001a,0xd5d7030830b557554001a,0x3083080012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded8 : Excluded goal restricted 7 bank8 := by
  apply nodeExcluded (data := codes8) (known := [bank4, bank7]) different properGoals (by decide) (by decide)
  · intro ys hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl | rfl
    · exact excluded4
    · exact excluded7
  · decide +kernel

def bank9 : List (BitVec 64) := [0xffff000000000000, 0xf0f0f0f0f0f00000, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00]
def codes9 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x1d25,0x1d25,0xd5d7030830b5575540016,0x3083080022,0x3555,0x35c5,0x3555,0x3557554000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x35c5,0x35c5,0xd5d7030830b557554002a,0x3557554000a,0x1d25,0x1d25,0x1d55,0x3557554000a,0x309,0x309,0xd5d275c5d27557554000e,0x35c5d240012,0x3555,0x3c9,0x3555,0x3557554000a,0x309,0x309,0xd5d275575575c5d24000e,0x3557554000a,0x1d25,0x359,0x1d25,0x3557554000a,0,0,0,0,0,0,0,0,0x1d71,0x1d71,0xdd275c5d243043040016,0x3557554000a,0x305,0x309,0x305,0x3557554000a,0x309,0x309,0xd5d275c5d27557554001a,0x3557554000a,0x329,0x329,0x1d55,0x3557554000a,0x305,0x305,0x3555,0x3557554000a,0x3c5,0x3c5,0xd5d275c5d27557554000e,0x35c5d240012,0x305,0x305,0x1d25,0x3557554000a,0x355,0x355,0xd5d275575575c5d24000e,0x3557554000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x305,0x305,0x1d55,0x3557554000a,0x325,0x325,0xd5d275c5d27557554001a,0x3557554000a,0x1d55,0x1d55,0x3555,0x3557554000a,0x3575,0xdd243043075c5d240052,0x3575,0x35c5d240012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded9 : Excluded goal restricted 5 bank9 := by
  apply nodeExcluded (data := codes9) (known := []) different properGoals (by decide) (by decide)
  · simp
  · decide +kernel

def bank10 : List (BitVec 64) := [0xf0f0f0f0f0f00000, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
def codes10 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x35c5,0x35c5,0xdd703043043083080032,0x35c75c4000a,0x1d55,0x1d65,0x1d55,0x35e5d64000a,0x2da5,0x2da5,0xd6db030830b5975940016,0x3083080012,0x1d65,0x1d65,0x3595,0x35c5d64000a,0x1d65,0x1d65,0xd5d7030830b5575540016,0x3083080012,0x3555,0x2da5,0x3555,0x35c6da4000a,0x309,0x309,0xdd643043075c5d640016,0x3083080012,0x359,0x359,0x1d65,0x35c5d64000a,0,0,0,0,0,0,0,0,0x1d71,0x1d71,0xdd675c5d64304304000e,0x35c5d64000a,0x305,0x309,0x305,0x35c5d64000a,0x309,0x309,0xdd643043075c5d64002a,0x35c5d64000a,0x329,0x329,0x1d55,0x35c5d64000a,0x309,0x309,0xd6da75c5d67597594000e,0x35c5d64000a,0x349,0x349,0x3595,0x35c5d64000a,0x309,0x309,0xd5d675c5d67557554000e,0x35c5d64000a,0x3555,0x389,0x3555,0x35c5d64000a,0x305,0x305,0x1d65,0x35c5d64000a,0x355,0x355,0xdd643543575c5d640016,0x3083080012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x305,0x305,0x1d55,0x35c5d64000a,0x325,0x325,0xdd643243275c5d64002a,0x35c5d64000a,0x305,0x305,0x3595,0x35c5d64000a,0x345,0x345,0xd6da75c5d67597594000e,0x35c5d64000a,0x305,0x305,0x3555,0x35c5d64000a,0x385,0x385,0xd5d675c5d67557554000e,0x35c5d64000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x2d95,0x2d95,0x3595,0x35c5d64000a,0x1d55,0x1d55,0x35b5,0x35c5d64000a,0x1d55,0x1d55,0x3555,0x35c5d64000a,0x3575,0x2d95,0x3575,0x35c5d64000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd6da75c5d27597594000e,0xd5d675c6d27557554000e,0x35c5d64000a,0x3555,0x3595,0x3555,0x35c5d64000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded10 : Excluded goal restricted 6 bank10 := by
  apply nodeExcluded (data := codes10) (known := [bank9]) different properGoals (by decide) (by decide)
  · intro ys hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl
    · exact excluded9
  · decide +kernel

def bank11 : List (BitVec 64) := [0xffff000000000000, 0xff00ff00ff000000, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0]
def codes11 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x1d15,0x1d15,0x3515,0x3517514000a,0x3575,0xdd703043043083080032,0x3575,0x3083080022,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x309,0x309,0xd5d7030830b5175140016,0x3083080022,0x3515,0x3c9,0x3515,0x3517514000a,0x309,0x309,0xd5d675c5d67517514004a,0x3517514000a,0x1d15,0x369,0x1d15,0x3517514000a,0,0,0,0,0,0,0,0,0x1d71,0x1d71,0xdd735d1d703043040026,0x3517514000a,0x305,0x309,0x305,0x3517514000a,0x309,0x309,0xd5d675175175c5d64000e,0x3517514000a,0x319,0x319,0x1d65,0x3517514000a,0x305,0x305,0x3515,0x3517514000a,0x3c5,0x3c5,0xd5d7030830b5175140016,0x3083080022,0x305,0x305,0x1d15,0x3517514000a,0x365,0x365,0xd5d1830830b517514001a,0x3517514000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x305,0x305,0x1d65,0x3517514000a,0x315,0x315,0xd5d675175175c5d64000e,0x3517514000a,0x1d65,0x1d65,0xd5d7030830b5175140016,0x3083080022,0x3515,0x35c5,0x3515,0x3517514000a,0x35c5,0x35c5,0xd5d7030830b517514001a,0x3517514000a,0x1d15,0x1d65,0x1d15,0x3517514000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded11 : Excluded goal restricted 5 bank11 := by
  apply nodeExcluded (data := codes11) (known := []) different properGoals (by decide) (by decide)
  · simp
  · decide +kernel

def bank12 : List (BitVec 64) := [0xff00ff00ff000000, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xffff0000ffff0000, 0xffffffff00000000]
def codes12 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x2d95,0x2d95,0x3595,0x3083080012,0x1d55,0x1d55,0x35b5,0x3083080012,0x1d55,0x1d55,0x3555,0x3083080012,0x3575,0x2d95,0x3575,0x3083080012,0x309,0x309,0xdd675c5d643043040032,0x3083080012,0x1d55,0x369,0x1d55,0x3683680012,0,0,0,0,0,0,0,0,0x1d71,0x1d71,0xdd735d1d703043040016,0x35d1d700012,0x305,0x309,0x305,0x3083080012,0x309,0x309,0xdd643043075c5d640026,0x3083080012,0x319,0x319,0x1d65,0x3183180012,0x309,0x309,0xd6db030830b5975940016,0x3083080012,0x349,0x349,0x3595,0x3483480012,0x309,0x309,0xd5d7030830b5575540016,0x3083080012,0x3555,0x389,0x3555,0x3883880012,0x305,0x305,0x1d55,0x3083080012,0x365,0x365,0xdd58364364308308001a,0x3083080012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x305,0x305,0x1d65,0x3083080012,0x315,0x315,0xdd643143175c5d640026,0x3083080012,0x305,0x305,0x3595,0x3083080012,0x345,0x345,0xd6db030830b5975940016,0x3083080012,0x305,0x305,0x3555,0x3083080012,0x385,0x385,0xd5d7030830b5575540016,0x3083080012,0x35c5,0x35c5,0xdd70304304308308001a,0x3083080012,0x1d55,0x1d65,0x1d55,0x3083080012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x2da5,0x2da5,0xd6db030830b5975940016,0x3083080012,0x1d65,0x1d65,0x3595,0x3083080012,0x1d65,0x1d65,0xd5d7030830b5575540016,0x3083080012,0x3555,0x2da5,0x3555,0x3083080012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd6db030830b5975940016,0xd5d7030830b5575540016,0x3083080012,0x3555,0x3595,0x3555,0x3083080012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded12 : Excluded goal restricted 6 bank12 := by
  apply nodeExcluded (data := codes12) (known := [bank11]) different properGoals (by decide) (by decide)
  · intro ys hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl
    · exact excluded11
  · decide +kernel

def bank13 : List (BitVec 64) := [0xffff000000000000, 0xffffffffffff0000, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00]
def codes13 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x309,0x309,0xd5d7030830b5575540016,0x3083080022,0x3555,0x3c9,0x3555,0x3557554000a,0x309,0x309,0xd5d675c5d67557554004a,0x3557554000a,0x1d35,0x349,0x1d35,0x3557554000a,0,0,0,0,0,0,0,0,0x1d71,0x1d71,0xdd735d1d703043040026,0x3557554000a,0x305,0x309,0x305,0x3557554000a,0x309,0x309,0xd5d675575575c5d64000e,0x3557554000a,0x319,0x319,0x1d65,0x3557554000a,0x309,0x309,0xd5d675c5d67557554008a,0x3557554000a,0x329,0x329,0x1d55,0x3557554000a,0x305,0x305,0x3555,0x3557554000a,0x3c5,0x3c5,0xd5d7030830b5575540016,0x3083080022,0x305,0x305,0x1d35,0x3557554000a,0x345,0x345,0xd5d3830830b557554001a,0x3557554000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x305,0x305,0x1d65,0x3557554000a,0x315,0x315,0xd5d675575575c5d64000e,0x3557554000a,0x305,0x305,0x1d55,0x3557554000a,0x325,0x325,0xd5d5830830b557554002a,0x3557554000a,0x1d65,0x1d65,0xd5d7030830b5575540016,0x3083080022,0x3555,0x35c5,0x3555,0x3557554000a,0,0xd5d675575575c5d64000e,0xd5d7030830b557554001a,0x3557554000a,0x1d35,0x1d65,0x1d35,0x3557554000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x35c5,0x35c5,0xd5d7030830b557554002a,0x3557554000a,0x1d55,0x1d65,0x1d55,0x3557554000a,0x1d55,0x1d55,0x3555,0x3557554000a,0x3575,0xdd703043043083080062,0x3575,0x3083080022,0,0xd5d7030830b557554002a,0xd5d7030830b517514001a,0x3557554000a,0x1d35,0x1d55,0x1d35,0x3557554000a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded13 : Excluded goal restricted 6 bank13 := by
  apply nodeExcluded (data := codes13) (known := [bank5, bank6]) different properGoals (by decide) (by decide)
  · intro ys hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl | rfl
    · exact excluded5
    · exact excluded6
  · decide +kernel

def bank14 : List (BitVec 64) := [0xffffffffffff0000, 0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
def codes14 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x309,0x309,0xdd675c5d643043040032,0x3083080012,0x349,0x349,0xdd70304304348348001a,0x3483480012,0,0,0,0,0,0,0,0,0x1d71,0x1d71,0xdd735d1d703043040016,0x35d1d700012,0x305,0x309,0x305,0x3083080012,0x309,0x309,0xdd643043075c5d640026,0x3083080012,0x319,0x319,0x1d65,0x3183180012,0x309,0x309,0xdd675c5d643043040062,0x3083080012,0x329,0x329,0x1d55,0x3283280012,0x309,0x309,0xd6db030830b5975940016,0x3083080012,0x349,0x349,0x3595,0x3483480012,0x309,0x309,0xd5d7030830b5575540016,0x3083080012,0x3555,0x389,0x3555,0x3883880012,0x305,0x305,0xdd70304304308308001a,0x3083080012,0x345,0x345,0xdd70344344308308001a,0x3083080012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x305,0x305,0x1d65,0x3083080012,0x315,0x315,0xdd643143175c5d640026,0x3083080012,0x305,0x305,0x1d55,0x3083080012,0x325,0x325,0xdd583243243083080032,0x3083080012,0x305,0x305,0x3595,0x3083080012,0x345,0x345,0xd6db030830b5975940016,0x3083080012,0x305,0x305,0x3555,0x3083080012,0x385,0x385,0xd5d7030830b5575540016,0x3083080012,0,0xdd643043075c5d640026,0xdd70304304308308001a,0x3083080012,0x1d65,0x1d65,0xdd70304304308308001a,0x3083080012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x35c5,0x35c5,0xdd703043043083080032,0x3083080012,0x1d55,0x1d65,0x1d55,0x3083080012,0x2da5,0x2da5,0xd6db030830b5975940016,0x3083080012,0x1d65,0x1d65,0x3595,0x3083080012,0x1d65,0x1d65,0xd5d7030830b5575540016,0x3083080012,0x3555,0x2da5,0x3555,0x3083080012,0,0xdd703043043083080032,0xdd70304304308308001a,0x3083080012,0x1d55,0x1d55,0xdd70304304308308001a,0x3083080012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x2d95,0x2d95,0x3595,0x3083080012,0x1d55,0x1d55,0x35b5,0x3083080012,0x1d55,0x1d55,0x3555,0x3083080012,0x3575,0x2d95,0x3575,0x3083080012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xd6db030830b5975940016,0xd5d7030830b5575540016,0x3083080012,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded14 : Excluded goal restricted 7 bank14 := by
  apply nodeExcluded (data := codes14) (known := [bank10, bank12, bank13]) different properGoals (by decide) (by decide)
  · intro ys hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl | rfl | rfl
    · exact excluded10
    · exact excluded12
    · exact excluded13
  · decide +kernel

def bank15 : List (BitVec 64) := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
def codes15 : Array Nat := #[0,0,0,0,0,0,0,0,0x1d71,0x1d71,0x3574dd5d703b4dd6db0374d0dd73556d37595d375d1d7030430400ce,0xd5d37575cd6db3556d37595d375d1d70018a,0x305,0x309,0x305,0xdd375b6e0dd7b595d34304304308308009a,0x309,0x309,0x3574d0ed3757590dd375b690dd67556d37595d343043075c5d6400d6,0xd5d343b4d0dd37556d37595d343043040192,0x319,0x319,0x1d65,0xdd375b6c0dd73595d34304304318318009a,0x309,0x309,0x3574dd5d643b4dd6da4374d0dd67556d37595d375c5d6430430400f2,0xd6da4374d0dd67595d375c5d6430430400b2,0x329,0x329,0x1d55,0xdd375b6c0dd73595d34304304328328009a,0x309,0x309,0x357590ed37574d0dd675b690dd37556d375c5d64304307595d3400b6,0xd5d643b4d0dd67556d375c5d643043040132,0x1d35,0x349,0x1d35,0xdd375b7c0dd73595d34304304348348009a,0x309,0x309,0x35b690dd37574d0dd6757590ed37595d375c5d64304307556d3400b6,0xd6da4374d0dd67595d375c5d6430430400b2,0x2d35,0x389,0x2d35,0xdd375b6c0ddf3595d34304304388388009a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x305,0x305,0x1d65,0xdd375b6c0dd73595d34304304308308009a,0x315,0x315,0x3574d0ed3757590dd375b690dd67556d37595d343143175c5d6400d6,0xdd375b6c0dd73595d34314314308308009a,0x305,0x305,0x1d55,0xdd375b6c0dd73595d34304304308308009a,0x325,0x325,0x3574d0ed3757560dd375b660dd5b556d37595d3432432430830800da,0xdd375b6c0dd73595d34324324308308009a,0x305,0x305,0x1d35,0xdd375b6c0dd73595d34304304308308009a,0x345,0x345,0,0,0x305,0x305,0x2d35,0xdd375b6c0dd73595d34304304308308009a,0x385,0x385,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x35c5,0x35c5,0x3574d0ed37575c0dd375b6c0dd73556d37595d3430430430830800da,0xdd375b6c0dd73595d34304304308308009a,0x1d55,0x1d65,0x1d55,0xdd375b6c0dd73595d34304304308308009a,0x2da5,0x2da5,0x3b4dd5d73574d0dd70374dd6db3556d3430430430830b595d34009e,0xed37575c0dd73556d34304304308308011a,0x1d35,0x1d65,0x1d35,0xdd375b6c0dd73595d34304304308308009a,0x1d65,0x1d65,0x374dd6db3574d0dd703b4dd5d73595d3430430430830b556d34009e,0xdd375b6c0dd73595d34304304308308009a,0x2d35,0x2da5,0x2d35,0xdd375b6c0dd73595d34304304308308009a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x2d95,0x2d95,0x3595,0xed37575c0dd73556d34304304308308011a,0x1d35,0x1d55,0x1d35,0xdd375b6c0dd735b5d34304304308308009a,0x1d55,0x1d55,0x3555,0xdd375b6c0dd73595d34304304308308009a,0x2d35,0x2d95,0x2d35,0xdd375b6c0dd73595d34304304308308009a,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x1d35,0x1d35,0x2d35,0,0x3555,0x3595,0x3555,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded15 : Excluded goal restricted 8 bank15 := by
  apply nodeExcluded (data := codes15) (known := [bank0, bank1, bank2, bank3, bank8, bank14]) different properGoals (by decide) (by decide)
  · intro ys hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
    · exact excluded0
    · exact excluded1
    · exact excluded2
    · exact excluded3
    · exact excluded8
    · exact excluded14
  · decide +kernel

def pins : List Nat := [194, 193, 1881, 1877, 1869, 2893]
theorem pinOK : raw.all (fun w => singleOK raw w goal (pins.getD (raw.idxOf w) 0)) = true := by decide +kernel

end PEqualNP.Outside.L_meta_98179

open PEqualNP.Outside.L_meta_98179 PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem PEqualNP.Outside.L_meta_98179 : ¬ (∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (o : ℕ), PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 8 ∧ (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit 12153148899355822216 (Finset.univ.sum fun j : Fin 6 => if x j = true then 2 ^ j.val else 0)) ∧ o < 6 + C.size ∧ (∃ S : Set ℕ, o ∈ S ∧ ∀ w ∈ S, (w < 6 → w ≠ 3) ∧ (6 ≤ w → ∀ g ∈ C.gates[w - 6]?, ∀ i ∈ g.inputs, i < w → i ∈ S)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD o false = Nat.testBit 12153148899355822216 (Finset.univ.sum fun j : Fin 6 => if x j = true ∧ j.val ≠ 3 then 2 ^ j.val else 0))) := by
  rintro ⟨C,o,legal,budget,works,_,_,rest⟩
  let final := C.gates.foldl hcsStep raw
  have fan : ∀ t ∈ C.gates, t.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ t.inputs.length ≤ 2 := by
    intro t ht
    obtain ⟨hop,sz⟩ := legal t ht
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hop ⊢
    exact ⟨hop.imp_right Or.inl,sz⟩
  let input (i : Fin 64) (j : Fin 6) := i.val.testBit j.val
  have eqraw : ∀ i : Fin 64, raw.map (fun w => w.getLsbD i.val) = List.ofFn (input i) := by decide +kernel
  have bits (i : Fin 64) : final.map (fun w => w.getLsbD i.val) = C.wires (List.ofFn (input i)) := by
    change (C.gates.foldl hcsStep raw).map _ = _
    rw [hcsFoldBits raw i C.gates fan,eqraw]
    rfl
  have gt : ∀ i : Fin 64, goal.getLsbD i.val = Nat.testBit 0xa8a8a888a8888888 (Finset.univ.sum fun j : Fin 6 => if input i j = true then 2 ^ j.val else 0) := by decide +kernel
  have rt : ∀ i : Fin 64, restricted.getLsbD i.val = Nat.testBit 0xa8a8a888a8888888 (Finset.univ.sum fun j : Fin 6 => if input i j = true ∧ j.val ≠ 3 then 2 ^ j.val else 0) := by decide +kernel
  have eqg : final.getD C.output 0 = goal := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [hcsGetDBit,bits ⟨i,hi⟩,gt ⟨i,hi⟩]
    exact works (input ⟨i,hi⟩)
  have eqh : final.getD o 0 = restricted := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [hcsGetDBit,bits ⟨i,hi⟩,rt ⟨i,hi⟩]
    exact rest (input ⟨i,hi⟩)
  have member (w : BitVec 64) (j : Nat) (nz : w ≠ 0) (eq : final.getD j 0 = w) : w ∈ final := by
    have h := getMem final j
    rwa [eq,or_iff_right nz] at h
  have present : ∀ v ∈ ({goal,restricted} : Finset _), v ∈ final := by
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rintro v (rfl|rfl)
    · exact member _ _ (by decide) eqg
    · exact member _ _ (by decide) eqh
  obtain ⟨k,S,hk,plan,sub⟩ := extract _ properGoals raw C.gates legal present
  have start : S = raw.toFinset := by
    ext w
    constructor
    · exact fun hw => List.mem_toFinset.mpr (sub w hw)
    · intro hw
      obtain ⟨i,j,up,only⟩ := singleSound (List.all_eq_true.mp pinOK w (List.mem_toFinset.mp hw))
      obtain ⟨v,hv,changes⟩ := backwardRise plan (show ∃ x ∈ ({goal,restricted} : Finset _), rise x i j from ⟨goal,by simp,up⟩)
      simpa [only v (List.mem_toFinset.mpr (sub v hv)) changes] using hv
  exact excluded15 k (hk.trans budget) (start ▸ plan)
