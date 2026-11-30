import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_111906__k12_aux

def unpack (packed width index : Nat) : Nat :=
  (packed >>> (width * index)) &&& ((1 <<< width) - 1)

def decodeNode (parentWidth width packed index : Nat) : Nat × Nat :=
  let entry := unpack packed width index
  (entry &&& ((1 <<< parentWidth) - 1), entry >>> parentWidth)

def treeBlock (start count : Nat) (check : Nat → Bool) : Bool :=
  (Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun _ next i => check i && next (i + 1)) count) start

theorem treeBlock_at {start count i : Nat} {check : Nat → Bool}
    (h : treeBlock start count check = true) (lo : start ≤ i) (hi : i < start + count) :
    check i = true := by
  induction count generalizing start with
  | zero => omega
  | succ count ih =>
    change (check start && treeBlock (start + 1) count check) = true at h
    rcases Bool.and_eq_true_iff.mp h with ⟨here, rest⟩
    by_cases eq : i = start
    · simpa [eq] using here
    · exact ih rest (by omega) (by omega)

theorem treeBlock_merge {start left right : Nat} {check : Nat → Bool}
    (a : treeBlock start left check = true)
    (b : treeBlock (start + left) right check = true) :
    treeBlock start (left + right) check = true := by
  induction left generalizing start with
  | zero => simpa using b
  | succ left ih =>
    rw [Nat.succ_add]
    change (check start && treeBlock (start + 1) (left + right) check) = true
    change (check start && treeBlock (start + 1) left check) = true at a
    rcases Bool.and_eq_true_iff.mp a with ⟨here, rest⟩
    exact Bool.and_eq_true_iff.mpr ⟨here, ih rest (by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using b)⟩

def rootWords (base : List Nat) (token : Nat) : List Nat :=
  List.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun word _ next bits =>
      let tail := next (bits >>> 1)
      if bits &&& 1 == 0 then tail else word :: tail) base token

def rootState (base : List Nat) (fuel token : Nat) : (Nat × List Nat × List (Nat × Nat × Nat)) :=
  (fuel, rootWords base token, [])

def insertWord (w : Nat) (ws : List Nat) : List Nat :=
  List.rec [w] (fun a tail next => if w ≤ a then w :: a :: tail else a :: next) ws

def childState (mask token : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  let (fuel, ws, history) := state
  let keep := token % 4
  let op := (token / 4) % 3
  let a := token / (4 * 3 * 64)
  let b := (token / (4 * 3)) % 64
  if fuel == 0 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b) then none
  else
    let x := ws.getD a 0
    let y := ws.getD b 0
    let w := if op == 0 then x &&& y else if op == 1 then x ||| y else mask ^^^ x
    if w == 0 || w == mask || ws.contains w then none
    else
      let rest := if keep.testBit 0 then ws else ws.erase x
      let rest := if op == 2 || keep.testBit 1 then rest else rest.erase y
      some (fuel - 1, insertWord w rest, (w, x, y) :: history)

def gateToken (a b op keep : Nat) : Nat := ((a * 64 + b) * 3 + op) * 4 + keep

def stockWord (mask : Nat) (stock : List Nat) (needed : List Nat) (word : Nat) : List Nat :=
  let v := word &&& mask
  if v == 0 || v == mask || stock.contains v || needed.contains v then needed
  else v :: needed

def recipeStart (mask : Nat) (stock words : List Nat) : List Nat :=
  (List.rec (motive := fun _ => List Nat → List Nat) id
    (fun word _ next seen => next (stockWord mask stock seen word)) words) []

def recipeClosure (mask : Nat) (stock : List Nat) (history : List (Nat × Nat × Nat))
    (start : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) id
    (fun (out, a, b) _ next seen =>
      next (if seen.contains (out &&& mask) then stockWord mask stock (stockWord mask stock seen a) b else seen))
    history start

def recipeNeeded (mask : Nat) (stock words : List Nat) (history : List (Nat × Nat × Nat)) :
    List Nat :=
  recipeClosure mask stock history (recipeStart mask stock words)

def maskFlat (mask word : Nat) : Bool :=
  let v := word &&& mask
  v == 0 || v == mask

def flatCount (mask : Nat) (words : List Nat) : Nat :=
  List.rec 0 (fun word _ count => if maskFlat mask word then count + 1 else count) words

def availableB (mask : Nat) (bank : List Nat) (w : Nat) : Bool :=
  w == 0 || w == mask || bank.contains w

def recipeGate (mask : Nat) (bank : List Nat) (w a b : Nat) : Bool :=
  availableB mask bank a &&
    ((w == mask ^^^ a) || (availableB mask bank b && (w == a &&& b || w == a ||| b)))

def replayRecipes (mask : Nat) (needed : List Nat) (recipes : List (Nat × Nat × Nat))
    (bank : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun _ => [])
    (fun (w, a, b) _ next bank =>
      let v := w &&& mask
      if needed.contains v && !availableB mask bank v &&
          recipeGate mask bank v (a &&& mask) (b &&& mask) then
        v :: next (v :: bank)
      else next bank) recipes bank

def boundCloses (target : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (bound : (Nat × List Nat × Nat × Nat)) : Bool :=
  let (mask, stock, lower, goal) := bound
  let (fuel, ws, history) := state
  (target &&& mask) == goal && goal != 0 && goal != mask &&
    (let remaining := fuel - flatCount mask ws
     if remaining < lower then
       let start := recipeStart mask stock ws
       if start.length + remaining < lower then
         let needed := recipeClosure mask stock history start
         if needed.length + remaining < lower then
           let replay := replayRecipes mask needed history.reverse stock
           (replay.length + remaining < lower) &&
             ws.all (fun w => availableB mask (replay ++ stock) (w &&& mask))
         else false
       else false
     else false)

def knownCloses (target : Nat) (bounds : List (Nat × List Nat × Nat × Nat)) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  List.rec false (fun bound _ later => boundCloses target state bound || later) bounds

def AvailableWord (mask : Nat) (bank : List Nat) (word : Nat) : Prop :=
  word = 0 ∨ word = mask ∨ word ∈ bank

def GateWord (mask : Nat) (bank : List Nat) (out : Nat) : Prop :=
  (∃ a, AvailableWord mask bank a ∧ out = mask ^^^ a) ∨
  (∃ a b, AvailableWord mask bank a ∧ AvailableWord mask bank b ∧
    (out = a &&& b ∨ out = a ||| b))

def WordBuilds (mask : Nat) (roots : List Nat) : List Nat → Prop
  | [] => True
  | w :: ws => GateWord mask roots w ∧ WordBuilds mask (w :: roots) ws

def Lower (mask : Nat) (roots : List Nat) (target : Nat) (minimum : Nat) : Prop :=
  ∀ values, WordBuilds mask roots values →
    AvailableWord mask (values ++ roots) target → minimum ≤ values.length

def Known (bounds : List (Nat × List Nat × Nat × Nat)) : Prop :=
  ∀ bound ∈ bounds, Lower bound.1 bound.2.1 bound.2.2.2 bound.2.2.1

theorem restrictWord (mask : Nat) (word : Nat) : word &&& mask &&& mask = word &&& mask := by
  simp

theorem projectGate {mask cut : Nat} (submask : mask &&& cut = cut)
    {roots : List Nat} {out : Nat} (gate : GateWord mask roots out) :
    GateWord cut (roots.map (· &&& cut)) (out &&& cut) := by
  have av {word : Nat} (ha : AvailableWord mask roots word) :
      AvailableWord cut (roots.map (· &&& cut)) (word &&& cut) := by
    rcases ha with rfl | rfl | hm
    · exact Or.inl (by simp)
    · exact Or.inr (Or.inl submask)
    · exact Or.inr (Or.inr (List.mem_map_of_mem hm))
  rcases gate with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, eq | eq⟩
  · refine Or.inl ⟨a &&& cut, av ha, ?_⟩
    apply Nat.eq_of_testBit_eq
    intro i
    have cutAt := congrArg (fun n : Nat => n.testBit i) submask
    simp only [Nat.testBit_and, Nat.testBit_xor] at cutAt ⊢
    cases h : cut.testBit i
    · simp
    · simp [h] at cutAt
      simp [cutAt]
  · subst out
    refine Or.inr ⟨a &&& cut, b &&& cut, av ha, av hb, Or.inl ?_⟩
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and]
    cases cut.testBit i <;> simp
  · subst out
    refine Or.inr ⟨a &&& cut, b &&& cut, av ha, av hb, Or.inr ?_⟩
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_or]
    cases cut.testBit i <;> simp

theorem availableWeaken {mask : Nat} {small big : List Nat} {w : Nat}
    (sub : ∀ x ∈ small, AvailableWord mask big x)
    (av : AvailableWord mask small w) : AvailableWord mask big w := by
  rcases av with rfl | rfl | h
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact sub w h

theorem gateWeaken {mask : Nat} {small big : List Nat} {out : Nat}
    (sub : ∀ x ∈ small, AvailableWord mask big x)
    (gate : GateWord mask small out) : GateWord mask big out := by
  rcases gate with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, eq⟩
  · exact Or.inl ⟨a, availableWeaken sub ha, rfl⟩
  · exact Or.inr ⟨a, b, availableWeaken sub ha, availableWeaken sub hb, eq⟩

theorem extendKnown {bound : (Nat × List Nat × Nat × Nat)} {bounds : List (Nat × List Nat × Nat × Nat)}
    (old : Known bounds)
    (new : Lower bound.1 bound.2.1 bound.2.2.2 bound.2.2.1) :
    Known (bound :: bounds) := by
  intro x h
  rcases List.mem_cons.mp h with rfl | h
  · exact new
  · exact old _ h

def AgreesAt (i j : Nat) (word : Nat) : Prop :=
  word.testBit i = word.testBit j

theorem buildsMap {m n : Nat} (f : Nat → Nat)
    (zero : f 0 = 0) (ones : f m = n)
    (invert : ∀ a, f (m ^^^ a) = n ^^^ f a)
    (meet : ∀ a b, f (a &&& b) = f a &&& f b)
    (join : ∀ a b, f (a ||| b) = f a ||| f b)
    {roots : List Nat} {bank : List Nat}
    (supply : ∀ v ∈ roots, AvailableWord n bank (f v))
    {values : List Nat} (h : WordBuilds m roots values) :
    WordBuilds n bank (values.map f) := by
  have av {bank roots : List Nat} {v : Nat}
      (src : ∀ v ∈ roots, AvailableWord n bank (f v))
      (h : AvailableWord m roots v) : AvailableWord n bank (f v) := by
    rcases h with rfl | rfl | hv
    · exact Or.inl zero
    · exact Or.inr (Or.inl ones)
    · exact src _ hv
  induction values generalizing roots bank with
  | nil => trivial
  | cons v vs ih =>
    refine ⟨?_, ih ?_ h.2⟩
    · rcases h.1 with ⟨a, ha, eq⟩ | ⟨a, b, ha, hb, eq | eq⟩
      · exact Or.inl ⟨f a, av supply ha, eq ▸ invert a⟩
      · exact Or.inr ⟨f a, f b, av supply ha, av supply hb, Or.inl (eq ▸ meet a b)⟩
      · exact Or.inr ⟨f a, f b, av supply ha, av supply hb, Or.inr (eq ▸ join a b)⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact Or.inr (Or.inr List.mem_cons_self)
      · exact availableWeaken (fun x hx => Or.inr (Or.inr (List.mem_cons_of_mem _ hx))) (supply _ hw)

theorem lowerMap {m n : Nat} (f : Nat → Nat)
    (zero : f 0 = 0) (ones : f m = n)
    (invert : ∀ a, f (m ^^^ a) = n ^^^ f a)
    (meet : ∀ a b, f (a &&& b) = f a &&& f b)
    (join : ∀ a b, f (a ||| b) = f a ||| f b)
    {roots bank : List Nat} {goal : Nat} {minimum : Nat}
    (supply : ∀ v ∈ roots, AvailableWord n bank (f v))
    (bound : Lower n bank (f goal) minimum) :
    Lower m roots goal minimum := by
  intro values build hit
  suffices AvailableWord n (values.map f ++ bank) (f goal) by
    simpa using bound (values.map f) (buildsMap f zero ones invert meet join supply build) this
  rcases hit with rfl | rfl | mem
  · exact Or.inl zero
  · exact Or.inr (Or.inl ones)
  · rcases List.mem_append.mp mem with hv | hr
    · exact Or.inr (Or.inr (List.mem_append_left _ (List.mem_map_of_mem hv)))
    · exact availableWeaken (fun w hw => Or.inr (Or.inr (List.mem_append_right _ hw))) (supply _ hr)

theorem buildsWeaken {mask : Nat} {small big values : List Nat}
    (supply : ∀ w ∈ small, AvailableWord mask big w) (build : WordBuilds mask small values) :
    WordBuilds mask big values := by
  induction values generalizing small big with
  | nil => trivial
  | cons v vs ih =>
    refine ⟨gateWeaken supply build.1, ih ?_ build.2⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact Or.inr (Or.inr List.mem_cons_self)
    · exact availableWeaken (fun x hx => Or.inr (Or.inr (List.mem_cons_of_mem _ hx))) (supply _ hw)

def properWord (mask word : Nat) : Prop := word ≠ 0 ∧ word ≠ mask

def binWord (isOr : Bool) (a b : Nat) : Nat :=
  if isOr then a ||| b else a &&& b

theorem binWord_comm (d : Bool) (a b : Nat) : binWord d a b = binWord d b a := by
  cases d <;> simp [binWord, Nat.land_comm, Nat.lor_comm]

variable {mask : Nat} {target : Nat}

def LiveWord (mask : Nat) (target : Nat) : Nat → Nat → Finset (Nat) → Prop
  | 0,t,S => t=0 ∧ S={target} ∧ properWord mask target
  | k+1,t,S =>
    (∃ (u : Nat) (U : Finset (Nat)) (a : Nat), t=u+1 ∧ S=insert a U ∧ properWord mask a ∧
      (mask ^^^ a) ∉ insert a U ∧ LiveWord mask target k u (insert ((mask ^^^ a)) U)) ∨
    (∃ (U : Finset (Nat)) (a b : Nat) (d : Bool), S=insert a (insert b U) ∧ properWord mask a ∧ properWord mask b ∧ a ≠ b ∧
      binWord d a b ∉ insert a (insert b U) ∧ LiveWord mask target k t (insert (binWord d a b) U))
theorem LiveWord.stop {target : Nat} (hp : properWord mask target) : LiveWord mask target 0 0 {target} := ⟨rfl,rfl,hp⟩
theorem LiveWord.unary {target : Nat} {k t : Nat} {U : Finset (Nat)} {a : Nat} (ha : properWord mask a)
    (hfresh : (mask ^^^ a) ∉ insert a U) (tail : LiveWord mask target k t (insert ((mask ^^^ a)) U)) :
    LiveWord mask target (k+1) (t+1) (insert a U) :=
  Or.inl ⟨t,U,a,rfl,rfl,ha,hfresh,tail⟩
theorem LiveWord.binary {target : Nat} {k t : Nat} {U : Finset (Nat)} {a b : Nat} {d : Bool}
    (ha : properWord mask a) (hb : properWord mask b) (hab : a ≠ b)
    (hfresh : binWord d a b ∉ insert a (insert b U)) (tail : LiveWord mask target k t (insert (binWord d a b) U)) :
    LiveWord mask target (k+1) t (insert a (insert b U)) :=
  Or.inr ⟨U,a,b,d,rfl,ha,hb,hab,hfresh,tail⟩
theorem LiveWord.ind {target : Nat} {motive : ∀ (k t : Nat) (S : Finset (Nat)), LiveWord mask target k t S → Prop}
    (stop : ∀ (hp : properWord mask target), motive 0 0 {target} (LiveWord.stop hp))
    (unary : ∀ {k t : Nat} {U : Finset (Nat)} {a : Nat} (ha : properWord mask a)
      (hfresh : (mask ^^^ a) ∉ insert a U) (tail : LiveWord mask target k t (insert ((mask ^^^ a)) U)),
      motive k t (insert ((mask ^^^ a)) U) tail → motive (k+1) (t+1) (insert a U) (LiveWord.unary ha hfresh tail))
    (binary : ∀ {k t : Nat} {U : Finset (Nat)} {a b : Nat} {d : Bool}
      (ha : properWord mask a) (hb : properWord mask b) (hab : a ≠ b)
      (hfresh : binWord d a b ∉ insert a (insert b U)) (tail : LiveWord mask target k t (insert (binWord d a b) U)),
      motive k t (insert (binWord d a b) U) tail →
      motive (k+1) t (insert a (insert b U)) (LiveWord.binary ha hb hab hfresh tail))
    {k t : Nat} {S : Finset (Nat)} (h : LiveWord mask target k t S) : motive k t S h := by
  induction k generalizing t S with
  | zero =>
    obtain ⟨rfl,rfl,hp⟩ := h
    exact stop hp
  | succ k ih =>
    rcases h with ⟨u,U,a,rfl,rfl,ha,hf,tail⟩ | ⟨U,a,b,d,rfl,ha,hb,hab,hf,tail⟩
    · exact unary ha hf tail (ih tail)
    · exact binary ha hb hab hf tail (ih tail)

theorem liveWordProper {k t S} (h : LiveWord mask target k t S) : ∀ a ∈ S, properWord mask a := by
  induction h using LiveWord.ind with
  | stop hp => simpa using hp
  | unary ha hf _ ih => simpa using And.intro ha (fun a h => ih a (Finset.mem_insert_of_mem h))
  | binary ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩

theorem liveWordSize {k t S} (h : LiveWord mask target k t S) : t ≤ k ∧ S.card+t ≤ k+1 := by
  induction h using LiveWord.ind with
  | stop hp => simp
  | @unary k t U a ha hf _ ih =>
    have hu : (mask ^^^ a) ∉ U := fun hm => hf (Finset.mem_insert_of_mem hm)
    rw [Finset.card_insert_of_notMem hu] at ih
    have hc := Finset.card_insert_le a U
    exact ⟨by omega,by omega⟩
  | @binary k t U a b d ha hb hab hf _ ih =>
    have hu : binWord d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    exact ⟨by omega,by omega⟩

def wordRep (mask : Nat) (ws : List Nat) (w : Nat) : Prop :=
  w ∈ ws ∨ ¬properWord mask w

def wordWitness (mask : Nat) (ws : List Nat) (w : Nat) : Prop :=
  (∃ a ∈ ws, properWord mask a ∧ w = mask ^^^ a) ∨
  ∃ d a b, a ∈ ws ∧ b ∈ ws ∧ properWord mask a ∧ properWord mask b ∧
    a ≠ b ∧ w = binWord d a b

theorem pullWord {w : List (Nat)} {z : Nat} {k t S} (h : LiveWord mask target k t S)
    (hz : wordRep mask w z ∨ wordWitness mask w z) (sub : ∀ a ∈ S, a ∈ w++[z]) :
    ∃ k' t' S', k' ≤ k+1 ∧ LiveWord mask target k' t' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k,t,S,by omega,h,?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := liveWordProper h z hm
      rcases hz with hr | (⟨a,ha,hp',eq⟩ | ⟨d,a,b,ha,hb,pa,pb,hab,eq⟩)
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase ((mask ^^^ a))
        have ht : LiveWord mask target k t (insert ((mask ^^^ a)) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : (mask ^^^ a) ∉ insert a U := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          · exact hw (hu _ u)
        exact ⟨_,_,_,Nat.le_refl _,LiveWord.unary hp' hf ht,by simpa using And.intro ha hu⟩
      · subst z
        let U := S.erase (binWord d a b)
        have ht : LiveWord mask target k t (insert (binWord d a b) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : binWord d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,_,Nat.le_refl _,LiveWord.binary pa pb hab hf ht,by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k,t,S,by omega,h,?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha



def Masked (mask word : Nat) : Prop := word &&& mask = word

theorem maskedAvailable {bank : List Nat} {word : Nat}
    (all : ∀ w ∈ bank, Masked mask w) (aw : AvailableWord mask bank word) :
    Masked mask word := by
  rcases aw with rfl | rfl | hw
  · simp [Masked]
  · simp [Masked]
  · exact all _ hw

theorem maskedGate {bank : List Nat} {out : Nat}
    (all : ∀ w ∈ bank, Masked mask w) (g : GateWord mask bank out) :
    Masked mask out := by
  rcases g with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, ea | ea⟩
  · have h := projectGate (mask := mask) (cut := mask) (by simp)
      (roots := bank) (out := mask ^^^ a) (Or.inl ⟨a, ha, rfl⟩)
    have ma := maskedAvailable all ha
    unfold Masked at ma ⊢
    apply Nat.eq_of_testBit_eq
    intro i
    have bit := congrArg (fun n : Nat => n.testBit i) ma
    simp only [Nat.testBit_and, Nat.testBit_xor] at bit ⊢
    cases hm : mask.testBit i <;> simp_all
  · subst out
    have ma := maskedAvailable all ha
    have mb := maskedAvailable all hb
    simp only [Masked] at ma mb ⊢
    rw [Nat.land_assoc, mb]
  · subst out
    have ma := maskedAvailable all ha
    have mb := maskedAvailable all hb
    unfold Masked at ma mb ⊢
    apply Nat.eq_of_testBit_eq
    intro i
    have bitA := congrArg (fun n : Nat => n.testBit i) ma
    have bitB := congrArg (fun n : Nat => n.testBit i) mb
    simp only [Nat.testBit_and, Nat.testBit_or] at bitA bitB ⊢
    cases hm : mask.testBit i <;> simp_all

def binaryWitness (mask : Nat) (bank : List Nat) (out : Nat) : Prop :=
  ∃ d a b, a ∈ bank ∧ b ∈ bank ∧ properWord mask a ∧ properWord mask b ∧
    a ≠ b ∧ out = binWord d a b

theorem classifyBinary {bank : List Nat}
    (all : ∀ w ∈ bank, Masked mask w) (d : Bool) {a b : Nat}
    (ha : AvailableWord mask bank a) (hb : AvailableWord mask bank b) :
    wordRep mask bank (binWord d a b) ∨ binaryWitness mask bank (binWord d a b) := by
  have c0 : wordRep mask bank 0 := Or.inr fun h => h.1 rfl
  have cm : wordRep mask bank mask := Or.inr fun h => h.2 rfl
  have classify {w : Nat} (hw : AvailableWord mask bank w) :
      w = 0 ∨ w = mask ∨ w ∈ bank ∧ properWord mask w := by
    by_cases zh : w = 0
    · exact Or.inl zh
    by_cases mh : w = mask
    · exact Or.inr (Or.inl mh)
    exact Or.inr (Or.inr ⟨(hw.resolve_left zh).resolve_left mh, zh, mh⟩)
  have ma : a &&& mask = a := maskedAvailable all ha
  have mb : b &&& mask = b := maskedAvailable all hb
  have absorbA : a ||| mask = mask := by
    apply Nat.eq_of_testBit_eq
    intro i
    have h := congrArg (fun n : Nat => n.testBit i) ma
    simp only [Nat.testBit_and, Nat.testBit_or] at h ⊢
    cases hm : mask.testBit i <;> simp_all
  have absorbB : b ||| mask = mask := by
    apply Nat.eq_of_testBit_eq
    intro i
    have h := congrArg (fun n : Nat => n.testBit i) mb
    simp only [Nat.testBit_and, Nat.testBit_or] at h ⊢
    cases hm : mask.testBit i <;> simp_all
  rcases classify ha with rfl | hma | ⟨ha', pa⟩
  · rw [binWord_comm]
    cases d
    · exact Or.inl (by simpa [binWord] using c0)
    · rcases hb with hz | hm | hv
      · exact Or.inl (by simpa [binWord, hz] using c0)
      · exact Or.inl (by simpa [binWord, hm] using cm)
      · exact Or.inl (by simpa [binWord, wordRep] using
          (Or.inl hv : wordRep mask bank b))
  · rw [hma, binWord_comm]
    cases d
    · rcases hb with hz | hm | hv
      · exact Or.inl (by simpa [binWord, hz] using c0)
      · exact Or.inl (by simpa [binWord, hm] using cm)
      · exact Or.inl (by simpa [binWord, mb, wordRep] using
          (Or.inl hv : wordRep mask bank b))
    · exact Or.inl (by simpa [binWord, absorbB] using cm)
  rcases classify hb with rfl | hmb | ⟨hb', pb⟩
  · cases d
    · exact Or.inl (by simpa [binWord] using c0)
    · exact Or.inl (by simpa [binWord, wordRep] using
        (Or.inl ha' : wordRep mask bank a))
  · rw [hmb]
    cases d
    · exact Or.inl (by simpa [binWord, ma, wordRep] using
        (Or.inl ha' : wordRep mask bank a))
    · exact Or.inl (by simpa [binWord, absorbA] using cm)
  by_cases eq : a = b
  · subst b
    cases d <;> exact Or.inl (by simpa [binWord, wordRep] using
      (Or.inl ha' : wordRep mask bank a))
  exact Or.inr ⟨d, a, b, ha', hb', pa, pb, eq, rfl⟩

theorem classifyWord {bank : List Nat} {out : Nat}
    (all : ∀ w ∈ bank, Masked mask w) (gate : GateWord mask bank out) :
    wordRep mask bank out ∨ wordWitness mask bank out := by
  have c0 : wordRep mask bank 0 := Or.inr fun h => h.1 rfl
  have cm : wordRep mask bank mask := Or.inr fun h => h.2 rfl
  have classify {w : Nat} (hw : AvailableWord mask bank w) :
      w = 0 ∨ w = mask ∨ w ∈ bank ∧ properWord mask w := by
    by_cases zh : w = 0
    · exact Or.inl zh
    by_cases mh : w = mask
    · exact Or.inr (Or.inl mh)
    exact Or.inr (Or.inr ⟨(hw.resolve_left zh).resolve_left mh, zh, mh⟩)
  rcases gate with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, h | h⟩
  · rcases classify ha with rfl | hma | ⟨hm, hp⟩
    · exact Or.inl (by simpa using cm)
    · exact Or.inl (by simpa [hma] using c0)
    · exact Or.inr (Or.inl ⟨a, hm, hp, rfl⟩)
  · subst out; exact (classifyBinary all false ha hb).imp id Or.inr
  · subst out; exact (classifyBinary all true ha hb).imp id Or.inr

theorem extractWordLive {roots values : List Nat}
    (all : ∀ w ∈ roots, Masked mask w) (builds : WordBuilds mask roots values)
    (hit : AvailableWord mask (values ++ roots) target) (p : properWord mask target) :
    ∃ k t S, k ≤ values.length ∧ LiveWord mask target k t S ∧ ∀ w ∈ S, w ∈ roots := by
  have hm := (hit.resolve_left p.1).resolve_left p.2
  induction values generalizing roots with
  | nil =>
    exact ⟨0, 0, {target}, Nat.zero_le _, LiveWord.stop p, by simpa using hm⟩
  | cons w ws ih =>
    have next : ∀ v ∈ w :: roots, Masked mask v := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact maskedGate all builds.1
      · exact all _ hv
    have ht : AvailableWord mask (ws ++ w :: roots) target := by
      exact Or.inr (Or.inr (by simpa [List.mem_append, List.mem_cons, or_assoc, or_left_comm] using hm))
    obtain ⟨k, t, S, hk, live, sub⟩ :=
      ih next builds.2 ht ((ht.resolve_left p.1).resolve_left p.2)
    have available : ∀ v ∈ S, v ∈ roots ++ [w] := by
      intro v h
      simpa [or_comm] using sub v h
    obtain ⟨k', t', S', hk', hl, hsub⟩ := pullWord live (classifyWord all builds.1) available
    exact ⟨k', t', S', by simp only [List.length_cons]; omega, hl, hsub⟩

theorem insertWordMem {x w : Nat} {ws : List Nat} :
    x ∈ insertWord w ws ↔ x = w ∨ x ∈ ws := by
  induction ws with
  | nil => simp [insertWord]
  | cons a tail ih =>
    change x ∈ (if w ≤ a then w :: a :: tail else a :: insertWord w tail) ↔ _
    split <;> simp [ih, or_assoc, or_left_comm]

theorem insertWordNodup {w : Nat} {ws : List Nat} (nd : ws.Nodup) (fresh : w ∉ ws) :
    (insertWord w ws).Nodup := by
  induction ws with
  | nil => simp [insertWord]
  | cons a tail ih =>
    change (if w ≤ a then w :: a :: tail else a :: insertWord w tail).Nodup
    split
    · exact List.nodup_cons.mpr ⟨fresh, nd⟩
    have hn := List.nodup_cons.mp nd
    have hnot : w ≠ a ∧ w ∉ tail := by simpa using fresh
    exact List.nodup_cons.mpr ⟨by simp [insertWordMem, hnot.1.symm, hn.1], ih hn.2 hnot.2⟩

theorem insertWordSet (w : Nat) (ws : List Nat) :
    (insertWord w ws).toFinset = insert w ws.toFinset := by
  ext x
  simp [insertWordMem]

theorem eraseWordSet {ws : List Nat} (nd : ws.Nodup) (w : Nat) :
    (ws.erase w).toFinset = ws.toFinset.erase w := by
  ext x
  simp [nd.mem_erase_iff, and_comm]

theorem gateTokenFields {a b op keep : Nat} (hb : b < 64) (ho : op < 3) (hk : keep < 4) :
    gateToken a b op keep % 4 = keep ∧
    gateToken a b op keep / 4 % 3 = op ∧
    gateToken a b op keep / (4 * 3 * 64) = a ∧
    gateToken a b op keep / (4 * 3) % 64 = b := by
  unfold gateToken
  omega

def keepWord (save : Bool) (w : Nat) (ws : List Nat) : List Nat :=
  if save then ws else ws.erase w

theorem keepNodup {ws : List Nat} (nd : ws.Nodup) (save : Bool) (w : Nat) :
    (keepWord save w ws).Nodup := by
  cases save
  · exact nd.erase _
  · exact nd

theorem keepSubset (save : Bool) (w : Nat) (ws : List Nat) :
    ∀ v ∈ keepWord save w ws, v ∈ ws := by
  cases save
  · exact fun _ h => List.mem_of_mem_erase h
  · exact fun _ h => h

theorem keepSet {ws : List Nat} (nd : ws.Nodup) {w : Nat} {U : Finset Nat}
    (eq : ws.toFinset = insert w U) :
    (keepWord (decide (w ∈ U)) w ws).toFinset = U := by
  by_cases hw : w ∈ U
  · simp [keepWord, hw, eq, Finset.insert_eq_of_mem hw]
  · simp [keepWord, hw, eraseWordSet nd, eq]

theorem keepPairSet {ws : List Nat} (nd : ws.Nodup) {a b : Nat} {U : Finset Nat}
    (ab : a ≠ b) (eq : ws.toFinset = insert a (insert b U)) :
    (keepWord (decide (b ∈ U)) b (keepWord (decide (a ∈ U)) a ws)).toFinset = U := by
  have x : decide (a ∈ insert b U) = decide (a ∈ U) := by simp [ab]
  have h := keepSet nd eq
  rw [x] at h
  exact keepSet (keepNodup nd _ _) h

theorem getWord {ws : List Nat} {x : Nat} (h : x ∈ ws) :
    ws.getD (ws.idxOf x) 0 = x := by
  have inb := List.idxOf_lt_length_iff.mpr h
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inb] using
    List.getElem_idxOf inb

theorem unaryChild {mask fuel a : Nat} {ws : List Nat}
    {history : List (Nat × Nat × Nat)} {x : Nat} {keep : Nat}
    (ha : a < ws.length) (ha64 : a < 64) (hf : fuel ≠ 0) (hk : keep < 2)
    (hx : ws.getD a 0 = x) (p : properWord mask (mask ^^^ x)) (fresh : mask ^^^ x ∉ ws) :
    childState mask (gateToken a a 2 keep) (fuel, ws, history) =
      some (fuel - 1, insertWord (mask ^^^ x) (keepWord (keep.testBit 0) x ws),
        (mask ^^^ x, x, x) :: history) := by
  obtain ⟨ke, op, aa, bb⟩ := gateTokenFields (a := a) ha64 (by decide : 2 < 3) (by omega : keep < 4)
  simp only [childState, ke, op, aa, bb, hx]
  simp [hf, Nat.not_le_of_lt ha, Nat.not_le_of_lt hk, p.1, p.2, fresh, keepWord]

theorem binaryChild {mask fuel a b : Nat} {ws : List Nat}
    {history : List (Nat × Nat × Nat)} {x y : Nat} {keep : Nat}
    (d : Bool) (hab : a < b) (hb : b < ws.length) (hb64 : b < 64)
    (hf : fuel ≠ 0) (hk : keep < 4)
    (hx : ws.getD a 0 = x) (hy : ws.getD b 0 = y)
    (p : properWord mask (binWord d x y)) (fresh : binWord d x y ∉ ws) :
    childState mask (gateToken a b (if d then 1 else 0) keep) (fuel, ws, history) =
      some (fuel - 1, insertWord (binWord d x y)
        (keepWord (keep.testBit 1) y (keepWord (keep.testBit 0) x ws)),
        (binWord d x y, x, y) :: history) := by
  have oh : (if d then 1 else 0) < 3 := by cases d <;> decide
  obtain ⟨ke, op, aa, bb⟩ := gateTokenFields (a := a) hb64 oh hk
  simp only [childState, ke, op, aa, bb, hx, hy]
  cases d <;>
    simp_all [Nat.not_le_of_lt hab, Nat.not_le_of_lt hb, keepWord, binWord, properWord]

def WordViable (mask : Nat) (target : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Prop :=
  state.2.1.Nodup ∧ ∃ k t, k ≤ state.1 ∧ LiveWord mask target k t state.2.1.toFinset

def HasChild (mask : Nat) (state child : (Nat × List Nat × List (Nat × Nat × Nat))) : Prop :=
  ∃ a b op keep, a < state.2.1.length ∧
    ((a = b ∧ op = 2 ∧ keep < 2) ∨
      (a < b ∧ b < state.2.1.length ∧ op < 2 ∧ keep < 4)) ∧
    childState mask (gateToken a b op keep) state = some child

theorem unaryProgress {mask fuel k t : Nat} {x target : Nat} {U : Finset Nat} {ws : List Nat}
    {history : List (Nat × Nat × Nat)}
    (nd : ws.Nodup) (wide : ws.length ≤ 64) (hk : k + 1 ≤ fuel)
    (he : ws.toFinset = insert x U) (fresh : mask ^^^ x ∉ insert x U)
    (tail : LiveWord mask target k t (insert (mask ^^^ x) U)) :
    ∃ child, HasChild mask (fuel, ws, history) child ∧ WordViable mask target child := by
  let a := ws.idxOf x
  have xm : x ∈ ws := by
    rw [← List.mem_toFinset, he]
    simp
  have ha : a < ws.length := List.idxOf_lt_length_iff.mpr xm
  have hx : ws.getD a 0 = x := getWord xm
  have p := liveWordProper tail (mask ^^^ x) (Finset.mem_insert_self _ _)
  let save := decide (x ∈ U)
  let keep := if save then 1 else 0
  have keepLt : keep < 2 := by dsimp [keep]; split <;> decide
  have keepBit : keep.testBit 0 = save := by
    unfold keep
    cases save <;> decide
  have fn : mask ^^^ x ∉ ws := by simpa [← List.mem_toFinset, he] using fresh
  let rest := keepWord save x ws
  let child : (Nat × List Nat × List (Nat × Nat × Nat)) := (fuel - 1, insertWord (mask ^^^ x) rest, (mask ^^^ x, x, x) :: history)
  refine ⟨child, ⟨a, a, 2, keep, ha, Or.inl ⟨rfl, rfl, keepLt⟩, ?_⟩, ?_⟩
  · have eq := unaryChild (fuel := fuel) (history := history) ha (by omega) (by omega) keepLt hx p fn
    rw [keepBit] at eq
    exact eq
  · refine ⟨insertWordNodup (keepNodup nd save x) (fun h => fn (keepSubset save x ws _ h)),
      k, t, by change k ≤ fuel - 1; omega, ?_⟩
    change LiveWord mask target k t (insertWord (mask ^^^ x) rest).toFinset
    rw [insertWordSet, keepSet nd he]
    exact tail

theorem binaryProgress {mask fuel k t : Nat} {x y target : Nat} {d : Bool} {U : Finset Nat}
    {ws : List Nat} {history : List (Nat × Nat × Nat)}
    (nd : ws.Nodup) (wide : ws.length ≤ 64) (hk : k + 1 ≤ fuel)
    (he : ws.toFinset = insert x (insert y U)) (xy : x ≠ y)
    (ordered : ws.idxOf x < ws.idxOf y) (fresh : binWord d x y ∉ insert x (insert y U))
    (tail : LiveWord mask target k t (insert (binWord d x y) U)) :
    ∃ child, HasChild mask (fuel, ws, history) child ∧ WordViable mask target child := by
  let a := ws.idxOf x
  let b := ws.idxOf y
  have xm : x ∈ ws := by rw [← List.mem_toFinset, he]; simp
  have ym : y ∈ ws := by rw [← List.mem_toFinset, he]; simp
  have ha : a < ws.length := List.idxOf_lt_length_iff.mpr xm
  have hb : b < ws.length := List.idxOf_lt_length_iff.mpr ym
  have hab : a < b := ordered
  have hx : ws.getD a 0 = x := getWord xm
  have hy : ws.getD b 0 = y := getWord ym
  let v := binWord d x y
  have p := liveWordProper tail v (Finset.mem_insert_self _ _)
  let saveX := decide (x ∈ U)
  let saveY := decide (y ∈ U)
  let keep := (if saveX then 1 else 0) + (if saveY then 2 else 0)
  have fields : keep < 4 ∧ keep.testBit 0 = saveX ∧ keep.testBit 1 = saveY := by
    unfold keep
    cases saveX <;> cases saveY <;> decide
  obtain ⟨keepLt, bx, by'⟩ := fields
  have fn : v ∉ ws := by simpa [← List.mem_toFinset, he] using fresh
  let rest := keepWord saveY y (keepWord saveX x ws)
  let child : (Nat × List Nat × List (Nat × Nat × Nat)) := (fuel - 1, insertWord v rest, (v, x, y) :: history)
  refine ⟨child, ⟨a, b, if d then 1 else 0, keep, ha, Or.inr ⟨hab, hb, ?_, keepLt⟩, ?_⟩, ?_⟩
  · cases d <;> decide
  · have eq := binaryChild (fuel := fuel) (history := history) d hab hb (by omega) (by omega) keepLt hx hy p fn
    rw [bx, by'] at eq
    exact eq
  · refine ⟨insertWordNodup (keepNodup (keepNodup nd saveX x) saveY y)
      (fun h => fn (keepSubset saveX x ws _ (keepSubset saveY y _ _ h))), k, t, by change k ≤ fuel - 1; omega, ?_⟩
    change LiveWord mask target k t (insertWord v rest).toFinset
    rw [insertWordSet, keepPairSet nd xy he]
    exact tail

theorem wordProgress {mask : Nat} {target : Nat} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
    (width : state.2.1.length ≤ 64) (h : WordViable mask target state) :
    target ∈ state.2.1 ∨ ∃ child, HasChild mask state child ∧ WordViable mask target child := by
  obtain ⟨fuel, ws, history⟩ := state
  obtain ⟨nd, k, t, cap, live⟩ := h
  cases k with
  | zero =>
    obtain ⟨_, eq, _⟩ := live
    left
    change ws.toFinset = {target} at eq
    rw [← List.mem_toFinset, eq]
    simp
  | succ k =>
    right
    rcases live with ⟨u,U,x,_,eq,px,fresh,tail⟩ | ⟨U,x,y,d,eq,px,py,xy,fresh,tail⟩
    · exact unaryProgress nd width cap eq fresh tail
    have xm : x ∈ ws := by rw [← List.mem_toFinset, eq]; simp
    have ym : y ∈ ws := by rw [← List.mem_toFinset, eq]; simp
    have diff : ws.idxOf x ≠ ws.idxOf y := by
      intro same
      apply xy
      rw [← getWord xm, same, getWord ym]
    by_cases h : ws.idxOf x < ws.idxOf y
    · exact binaryProgress nd width cap eq xy h fresh tail
    · have eq' : ws.toFinset = insert y (insert x U) := by rw [eq, Finset.insert_comm]
      have fresh' : binWord d y x ∉ insert y (insert x U) := by
        rw [binWord_comm d y x, Finset.insert_comm]; exact fresh
      have tail' : LiveWord mask target k t (insert (binWord d y x) U) := by
        rw [binWord_comm d y x]; exact tail
      exact binaryProgress nd width cap eq' xy.symm (by omega) fresh' tail'

theorem rootWordSublist (base : List Nat) (token : Nat) : (rootWords base token).Sublist base := by
  induction base generalizing token with
  | nil => exact List.Sublist.slnil
  | cons w ws ih =>
    change (if token &&& 1 == 0 then rootWords ws (token >>> 1)
      else w :: rootWords ws (token >>> 1)).Sublist (w :: ws)
    split
    · exact (ih _).cons _
    · exact (ih _).cons₂ _

theorem rootToken (base : List Nat) (S : Finset Nat) :
    ∃ token < 2 ^ base.length, (rootWords base token).toFinset = base.toFinset ∩ S := by
  induction base with
  | nil => exact ⟨0, by simp, by simp [rootWords]⟩
  | cons w ws ih =>
    obtain ⟨token, htoken, ih⟩ := ih
    let bit : Nat := if w ∈ S then 1 else 0
    have hbit : bit < 2 := by dsimp [bit]; split <;> decide
    let code := 2 * token + bit
    have low : code &&& 1 = bit := by
      rw [show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      dsimp [code]
      omega
    have high : code >>> 1 = token := by
      rw [Nat.shiftRight_eq_div_pow]
      change code / 2 = token
      dsimp [code]
      omega
    refine ⟨code, ?_, ?_⟩
    · simp only [List.length_cons, pow_succ]
      dsimp [code]
      omega
    · change (if code &&& 1 == 0 then rootWords ws (code >>> 1)
        else w :: rootWords ws (code >>> 1)).toFinset = _
      rw [low, high]
      by_cases hw : w ∈ S
      · simp [bit, hw, ih]
      · simp [bit, hw, ih]

theorem liveAgrees {i j k t : Nat} {S : Finset Nat}
    (h : LiveWord mask target k t S) (m : AgreesAt i j mask)
    (all : ∀ w ∈ S, AgreesAt i j w) : AgreesAt i j target := by
  induction h using LiveWord.ind with
  | stop => exact all _ (Finset.mem_singleton_self _)
  | @unary k t U a pa fresh tail ih =>
    apply ih
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · simp only [AgreesAt, Nat.testBit_xor]
      rw [show mask.testBit i = mask.testBit j from m,
        show a.testBit i = a.testBit j from all a (Finset.mem_insert_self _ _)]
    · exact all _ (Finset.mem_insert_of_mem hw)
  | @binary k t U a b d pa pb ab fresh tail ih =>
    apply ih
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · have aa : a.testBit i = a.testBit j := all a (Finset.mem_insert_self _ _)
      have bb : b.testBit i = b.testBit j := all b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      cases d <;> simp [AgreesAt, binWord, Nat.testBit_and, Nat.testBit_or, aa, bb]
    · exact all _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw))

theorem positiveInMask {i : Nat} (mt : Masked mask target) (ht : target.testBit i = true) :
    mask.testBit i = true := by
  have h := congrArg (fun n : Nat => n.testBit i) mt
  simpa [Nat.testBit_and, ht] using h

variable {rows : Nat}

def fullMask (rows : Nat) : Nat := 2 ^ rows - 1

theorem notNat (v : BitVec rows) : (~~~v).toNat = fullMask rows ^^^ v.toNat := by
  rw [← BitVec.xor_allOnes, BitVec.toNat_xor, Nat.xor_comm, BitVec.toNat_allOnes]
  rfl

theorem gateOfAvailable {bank : List Nat} {w : Nat}
    (av : AvailableWord mask bank w) : GateWord mask bank w :=
  Or.inr ⟨w, 0, av, Or.inl rfl, Or.inr (by simp)⟩

theorem toNatAvailable (bank : List (BitVec rows)) (i : Nat) :
    AvailableWord (fullMask rows) (bank.map BitVec.toNat) (bank.getD i 0).toNat := by
  rw [List.getD_eq_getElem?_getD]
  cases h : bank[i]? with
  | none => exact Or.inl rfl
  | some a => exact Or.inr (Or.inr (List.mem_map_of_mem (List.mem_of_getElem? h)))

def buildable (m g : Nat) : Nat → Finset (Nat) → Prop
  | 0, s => g ∈ s
  | n+1, s => buildable m g n s ∨
    (∃ a ∈ s, buildable m g n (insert (m ^^^ a) s)) ∨
    (∃ a ∈ s, ∃ b ∈ s, ∃ d, buildable m g n (insert (binWord d a b) s))

theorem supplyPool {m g : Nat} {n s q} (sub : s ⊆ q) (h : buildable m g n s) : buildable m g n q := by
  induction n generalizing s q with
  | zero => exact sub h
  | succ n ih =>
    rcases h with h | ⟨a,ha,h⟩ | ⟨a,ha,b,hb,d,h⟩
    · exact Or.inl (ih sub h)
    · exact Or.inr (Or.inl ⟨a,sub ha,ih (Finset.insert_subset_insert _ sub) h⟩)
    · exact Or.inr (Or.inr ⟨a,sub ha,b,sub hb,d,ih (Finset.insert_subset_insert _ sub) h⟩)

abbrev maskedFlat (m a : Nat) : Prop := a &&& m = 0 ∨ a &&& m = m


def flatSet (m : Nat) (s : Finset (Nat)) := s.filter (maskedFlat m)
def visibleWords (m : Nat) (s : Finset (Nat)) := s.image fun w => w &&& m

theorem flIns {m a : Nat} {s : Finset (Nat)} (ha : a ∉ s) :
    (flatSet m (insert a s)).card = (flatSet m s).card + (if maskedFlat m a then 1 else 0) := by
  by_cases f : maskedFlat m a <;> simp [flatSet,Finset.filter_insert,f,ha]

theorem flLe (m a : Nat) (s : Finset (Nat)) :
    (flatSet m (insert a s)).card ≤ (flatSet m s).card + (if maskedFlat m a then 1 else 0) := by
  by_cases old : a ∈ s
  · rw [Finset.insert_eq_of_mem old]
    omega
  · rw [flIns old]

theorem prIns (m a : Nat) (s : Finset (Nat)) :
    visibleWords m (insert a s) = insert (a &&& m) (visibleWords m s) := Finset.image_insert ..

theorem cofNot {mask m : Nat} (sub : mask &&& m = m) (a : Nat) :
    (mask ^^^ a) &&& m = m ^^^ (a &&& m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have h := congrArg (fun w : Nat => w.testBit i) sub
  simp only [Nat.testBit_and, Nat.testBit_xor] at h ⊢
  cases he : m.testBit i
  · simp
  · have hm : mask.testBit i = true := by simpa [he] using h
    simp [hm]

theorem cofBinary (m a b : Nat) (d : Bool) :
    binWord d a b &&& m = binWord d (a &&& m) (b &&& m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases d <;> simp only [binWord, Bool.false_eq_true, ite_false, ite_true, Nat.testBit_and, Nat.testBit_or] <;>
    cases m.testBit i <;> simp

theorem flNot {mask m : Nat} (sub : mask &&& m = m) (a : Nat) :
    maskedFlat m (mask ^^^ a) ↔ maskedFlat m a := by
  unfold maskedFlat
  rw [cofNot sub]
  constructor <;> intro h
  · rcases h with h | h
    · right
      have hh := congrArg (fun v => m ^^^ v) h
      simpa [← Nat.xor_assoc] using hh
    · left
      have hh := congrArg (fun v => m ^^^ v) h
      simpa [← Nat.xor_assoc] using hh
  · rcases h with h | h <;> simp [h]

theorem flBoth {m a b : Nat} {d : Bool} (ha : maskedFlat m a) (hb : maskedFlat m b) :
    maskedFlat m (binWord d a b) := by
  unfold maskedFlat at *
  rw [cofBinary]
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> cases d <;>
    simp [binWord, ha, hb]

theorem simpleBin {m a b : Nat} {d : Bool} (h : maskedFlat m a ∨ maskedFlat m b) :
    binWord d a b &&& m = 0 ∨ binWord d a b &&& m = m ∨
      binWord d a b &&& m = a &&& m ∨ binWord d a b &&& m = b &&& m := by
  rw [cofBinary]
  have top1 (x : Nat) : m &&& (x &&& m) = x &&& m := by
    rw [Nat.land_comm x m, ← Nat.land_assoc]
    simp
  have top2 (x : Nat) : m ||| (x &&& m) = m := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_or, Nat.testBit_and]
    cases x.testBit i <;> cases m.testBit i <;> rfl
  have right1 (x : Nat) : (x &&& m) &&& m = x &&& m := restrictWord m x
  have right2 (x : Nat) : (x &&& m) ||| m = m := by rw [Nat.lor_comm, top2]
  rcases h with (ha|ha)|(hb|hb) <;> cases d <;>
    simp [binWord, *, top1, top2, right1, right2]

def projectedStock (m : Nat) (s : Finset (Nat)) := insert 0 (insert m (visibleWords m s))

theorem maskedBuild {goal : Nat} {k t s} (run : LiveWord mask goal k t s) (m : Nat) (submask : mask &&& m = m) (properGoal : ¬ maskedFlat m goal) :
    ∃ n, n+(flatSet m s).card ≤ k ∧ buildable m (goal &&& m) n (projectedStock m s) := by
  induction run using LiveWord.ind with
  | stop =>
    refine ⟨0,?_,?_⟩
    · simp only [flatSet, Finset.filter_singleton, properGoal, ite_false, Finset.card_empty,
        Nat.add_zero, Nat.le_refl]
    · change goal &&& m ∈ projectedStock m {goal}
      simp [projectedStock,visibleWords]
  | @unary k t u a pa fresh tail ih =>
    obtain ⟨n,cap,built⟩ := ih
    have nn : (mask ^^^ a) ∉ u := fun h => fresh (Finset.mem_insert_of_mem h)
    rw [flIns nn] at cap
    have card := flLe m a u
    have old : a &&& m ∈ projectedStock m (insert a u) := by simp [projectedStock,prIns]
    have sub : projectedStock m u ⊆ projectedStock m (insert a u) := by
      exact Finset.insert_subset_insert _ (Finset.insert_subset_insert _ (Finset.image_subset_image (Finset.subset_insert ..)))
    by_cases f : maskedFlat m a
    · have ff := (flNot submask a).mpr f
      simp only [f,ff,ite_true] at cap card
      refine ⟨n,by omega,supplyPool ?_ built⟩
      intro w hw
      simp only [projectedStock,prIns,Finset.mem_insert] at hw ⊢
      rcases hw with rfl|rfl|rfl|h
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · rcases ff with e|e
        · exact Or.inl e
        · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (Or.inr h))
    · have nf := mt (flNot submask a).mp f
      simp only [f,nf,ite_false] at cap card
      refine ⟨n+1,by omega,Or.inr (Or.inl ⟨_,old,supplyPool ?_ built⟩)⟩
      intro w hw
      simp only [projectedStock,prIns,Finset.mem_insert] at hw ⊢
      rw [cofNot submask] at hw
      tauto
  | @binary k t u a b d pa pb ab fresh tail ih =>
    let v := binWord d a b
    obtain ⟨n,cap,built⟩ := ih
    have nn : v ∉ u := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    change n+(flatSet m (insert v u)).card ≤ k at cap
    rw [flIns nn] at cap
    have ca := flLe m a (insert b u)
    have cb := flLe m b u
    by_cases simple : maskedFlat m a ∨ maskedFlat m b
    · have budget : n + (flatSet m (insert a (insert b u))).card ≤ k+1 := by
        by_cases fa : maskedFlat m a <;> by_cases fb : maskedFlat m b <;>
          simp only [fa,fb,ite_true,ite_false] at ca cb simple
        all_goals first | have vf : maskedFlat m v := flBoth fa fb; simp only [vf,ite_true] at cap; omega | omega | tauto
      refine ⟨n,budget,supplyPool ?_ built⟩
      intro w hw
      simp only [projectedStock,prIns,Finset.mem_insert] at hw ⊢
      rcases hw with e|e|e|e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · subst w
        have cases := simpleBin (d := d) simple
        tauto
      · tauto
    · have fa : ¬maskedFlat m a := fun h => simple (Or.inl h)
      have fb : ¬maskedFlat m b := fun h => simple (Or.inr h)
      simp only [fa,fb,ite_false] at ca cb
      refine ⟨n+1,by omega,Or.inr (Or.inr ⟨a &&& m,?_,b &&& m,?_,d,supplyPool ?_ built⟩)⟩
      · simp [projectedStock,prIns]
      · simp [projectedStock,prIns]
      · intro w hw
        simp only [projectedStock,prIns,Finset.mem_insert] at hw ⊢
        rw [cofBinary] at hw
        tauto

theorem availableB_spec {mask : Nat} {bank : List Nat} {v : Nat} :
    availableB mask bank v = true ↔ AvailableWord mask bank v := by
  simp [availableB, AvailableWord, or_assoc]

theorem recipeGate_spec {mask : Nat} {bank : List Nat} {v a b : Nat}
    (h : recipeGate mask bank v a b = true) : GateWord mask bank v := by
  simp only [recipeGate, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, availableB_spec] at h
  rcases h with ⟨ha, first | ⟨hb, second⟩⟩
  · exact Or.inl ⟨a, ha, first⟩
  · exact Or.inr ⟨a, b, ha, hb, second⟩

theorem replayRecipesBuilds (mask : Nat) (needed : List Nat) (recipes : List (Nat × Nat × Nat))
    (bank : List Nat) : WordBuilds mask bank (replayRecipes mask needed recipes bank) := by
  induction recipes generalizing bank with
  | nil => trivial
  | cons recipe recipes ih =>
    obtain ⟨w, a, b⟩ := recipe
    change WordBuilds mask bank
      (if needed.contains (w &&& mask) && !availableB mask bank (w &&& mask) &&
          recipeGate mask bank (w &&& mask) (a &&& mask) (b &&& mask) then
        (w &&& mask) :: replayRecipes mask needed recipes ((w &&& mask) :: bank)
      else replayRecipes mask needed recipes bank)
    split
    · rename_i yes
      exact ⟨recipeGate_spec (Bool.and_eq_true_iff.mp yes).2, ih _⟩
    · exact ih _

theorem flatCountCard (mask : Nat) {words : List Nat} (nodup : words.Nodup) :
    flatCount mask words = (flatSet mask words.toFinset).card := by
  induction words with
  | nil => rfl
  | cons w ws ih =>
    have nd := List.nodup_cons.mp nodup
    have fresh : w ∉ ws.toFinset := by simpa using nd.1
    have bool : maskFlat mask w = true ↔ maskedFlat mask w := by
      simp [maskFlat, maskedFlat]
    change (if maskFlat mask w then flatCount mask ws + 1 else flatCount mask ws) = _
    rw [List.toFinset_cons, flIns fresh, ih nd.2]
    by_cases h : maskedFlat mask w
    · simp [h, bool.mpr h]
    · have no : maskFlat mask w = false := Bool.eq_false_iff.mpr (fun ht => h (bool.mp ht))
      simp [h, no]

theorem buildsAppend {mask : Nat} {roots first second : List Nat}
    (left : WordBuilds mask roots first)
    (right : WordBuilds mask (first ++ roots) second) :
    WordBuilds mask roots (first ++ second) := by
  induction first generalizing roots with
  | nil => exact right
  | cons w ws ih =>
    refine ⟨left.1, ih left.2 ?_⟩
    have same (bank other vals : List Nat) (perm : bank.Perm other)
        (h : WordBuilds mask bank vals) : WordBuilds mask other vals := by
      induction vals generalizing bank other with
      | nil => trivial
      | cons v vs ih =>
        exact ⟨gateWeaken (fun x hx => Or.inr (Or.inr (perm.mem_iff.mp hx))) h.1,
          ih _ _ (perm.cons v) h.2⟩
    exact same _ _ _ (List.perm_middle (a := w) (l₁ := ws) (l₂ := roots)).symm right

theorem buildableWords {mask goal n : Nat} {pool : Finset Nat} {bank : List Nat}
    (h : buildable mask goal n pool) (supply : ∀ w ∈ pool, AvailableWord mask bank w) :
    ∃ values, values.length ≤ n ∧ WordBuilds mask bank values ∧
      AvailableWord mask (values ++ bank) goal := by
  induction n generalizing pool bank with
  | zero => exact ⟨[], Nat.le_refl _, trivial, supply _ h⟩
  | succ n ih =>
    have add {w : Nat} (g : GateWord mask bank w)
        (tail : buildable mask goal n (insert w pool)) :
        ∃ values, values.length ≤ n+1 ∧ WordBuilds mask bank values ∧
          AvailableWord mask (values ++ bank) goal := by
      have growing : ∀ v ∈ insert w pool, AvailableWord mask (w :: bank) v := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact Or.inr (Or.inr List.mem_cons_self)
        · exact availableWeaken (fun _ hh => Or.inr (Or.inr (List.mem_cons_of_mem _ hh))) (supply _ hv)
      obtain ⟨values, budget, build, hit⟩ := ih tail growing
      refine ⟨w :: values, by simp only [List.length_cons]; omega, ⟨g, build⟩, ?_⟩
      rcases hit with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (by simp only [List.mem_append, List.mem_cons] at *; tauto))
    rcases h with h | ⟨a, ha, h⟩ | ⟨a, ha, b, hb, d, h⟩
    · obtain ⟨values, cap, build, hit⟩ := ih h supply
      exact ⟨values, by omega, build, hit⟩
    · exact add (Or.inl ⟨a, supply a ha, rfl⟩) h
    · apply add (w := binWord d a b) ?_ h
      exact Or.inr ⟨a, b, supply a ha, supply b hb, by cases d <;> simp [binWord]⟩

theorem boundClosesSound {state : (Nat × List Nat × List (Nat × Nat × Nat))} {bound : (Nat × List Nat × Nat × Nat)}
    (known : Lower bound.1 bound.2.1 bound.2.2.2 bound.2.2.1)
    (submask : mask &&& bound.1 = bound.1)
    (viable : WordViable mask target state) :
    boundCloses target state bound = false := by
  obtain ⟨fuel, ws, history⟩ := state
  obtain ⟨cut, stock, minimum, goal⟩ := bound
  obtain ⟨nd, k, t, steps, live⟩ := viable
  change k ≤ fuel at steps
  change LiveWord mask target k t ws.toFinset at live
  apply Bool.eq_false_iff.mpr
  intro hc
  let replay := replayRecipes cut (recipeNeeded cut stock ws history) history.reverse stock
  change ((target &&& cut) == goal && goal != 0 && goal != cut &&
    (if fuel - flatCount cut ws < minimum then
      if (recipeStart cut stock ws).length + (fuel - flatCount cut ws) < minimum then
        if (recipeNeeded cut stock ws history).length + (fuel - flatCount cut ws) < minimum then
          (replay.length + (fuel - flatCount cut ws) < minimum) &&
            ws.all (fun w => availableB cut (replay ++ stock) (w &&& cut))
        else false
      else false
    else false)) = true at hc
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hc
  obtain ⟨⟨⟨goalEq, nonzero⟩, nonflat⟩, scan⟩ := hc
  split at scan <;> try contradiction
  split at scan <;> try contradiction
  split at scan <;> try contradiction
  rcases Bool.and_eq_true_iff.mp scan with ⟨length, sources⟩
  simp only [decide_eq_true_eq] at length
  have pn : ¬maskedFlat cut target := by simpa [maskedFlat, goalEq] using And.intro nonzero nonflat
  obtain ⟨n, hn, build⟩ := maskedBuild live cut submask pn
  rw [← flatCountCard cut nd] at hn
  change n + flatCount cut ws ≤ k at hn
  have supply : ∀ w ∈ projectedStock cut ws.toFinset, AvailableWord cut (replay ++ stock) w := by
    intro w hw
    simp only [projectedStock, visibleWords, Finset.mem_insert, Finset.mem_image,
      List.mem_toFinset] at hw
    rcases hw with rfl | rfl | ⟨v, hv, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact availableB_spec.mp (List.all_eq_true.mp sources v hv)
  obtain ⟨ys, hy, built, avail⟩ := buildableWords build supply
  have both := buildsAppend (replayRecipesBuilds cut _ history.reverse stock) built
  have hit : AvailableWord cut ((replay ++ ys) ++ stock) goal := by
    rw [← goalEq]
    exact availableWeaken (fun v hv => Or.inr (Or.inr (by
      simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using hv))) avail
  have enough := known (replay ++ ys) both hit
  simp only [List.length_append] at enough
  omega

theorem knownClosesSound {bounds : List (Nat × List Nat × Nat × Nat)} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
    (known : Known bounds) (submask : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (viable : WordViable mask target state) :
    knownCloses target bounds state = false := by
  induction bounds with
  | nil => rfl
  | cons bound bounds ih =>
    change (boundCloses target state bound || knownCloses target bounds state) = false
    rw [boundClosesSound (known _ List.mem_cons_self) (submask _ List.mem_cons_self) viable]
    exact ih (fun b hb => known b (List.mem_cons_of_mem _ hb))
      (fun b hb => submask b (List.mem_cons_of_mem _ hb))

def encodePoint (f : (Fin rows → Bool)) : BitVec rows :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast List.length_ofFn

theorem encodeBit (f : (Fin rows → Bool)) (i : Fin rows) :
    (encodePoint f).getLsbD i.val = f i := by
  simp only [encodePoint, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [i.isLt]

theorem encodeAnd (a b : (Fin rows → Bool)) :
    encodePoint (fun i => a i && b i) = encodePoint a &&& encodePoint b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, encodeBit a ⟨i, hi⟩, encodeBit b ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]

theorem encodeOr (a b : (Fin rows → Bool)) :
    encodePoint (fun i => a i || b i) = encodePoint a ||| encodePoint b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_or, encodeBit a ⟨i, hi⟩, encodeBit b ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]

def pointWord (f : (Fin rows → Bool)) : Nat := (encodePoint f).toNat

def relabel (sourceIndex : Fin rows → Fin rows) (word : Nat) : Nat :=
  pointWord fun i => word.testBit (sourceIndex i).val

theorem pointZero : pointWord (fun _ : Fin rows => false) = 0 := by
  have eq : encodePoint (fun _ : Fin rows => false) = 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [encodeBit _ ⟨i, hi⟩]
    simp
  simp [pointWord, eq]

theorem relabelZero (sourceIndex : Fin rows → Fin rows) : relabel sourceIndex 0 = 0 := by
  simpa [relabel] using (pointZero (rows := rows))

theorem relabelAnd (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    relabel sourceIndex (a &&& b) = relabel sourceIndex a &&& relabel sourceIndex b := by
  simp only [relabel, Nat.testBit_and, pointWord, encodeAnd, BitVec.toNat_and]

theorem relabelOr (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    relabel sourceIndex (a ||| b) = relabel sourceIndex a ||| relabel sourceIndex b := by
  simp only [relabel, Nat.testBit_or, pointWord, encodeOr, BitVec.toNat_or]

theorem relabelXor (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    relabel sourceIndex (a ^^^ b) = relabel sourceIndex a ^^^ relabel sourceIndex b := by
  have eq : encodePoint (fun i => (a ^^^ b).testBit (sourceIndex i).val) =
      encodePoint (fun i => a.testBit (sourceIndex i).val) ^^^
      encodePoint (fun i => b.testBit (sourceIndex i).val) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_xor, encodeBit _ ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]
    exact Nat.testBit_xor ..
  simpa only [relabel, pointWord, BitVec.toNat_xor] using congrArg BitVec.toNat eq

theorem relabelBit (sourceIndex : Fin rows → Fin rows) (word : Nat) (i : Fin rows) :
    (relabel sourceIndex word).testBit i.val = word.testBit (sourceIndex i).val :=
  encodeBit _ i

theorem relabelOutside (sourceIndex : Fin rows → Fin rows) (word i : Nat) (h : rows ≤ i) :
    (relabel sourceIndex word).testBit i = false := by
  apply Nat.testBit_lt_two_pow
  exact Nat.lt_of_lt_of_le (show (encodePoint _).toNat < 2 ^ rows from BitVec.isLt _)
    (Nat.pow_le_pow_right (by decide) h)

theorem relabelInj (sourceIndex : Fin rows → Fin rows) (onto : Function.Surjective sourceIndex)
    {a b : Nat} (ba : Masked (fullMask rows) a) (bb : Masked (fullMask rows) b)
    (eq : relabel sourceIndex a = relabel sourceIndex b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i < rows
  · obtain ⟨j, h⟩ := onto ⟨i, inside⟩
    have bit := congrArg (fun w : Nat => w.testBit j.val) eq
    simpa only [relabelBit, h] using bit
  · have ea := congrArg (fun w : Nat => w.testBit i) ba
    have eb := congrArg (fun w : Nat => w.testBit i) bb
    simp only [Nat.testBit_and, fullMask, Nat.testBit_two_pow_sub_one, inside, decide_false,
      Bool.and_false] at ea eb
    rw [← ea, ← eb]

theorem kw_step (goal : Nat) (D D' : Finset Nat) (u v w : ℕ) (c : ℕ → ℕ → Bool) (f : ℕ → ℕ → ℕ)
    (hu : u ∈ D) (hv : v ∈ D) (huv : u ≠ v) (huD : u ∉ D') (hvD : v ∉ D')
    (hsub : ∀ x ∈ D', x ≠ w → x ∈ D)
    (hf : ∀ e i, goal.testBit e = true → goal.testBit i = false →
      f e i ∈ D' ∧ (f e i).testBit e = true ∧ (f e i).testBit i = false)
    (hr : ∀ e i e' i', goal.testBit e = true → goal.testBit e' = true → goal.testBit i = false → goal.testBit i' = false → f e i = f e' i' → f e i' = f e i)
    (hcu : ∀ e i, w.testBit e = true → w.testBit i = false → c e i = true →
      u.testBit e = true ∧ u.testBit i = false)
    (hcv : ∀ e i, w.testBit e = true → w.testBit i = false → c e i = false →
      v.testBit e = true ∧ v.testBit i = false)
    (hc : ∀ e i e' i', c e i = c e' i' → c e i' = c e i) :
    ∃ g : ℕ → ℕ → ℕ,
      (∀ e i, goal.testBit e = true → goal.testBit i = false →
        g e i ∈ D ∧ (g e i).testBit e = true ∧ (g e i).testBit i = false) ∧
      (∀ e i e' i', goal.testBit e = true → goal.testBit e' = true → goal.testBit i = false → goal.testBit i' = false → g e i = g e' i' → g e i' = g e i) := by
  have hg : ∀ e i, goal.testBit e = true → goal.testBit i = false → f e i = w →
      ((if f e i = w then (cond (c e i) u v) else f e i) = u ∧ c e i = true) ∨
      ((if f e i = w then (cond (c e i) u v) else f e i) = v ∧ c e i = false) := by
    intro e i _ _ h
    rw [ite_eq_left (h)]
    cases c e i
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  refine ⟨fun e i => if f e i = w then (cond (c e i) u v) else f e i, ?_, ?_⟩
  · intro e i he hi
    obtain ⟨h1, h2, h3⟩ := hf e i he hi
    show (if f e i = w then (cond (c e i) u v) else f e i) ∈ D ∧
      (if f e i = w then (cond (c e i) u v) else f e i).testBit e = true ∧
      (if f e i = w then (cond (c e i) u v) else f e i).testBit i = false
    by_cases hw : f e i = w
    · rw [hw] at h2 h3
      rcases hg e i he hi hw with ⟨hx, hcc⟩ | ⟨hx, hcc⟩
      · rw [hx]; exact ⟨hu, hcu e i h2 h3 hcc⟩
      · rw [hx]; exact ⟨hv, hcv e i h2 h3 hcc⟩
    · rw [ite_eq_right (hw)]; exact ⟨hsub _ h1 hw, h2, h3⟩
  · intro e i e' i' he he' hi hi' heq
    show (if f e i' = w then (cond (c e i') u v) else f e i') =
      (if f e i = w then (cond (c e i) u v) else f e i)
    have heq' : (if f e i = w then (cond (c e i) u v) else f e i) =
      (if f e' i' = w then (cond (c e' i') u v) else f e' i') := heq
    by_cases h1 : f e i = w
    · by_cases h2 : f e' i' = w
      · have h3 : f e i' = w := (hr e i e' i' he he' hi hi' (h1.trans h2.symm)).trans h1
        have hcc : c e i = c e' i' := by
          rcases hg e i he hi h1 with ⟨hx, hx'⟩ | ⟨hx, hx'⟩ <;>
            rcases hg e' i' he' hi' h2 with ⟨hy, hy'⟩ | ⟨hy, hy'⟩
          · rw [hx', hy']
          · exact absurd (hx.symm.trans (heq'.trans hy)) huv
          · exact absurd (hy.symm.trans (heq'.symm.trans hx)) huv
          · rw [hx', hy']
        rw [ite_eq_left (h3), ite_eq_left (h1), hc e i e' i' hcc]
      · exfalso
        rw [ite_eq_right (h2)] at heq'
        have hm := (hf e' i' he' hi').1
        rcases hg e i he hi h1 with ⟨hx, _⟩ | ⟨hx, _⟩
        · exact huD (by rw [← hx, heq']; exact hm)
        · exact hvD (by rw [← hx, heq']; exact hm)
    · by_cases h2 : f e' i' = w
      · exfalso
        rw [ite_eq_right (h1)] at heq'
        have hm := (hf e i he hi).1
        rcases hg e' i' he' hi' h2 with ⟨hx, _⟩ | ⟨hx, _⟩
        · exact huD (by rw [← hx, ← heq']; exact hm)
        · exact hvD (by rw [← hx, ← heq']; exact hm)
      · have h1n : (if f e i = w then (cond (c e i) u v) else f e i) = f e i := ite_eq_right h1
        have h2n : (if f e' i' = w then (cond (c e' i') u v) else f e' i') = f e' i' := ite_eq_right h2
        rw [h1n, h2n] at heq'
        have h3 := hr e i e' i' he he' hi hi' heq'
        have h3n : ¬ f e i' = w := by rw [h3]; exact h1
        rw [h1n, ite_eq_right (h3n)]
        exact h3

theorem and_cu (u v e i : ℕ) (h1 : (u &&& v).testBit e = true) (_h2 : (u &&& v).testBit i = false)
    (h3 : (!(u.testBit i)) = true) : u.testBit e = true ∧ u.testBit i = false := by
  rw [Nat.testBit_and] at h1
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

theorem and_cv (u v e i : ℕ) (h1 : (u &&& v).testBit e = true) (h2 : (u &&& v).testBit i = false)
    (h3 : (!(u.testBit i)) = false) : v.testBit e = true ∧ v.testBit i = false := by
  rw [Nat.testBit_and] at h1 h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

theorem or_cu (u v e i : ℕ) (_h1 : (u ||| v).testBit e = true) (h2 : (u ||| v).testBit i = false)
    (h3 : u.testBit e = true) : u.testBit e = true ∧ u.testBit i = false := by
  rw [Nat.testBit_or] at h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

theorem or_cv (u v e i : ℕ) (h1 : (u ||| v).testBit e = true) (h2 : (u ||| v).testBit i = false)
    (h3 : u.testBit e = false) : v.testBit e = true ∧ v.testBit i = false := by
  rw [Nat.testBit_or] at h1 h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

def KWPartition (goal : Nat) (ws : Finset Nat) : Prop :=
  ∃ f : Nat → Nat → Nat,
    (∀ e i, goal.testBit e = true → goal.testBit i = false →
      f e i ∈ ws ∧ (f e i).testBit e = true ∧ (f e i).testBit i = false) ∧
    (∀ e i e' i', goal.testBit e = true → goal.testBit e' = true →
      goal.testBit i = false → goal.testBit i' = false → f e i = f e' i' → f e i' = f e i)

theorem kwFromLive {mask goal : Nat} {k : Nat} {S : Finset Nat}
    (live : LiveWord mask goal k 0 S) (tight : S.card = k + 1) : KWPartition goal S := by
  induction k generalizing S with
  | zero =>
    obtain ⟨_, eq, _⟩ := live
    subst S
    exact ⟨fun _ _ => goal, fun _ _ hp hn => ⟨by simp, hp, hn⟩, fun _ _ _ _ _ _ _ _ _ => rfl⟩
  | succ k ih =>
    rcases live with ⟨u, U, a, eq, _⟩ | ⟨U, a, b, op, rfl, pa, pb, ab, fresh, tail⟩
    · omega
    let w := binWord op a b
    have wU : w ∉ U := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have wA : w ≠ a := fun eq => fresh (Finset.mem_insert.mpr (Or.inl eq))
    have wB : w ≠ b := fun eq => fresh (Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl eq)))
    have tailSize := (liveWordSize tail).2
    change (insert w U).card + 0 ≤ k + 1 at tailSize
    rw [Finset.card_insert_of_notMem wU] at tailSize
    have paCard := Finset.card_insert_le a (insert b U)
    have pbCard := Finset.card_insert_le b U
    have aU : a ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h)] at tight
      omega
    have bU : b ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem h] at tight
      have := Finset.card_insert_le a U
      omega
    obtain ⟨f, hf, hr⟩ := ih tail (by
      change (insert w U).card = k + 1
      rw [Finset.card_insert_of_notMem wU]
      omega)
    have keepA : a ∉ insert w U := by simp [wA.symm, aU]
    have keepB : b ∉ insert w U := by simp [wB.symm, bU]
    have other : ∀ x ∈ insert w U, x ≠ w → x ∈ insert a (insert b U) := by
      intro x hx hn
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ((Finset.mem_insert.mp hx).resolve_left hn))
    have ha : a ∈ insert a (insert b U) := Finset.mem_insert_self ..
    have hb : b ∈ insert a (insert b U) := Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
    cases op
    · exact kw_step goal _ _ a b w (fun _ i => !(a.testBit i)) f ha hb ab keepA keepB other hf hr
        (fun e i h1 h2 h3 => and_cu a b e i h1 h2 h3) (fun e i h1 h2 h3 => and_cv a b e i h1 h2 h3)
        (fun _ _ _ _ h => h.symm)
    · exact kw_step goal _ _ a b w (fun e _ => a.testBit e) f ha hb ab keepA keepB other hf hr
        (fun e i h1 h2 h3 => or_cu a b e i h1 h2 h3) (fun e i h1 h2 h3 => or_cv a b e i h1 h2 h3)
        (fun _ _ _ _ _ => rfl)

theorem liveDirected {mask goal : Nat} {k : Nat} {S : Finset Nat}
    (live : LiveWord mask goal k 0 S) {p n : Nat}
    (hp : goal.testBit p = true) (hn : goal.testBit n = false) :
    ∃ w ∈ S, w.testBit p = true ∧ w.testBit n = false := by
  induction k generalizing S with
  | zero =>
    obtain ⟨_,rfl,_⟩ := live
    exact ⟨goal, by simp, hp, hn⟩
  | succ k ih =>
    rcases live with ⟨u, U, a, ueq, _⟩ | ⟨U,a,b,op,rfl,pa,pb,ab,fresh,tail⟩
    · omega
    obtain ⟨w, hw, wp, wn⟩ := ih tail
    rcases Finset.mem_insert.mp hw with eq | hU
    · subst w
      cases op
      · by_cases ha : a.testBit n = false
        · exact ⟨a, Finset.mem_insert_self .., and_cu a b p n wp wn (by simp [ha])⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..),
            and_cv a b p n wp wn (by cases h : a.testBit n <;> simp_all)⟩
      · by_cases ha : a.testBit p = true
        · exact ⟨a, Finset.mem_insert_self .., or_cu a b p n wp wn ha⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..),
            or_cv a b p n wp wn (by cases h : a.testBit p <;> simp_all)⟩
    · exact ⟨w, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU),wp,wn⟩

namespace PackedRect

theorem tb4095 (i : ℕ) : (4095 : ℕ).testBit i = decide (i < 12) := by
  have e : (4095 : ℕ) = 2 ^ 12 - 1 := by norm_num
  rw [e, Nat.testBit_two_pow_sub_one]

def tb (w e : ℕ) : Bool := !(Nat.beq (Nat.land (Nat.shiftRight w e) 1) 0)

theorem tb_eq (w e : ℕ) : tb w e = w.testBit e := by
  have h : Nat.land (Nat.shiftRight w e) 1 = 1 &&& (w >>> e) := Nat.and_comm _ _
  unfold tb Nat.testBit
  rw [h]
  generalize (1 &&& w >>> e) = X
  cases X <;> rfl

def rect (x J : ℕ) : ℕ → ℕ
  | 0 => 0
  | e + 1 => Nat.lor (cond (tb x e) (Nat.shiftLeft J (Nat.mul 12 e)) 0) (rect x J e)

def rectW (x : ℕ) : ℕ := rect x (Nat.xor (Nat.shiftRight x 12) 4095) 12

theorem rect_tb (x J i : ℕ) (hJ : J.testBit i = true) : ∀ n e : ℕ, e < n → x.testBit e = true →
    (rect x J n).testBit (12 * e + i) = true := by
  intro n
  induction n with
  | zero => intro e he; omega
  | succ n ih =>
    intro e he hx
    show ((cond (tb x n) (J <<< (12 * n)) 0) ||| rect x J n).testBit (12 * e + i) = true
    rw [Nat.testBit_or]
    by_cases hen : e = n
    · subst hen
      rw [tb_eq, hx]
      simp [Nat.testBit_shiftLeft, hJ]
    · rw [ih e (by omega) hx]
      simp

theorem rectW_tb (x e i : ℕ) (he : e < 12) (hi : i < 12) (h1 : x.testBit e = true)
    (h2 : x.testBit (12 + i) = false) : (rectW x).testBit (12 * e + i) = true := by
  apply rect_tb _ _ _ _ 12 e he h1
  show ((x >>> 12) ^^^ 4095).testBit i = true
  rw [Nat.testBit_xor, Nat.testBit_shiftRight, h2, tb4095]
  simp [hi]

def full : ℕ := 0xffffffffffffffffffffffffffffffffffff

theorem full_eq : full = 2 ^ 144 - 1 := by norm_num [full]

theorem tb_land (a b q : ℕ) : (Nat.land a b).testBit q = (a.testBit q && b.testBit q) :=
  Nat.testBit_and a b q

theorem tb_lor (a b q : ℕ) : (Nat.lor a b).testBit q = (a.testBit q || b.testBit q) :=
  Nat.testBit_or a b q

theorem tb_xor (a b q : ℕ) : (Nat.xor a b).testBit q = Bool.xor (a.testBit q) (b.testBit q) :=
  Nat.testBit_xor a b q

theorem full_tb (q : ℕ) : full.testBit q = decide (q < 144) := by
  rw [full_eq, Nat.testBit_two_pow_sub_one]

theorem land_sub (h a : ℕ) (H : ∀ q, h.testBit q = true → a.testBit q = true) :
    Nat.land h a = h := by
  apply Nat.eq_of_testBit_eq
  intro q
  rw [tb_land]
  cases hh : h.testBit q
  · rfl
  · rw [H q hh]; rfl

theorem land_disj (a h : ℕ) (H : ∀ q, a.testBit q = true → h.testBit q = true → False) :
    Nat.land a h = 0 := by
  apply Nat.eq_of_testBit_eq
  intro q
  rw [tb_land, Nat.zero_testBit]
  cases ha : a.testBit q
  · rfl
  · cases hh : h.testBit q
    · rfl
    · exact (H q ha hh).elim

def orS (x s : ℕ) : ℕ := Nat.lor x (Nat.shiftRight x s)

def orSL (x s : ℕ) : ℕ := Nat.lor x (Nat.shiftLeft x s)

theorem orS_tb (x s q : ℕ) : (orS x s).testBit q = (x.testBit q || x.testBit (s + q)) := by
  show (x ||| x >>> s).testBit q = _
  rw [Nat.testBit_or, Nat.testBit_shiftRight]

theorem orSL_tb (x s q : ℕ) :
    (orSL x s).testBit q = (x.testBit q || (decide (s ≤ q) && x.testBit (q - s))) := by
  show (x ||| x <<< s).testBit q = _
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, ge_iff_le]

theorem orS_ex (k p x n s : ℕ)
    (hx : ∀ q, x.testBit q = true → ∃ j, j < n ∧ p.testBit (k * j + q) = true) (q : ℕ)
    (h : (orS x (k * s)).testBit q = true) : ∃ j, j < n + s ∧ p.testBit (k * j + q) = true := by
  rw [orS_tb, Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨j, hj, hp⟩ := hx q h
    exact ⟨j, by omega, hp⟩
  · obtain ⟨j, hj, hp⟩ := hx _ h
    refine ⟨j + s, by omega, ?_⟩
    rw [Nat.mul_add, Nat.add_assoc]; exact hp

theorem orSL_ex (k p x n s : ℕ)
    (hx : ∀ q, x.testBit q = true → ∃ j, j < n ∧ k * j ≤ q ∧ p.testBit (q - k * j) = true)
    (q : ℕ) (h : (orSL x (k * s)).testBit q = true) :
    ∃ j, j < n + s ∧ k * j ≤ q ∧ p.testBit (q - k * j) = true := by
  rw [orSL_tb, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨hs, h⟩
  · obtain ⟨j, hj, hq, hp⟩ := hx q h
    exact ⟨j, by omega, hq, hp⟩
  · obtain ⟨j, hj, hq, hp⟩ := hx _ h
    have e : q - k * (j + s) = q - k * s - k * j := by rw [Nat.mul_add]; omega
    refine ⟨j + s, by omega, ?_, ?_⟩
    · rw [Nat.mul_add]; omega
    · rw [e]; exact hp

def rowM : ℕ := 0x1001001001001001001001001001001001

theorem rowM_tb (q : ℕ) (h : rowM.testBit q = true) : q < 144 ∧ q % 12 = 0 := by
  have hlt : q < 144 := by
    by_contra hq
    have h0 : rowM.testBit q = false := by
      apply Nat.testBit_lt_two_pow
      have h1 : rowM < 2 ^ 144 := by norm_num [rowM]
      have h2 : (2 : ℕ) ^ 144 ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    rw [h0] at h
    exact Bool.noConfusion h
  have hall : ∀ q : ℕ, q < 144 → rowM.testBit q = true → q % 12 = 0 := by decide +kernel
  exact ⟨hlt, hall q hlt h⟩

def rowsOf (p : ℕ) : ℕ := Nat.land (orS (orS (orS (orS p 6) 3) 1) 1) rowM

def colsOf (p : ℕ) : ℕ := Nat.land (orS (orS (orS (orS p 96) 48) 24) 12) 4095

def hullC (p : ℕ) : ℕ :=
  Nat.land (orSL (orSL (orSL (orSL (rowsOf p) 6) 3) 1) 1)
    (orSL (orSL (orSL (orSL (colsOf p) 96) 48) 24) 12)

def hull (p : ℕ) : ℕ := hullC (Nat.land p full)

theorem rowsOf_tb (p q : ℕ) (h : (rowsOf p).testBit q = true) :
    (q < 144 ∧ q % 12 = 0) ∧ ∃ j, j < 12 ∧ p.testBit (j + q) = true := by
  unfold rowsOf at h
  rw [tb_land, Bool.and_eq_true] at h
  refine ⟨rowM_tb q h.2, ?_⟩
  have h0 : ∀ q, p.testBit q = true → ∃ j, j < 1 ∧ p.testBit (1 * j + q) = true :=
    fun q hq => ⟨0, by norm_num, by simpa using hq⟩
  have h1 := orS_ex 1 p _ 1 6 h0
  have h2 := orS_ex 1 p _ _ 3 h1
  have h3 := orS_ex 1 p _ _ 1 h2
  have h4 := orS_ex 1 p _ _ 1 h3
  obtain ⟨j, hj, hp⟩ := h4 q h.1
  exact ⟨j, by omega, by simpa using hp⟩

theorem colsOf_tb (p q : ℕ) (h : (colsOf p).testBit q = true) :
    q < 12 ∧ ∃ j, j < 16 ∧ p.testBit (12 * j + q) = true := by
  unfold colsOf at h
  rw [tb_land, Bool.and_eq_true, tb4095, decide_eq_true_eq] at h
  refine ⟨h.2, ?_⟩
  have h0 : ∀ q, p.testBit q = true → ∃ j, j < 1 ∧ p.testBit (12 * j + q) = true :=
    fun q hq => ⟨0, by norm_num, by simpa using hq⟩
  have h1 := orS_ex 12 p _ 1 8 h0
  have h2 := orS_ex 12 p _ _ 4 h1
  have h3 := orS_ex 12 p _ _ 2 h2
  have h4 := orS_ex 12 p _ _ 1 h3
  obtain ⟨j, hj, hp⟩ := h4 q h.1
  exact ⟨j, by omega, hp⟩

theorem hullC_spec (p : ℕ) (hp : ∀ q, p.testBit q = true → q < 144) (q : ℕ)
    (h : (hullC p).testBit q = true) :
    q < 144 ∧ ∃ i e', i < 12 ∧ e' < 12 ∧ p.testBit (12 * (q / 12) + i) = true ∧
      p.testBit (12 * e' + q % 12) = true := by
  unfold hullC at h
  rw [tb_land, Bool.and_eq_true] at h
  obtain ⟨hR, hC⟩ := h
  have r0 : ∀ q, (rowsOf p).testBit q = true →
      ∃ j, j < 1 ∧ 1 * j ≤ q ∧ (rowsOf p).testBit (q - 1 * j) = true :=
    fun q hq => ⟨0, by norm_num, by omega, by simpa using hq⟩
  have r1 := orSL_ex 1 (rowsOf p) _ 1 6 r0
  have r2 := orSL_ex 1 (rowsOf p) _ _ 3 r1
  have r3 := orSL_ex 1 (rowsOf p) _ _ 1 r2
  have r4 := orSL_ex 1 (rowsOf p) _ _ 1 r3
  obtain ⟨j, hj, hjq, hr⟩ := r4 q hR
  obtain ⟨⟨hb, hm⟩, i, hi, hpi⟩ := rowsOf_tb p _ hr
  have c0 : ∀ q, (colsOf p).testBit q = true →
      ∃ j, j < 1 ∧ 12 * j ≤ q ∧ (colsOf p).testBit (q - 12 * j) = true :=
    fun q hq => ⟨0, by norm_num, by omega, by simpa using hq⟩
  have c1 := orSL_ex 12 (colsOf p) _ 1 8 c0
  have c2 := orSL_ex 12 (colsOf p) _ _ 4 c1
  have c3 := orSL_ex 12 (colsOf p) _ _ 2 c2
  have c4 := orSL_ex 12 (colsOf p) _ _ 1 c3
  obtain ⟨j', hj', hjq', hc⟩ := c4 q hC
  obtain ⟨hlt, e', he', hpe⟩ := colsOf_tb p _ hc
  have e1 : i + (q - 1 * j) = 12 * (q / 12) + i := by omega
  have e2 : q - 12 * j' = q % 12 := by omega
  rw [e1] at hpi
  rw [e2] at hpe
  have hb' := hp _ hpe
  exact ⟨by omega, i, e', hi, by omega, hpi, hpe⟩

theorem hull_spec (p q : ℕ) (h : (hull p).testBit q = true) :
    q < 144 ∧ ∃ i e', i < 12 ∧ e' < 12 ∧ p.testBit (12 * (q / 12) + i) = true ∧
      p.testBit (12 * e' + q % 12) = true := by
  have hp : ∀ q, (Nat.land p full).testBit q = true → q < 144 := by
    intro q hq
    rw [tb_land, full_tb, Bool.and_eq_true, decide_eq_true_eq] at hq
    exact hq.2
  obtain ⟨h1, i, e', hi, he, ha, hb⟩ := hullC_spec _ hp q h
  rw [tb_land, Bool.and_eq_true] at ha hb
  exact ⟨h1, i, e', hi, he, ha.1, hb.1⟩

def tw : List ℕ → ℕ → ℕ → ℕ
  | [], _, t => t
  | a :: l, o, t => tw l (Nat.lor o a) (Nat.lor t (Nat.land o a))

def priv (t a : ℕ) : ℕ := hull (Nat.land a (Nat.xor t full))

def hullsOK (t : ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | a :: l, acc => Nat.beq (Nat.land (priv t a) a) (priv t a) &&
      (Nat.beq (Nat.land acc (priv t a)) 0 && hullsOK t l (Nat.lor acc (priv t a)))

def avOK1 (as : List ℕ) : Bool := hullsOK (tw as 0 0) as 0

def rectOK1 (l : List ℕ) : Bool := avOK1 (l.map rectW)

def IsRect (R : ℕ → Prop) : Prop :=
  ∀ e i e' i' : ℕ, e < 12 → i < 12 → e' < 12 → i' < 12 →
    R (12 * e + i) → R (12 * e' + i') → R (12 * e + i')

def Part (zs : List ((ℕ → Prop) × ℕ)) : Prop :=
  (∀ z ∈ zs, IsRect z.1) ∧
  (∀ z ∈ zs, ∀ q, z.1 q → q < 144) ∧
  (zs.Pairwise (fun z z' => ∀ q, z.1 q → z'.1 q → False)) ∧
  (∀ q, q < 144 → ∃ z ∈ zs, z.1 q) ∧
  (∀ z ∈ zs, ∀ q, z.1 q → z.2.testBit q = true)

theorem Part.rect {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    ∀ z ∈ zs, IsRect z.1 := h.1

theorem Part.disj {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    zs.Pairwise (fun z z' => ∀ q, z.1 q → z'.1 q → False) := h.2.2.1

theorem Part.cov {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    ∀ q, q < 144 → ∃ z ∈ zs, z.1 q := h.2.2.2.1

theorem Part.sub {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    ∀ z ∈ zs, ∀ q, z.1 q → z.2.testBit q = true := h.2.2.2.2


theorem pw_forall {α : Type} {R : α → α → Prop} (hs : ∀ a b, R a b → R b a) :
    ∀ l : List α, l.Pairwise R → ∀ a ∈ l, ∀ b ∈ l, a ≠ b → R a b := by
  intro l
  induction l with
  | nil => intro _ a ha; simp at ha
  | cons x l ih =>
    intro h a ha b hb hab
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp ha with ha' | ha'
    · rcases List.mem_cons.mp hb with hb' | hb'
      · exact absurd (ha'.trans hb'.symm) hab
      · rw [ha']; exact h.1 b hb'
    · rcases List.mem_cons.mp hb with hb' | hb'
      · rw [hb']; exact hs _ _ (h.1 a ha')
      · exact ih h.2 a ha' b hb' hab

theorem tw_spec (q : ℕ) : ∀ (as : List ℕ) (o t : ℕ), (tw as o t).testBit q = false →
    t.testBit q = false ∧ (o.testBit q = true → ∀ a ∈ as, a.testBit q = false) ∧
    as.Pairwise (fun a b => ¬ (a.testBit q = true ∧ b.testBit q = true)) := by
  intro as
  induction as with
  | nil => intro o t h; exact ⟨h, fun _ a ha => by simp at ha, List.Pairwise.nil⟩
  | cons a l ih =>
    intro o t h
    obtain ⟨h1, h2, h3⟩ := ih (Nat.lor o a) (Nat.lor t (Nat.land o a)) h
    rw [tb_lor, Bool.or_eq_false_iff, tb_land] at h1
    refine ⟨h1.1, ?_, ?_⟩
    · intro ho b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · have h4 := h1.2
        rw [ho] at h4
        simpa using h4
      · exact h2 (by rw [tb_lor, ho]; rfl) b hb
    · refine List.pairwise_cons.mpr ⟨?_, h3⟩
      intro b hb hab
      have h4 := h2 (by rw [tb_lor, hab.1]; simp) b hb
      rw [h4] at hab
      exact Bool.noConfusion hab.2

theorem priv_in {zs : List ((ℕ → Prop) × ℕ)} (hP : Part zs) : ∀ z ∈ zs, ∀ q,
    (priv (tw (zs.map Prod.snd) 0 0) z.2).testBit q = true → z.1 q := by
  intro z hz q hq
  obtain ⟨hq144, i, e', hi, he', ha, hb⟩ := hull_spec _ q hq
  have key : ∀ x, x < 144 →
      (Nat.land z.2 (Nat.xor (tw (zs.map Prod.snd) 0 0) full)).testBit x = true → z.1 x := by
    intro x hx hbit
    rw [tb_land, tb_xor, full_tb, Bool.and_eq_true] at hbit
    obtain ⟨hzx, ht⟩ := hbit
    have ht' : (tw (zs.map Prod.snd) 0 0).testBit x = false := by simpa [hx] using ht
    obtain ⟨_, _, hpw⟩ := tw_spec x _ 0 0 ht'
    rw [List.pairwise_map] at hpw
    obtain ⟨z', hz', hzq⟩ := hP.cov x hx
    by_cases hzz : z' = z
    · rw [← hzz]; exact hzq
    · exfalso
      exact pw_forall (fun a b h h' => h ⟨h'.2, h'.1⟩) zs hpw z' hz' z hz hzz
        ⟨hP.sub z' hz' x hzq, hzx⟩
  have h1 := key _ (by omega) ha
  have h2 := key _ (by omega) hb
  have h3 := hP.rect z hz (q / 12) i e' (q % 12) (by omega) hi he' (Nat.mod_lt _ (by norm_num))
    h1 h2
  rwa [Nat.div_add_mod] at h3

theorem hullsOK_sound (t : ℕ) : ∀ (zs : List ((ℕ → Prop) × ℕ)) (acc : ℕ),
    (∀ z ∈ zs, ∀ q, (priv t z.2).testBit q = true → z.1 q) →
    (∀ z ∈ zs, ∀ q, z.1 q → z.2.testBit q = true) →
    zs.Pairwise (fun z z' => ∀ q, z.1 q → z'.1 q → False) →
    (∀ q, acc.testBit q = true → ∀ z ∈ zs, ¬ z.1 q) →
    hullsOK t (zs.map Prod.snd) acc = true := by
  intro zs
  induction zs with
  | nil => intros; rfl
  | cons z zs ih =>
    intro acc hh hs hd ha
    rw [List.pairwise_cons] at hd
    have hz := hh z List.mem_cons_self
    have e1 := land_sub _ _ (fun q hq => hs z List.mem_cons_self q (hz q hq))
    have e2 := land_disj acc (priv t z.2) (fun q h1 h2 => ha q h1 z List.mem_cons_self (hz q h2))
    have e3 := ih (Nat.lor acc (priv t z.2)) (fun z' hz' => hh z' (List.mem_cons_of_mem _ hz'))
      (fun z' hz' => hs z' (List.mem_cons_of_mem _ hz')) hd.2 (fun q hq z' hz' hz'q => by
        rw [tb_lor, Bool.or_eq_true] at hq
        rcases hq with hq | hq
        · exact ha q hq z' (List.mem_cons_of_mem _ hz') hz'q
        · exact hd.1 z' hz' q (hz q hq) hz'q)
    show (Nat.beq (Nat.land (priv t z.2) z.2) (priv t z.2) &&
      (Nat.beq (Nat.land acc (priv t z.2)) 0 &&
        hullsOK t (zs.map Prod.snd) (Nat.lor acc (priv t z.2)))) = true
    rw [e1, e2, e3, Nat.beq_refl]
    rfl

theorem avOK1_sound {zs : List ((ℕ → Prop) × ℕ)} (hP : Part zs) :
    avOK1 (zs.map Prod.snd) = true :=
  hullsOK_sound _ zs 0 (priv_in hP) hP.sub hP.disj (fun q hq => by simp at hq)

end PackedRect

def witnessWord (w : (Nat × Nat × Nat)) : Nat := w.1

def essentialB (mask target : Nat) (stock : List Nat) (entry : (Nat × Nat × Nat)) : Bool :=
  let (w,p,n) := entry
  mask.testBit p && mask.testBit n && target.testBit p && !target.testBit n &&
    (w.testBit p != w.testBit n) &&
    stock.all (fun x => x == w || x.testBit p == x.testBit n)

theorem essentialRequired {stock : List Nat} {entry : (Nat × Nat × Nat)} {S : Finset Nat} {k t : Nat}
    (ok : essentialB mask target stock entry = true)
    (sub : ∀ w ∈ S, w ∈ stock) (live : LiveWord mask target k t S) :
    witnessWord entry ∈ S := by
  obtain ⟨w,p,n⟩ := entry
  simp only [essentialB, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨mp,mn⟩,tp⟩,tn⟩,unequal⟩,rest⟩ := ok
  by_contra no
  have all : ∀ x ∈ S, AgreesAt p n x := by
    intro x hx
    have h := List.all_eq_true.mp rest x (sub x hx)
    have hw : x ≠ w := fun e => no (by simpa [witnessWord, e] using hx)
    simpa [hw, AgreesAt] using h
  have agree := liveAgrees live (mp.trans mn.symm) all
  have falseBit : target.testBit n = false := by simpa using tn
  simp [AgreesAt, tp, falseBit] at agree

theorem essentialWordsIn {stock : List Nat} {witnesses : List (Nat × Nat × Nat)} {S : Finset Nat} {k t : Nat}
    (ok : witnesses.all (essentialB mask target stock) = true)
    (sub : ∀ w ∈ S, w ∈ stock) (live : LiveWord mask target k t S) :
    (witnesses.map witnessWord).toFinset ⊆ S := by
  intro w hw
  obtain ⟨entry, mem, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
  exact essentialRequired (List.all_eq_true.mp ok entry mem) sub live

theorem essentialLift {stock cutStock : List Nat} {witnesses : List (Nat × Nat × Nat)} {minimum cut prior : Nat}
    (proper : properWord mask target)
    (masked : ∀ w ∈ stock, Masked mask w)
    (ok : witnesses.all (essentialB mask target stock) = true)
    (submask : mask &&& cut = cut)
    (cutProper : properWord cut (target &&& cut))
    (supplies : ∀ w ∈ stock, AvailableWord cut cutStock (w &&& cut))
    (known : Lower cut cutStock (target &&& cut) prior)
    (bound : minimum ≤ prior + (flatSet cut (witnesses.map witnessWord).toFinset).card) :
    Lower mask stock target minimum := by
  intro values build hit
  obtain ⟨k,t,S,hk,live,sub⟩ := extractWordLive masked build hit proper
  have subW := essentialWordsIn ok sub live
  have subFlat : flatSet cut (witnesses.map witnessWord).toFinset ⊆ flatSet cut S :=
    Finset.filter_subset_filter _ subW
  have card := Finset.card_le_card subFlat
  have pf : ¬maskedFlat cut target := by simpa [maskedFlat, properWord] using cutProper
  obtain ⟨n, budget, built⟩ := maskedBuild live cut submask pf
  have starts : ∀ w ∈ projectedStock cut S, AvailableWord cut cutStock w := by
    intro w hw
    simp only [projectedStock, visibleWords, Finset.mem_insert, Finset.mem_image] at hw
    rcases hw with rfl | rfl | ⟨x,hx,rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact supplies _ (sub _ hx)
  obtain ⟨ys,len,built',out⟩ := buildableWords built starts
  have lower := known ys built' out
  omega

def unpackWitnesses (stock : List Nat) (codes : List Nat) : List (Nat × Nat × Nat) :=
  List.rec [] (fun code _ rest =>
    (stock.getD (code >>> 18) 0, (code >>> 9) &&& 511, code &&& 511) :: rest) codes

def DagAuto (mask goal : Nat) (select : Fin rows → Fin rows) : Prop :=
  Function.Surjective select ∧ relabel select mask = mask ∧ relabel select goal = goal


def mixStep (m : (List (Nat × Nat) × List (Nat × Nat))) (w : Nat) : Nat :=
  let left := List.rec 0 (fun (part,n) _ acc => ((w &&& part) <<< n) ||| acc) m.1
  let right := List.rec 0 (fun (part,n) _ acc => ((w &&& part) >>> n) ||| acc) m.2
  left ||| right

def BitLinear (f : Nat → Nat) : Prop :=
  ∀ w i, (f w).testBit i = true ↔ ∃ j, w.testBit j = true ∧ (f (2 ^ j)).testBit i = true

theorem bitLinearZero : BitLinear (fun _ => 0) := by
  simp [BitLinear]

theorem bitLinearOr {f g : Nat → Nat} (hf : BitLinear f) (hg : BitLinear g) :
    BitLinear (fun w => f w ||| g w) := by
  intro w i
  change ((f w ||| g w).testBit i = true) ↔ _
  simp only [Nat.testBit_or, Bool.or_eq_true]
  rw [hf w i, hg w i]
  constructor
  · rintro (⟨j,hw,hj⟩ | ⟨j,hw,hj⟩)
    · exact ⟨j,hw,Or.inl hj⟩
    · exact ⟨j,hw,Or.inr hj⟩
  · rintro ⟨j,hw,hj | hj⟩
    · exact Or.inl ⟨j,hw,hj⟩
    · exact Or.inr ⟨j,hw,hj⟩

theorem bitLinearLeft (mask n : Nat) : BitLinear (fun w => (w &&& mask) <<< n) := by
  intro w i
  simp only [Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_two_pow,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h, hw, hm⟩
    exact ⟨i-n,hw,h,rfl,hm⟩
  · rintro ⟨j,hw,h,rfl,hm⟩
    exact ⟨h,hw,hm⟩

theorem bitLinearRight (mask n : Nat) : BitLinear (fun w => (w &&& mask) >>> n) := by
  intro w i
  simp only [Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_two_pow,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hw,hm⟩
    exact ⟨n+i,hw,rfl,hm⟩
  · rintro ⟨j,hw,rfl,hm⟩
    exact ⟨hw,hm⟩

theorem mixStepLinear (move : (List (Nat × Nat) × List (Nat × Nat))) : BitLinear (mixStep move) := by
  obtain ⟨left, right⟩ := move
  unfold mixStep
  apply bitLinearOr
  · induction left with
    | nil => exact bitLinearZero
    | cons entry rest ih =>
      obtain ⟨part, count⟩ := entry
      exact bitLinearOr (bitLinearLeft part count) ih
  · induction right with
    | nil => exact bitLinearZero
    | cons entry rest ih =>
      obtain ⟨part, count⟩ := entry
      exact bitLinearOr (bitLinearRight part count) ih

def mixMove (move : (List (List (Nat × Nat) × List (Nat × Nat)))) (w : Nat) : Nat :=
  (List.rec (motive := fun _ => Nat → Nat) id
    (fun step _ next w => next (mixStep step w)) move) w

theorem bitLinearId : BitLinear id := by
  intro w i
  change w.testBit i = true ↔ ∃ j, w.testBit j = true ∧ (2 ^ j).testBit i = true
  simp [Nat.testBit_two_pow]

theorem bitLinearComp {f g : Nat → Nat} (hf : BitLinear f) (hg : BitLinear g) :
    BitLinear (fun w => f (g w)) := by
  intro w i
  change (f (g w)).testBit i = true ↔ ∃ j, w.testBit j = true ∧ (f (g (2 ^ j))).testBit i = true
  rw [hf]
  constructor
  · rintro ⟨j,gj,fj⟩
    obtain ⟨k,wk,gk⟩ := (hg w j).mp gj
    exact ⟨k,wk,(hf (g (2^k)) i).mpr ⟨j,gk,fj⟩⟩
  · rintro ⟨j,wj,h⟩
    obtain ⟨k,gk,fk⟩ := (hf (g (2^j)) i).mp h
    exact ⟨k,(hg w k).mpr ⟨j,wj,gk⟩,fk⟩

theorem mixMoveLinear (move : (List (List (Nat × Nat) × List (Nat × Nat)))) : BitLinear (mixMove move) := by
  induction move with
  | nil => exact bitLinearId
  | cons op ops ih =>
    change BitLinear (fun w => mixMove ops (mixStep op w))
    exact bitLinearComp ih (mixStepLinear op)

def permuteAxes (axes : List Nat) (offset row : Nat) : Nat :=
  offset ^^^ (List.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun j _ next i => (if row.testBit i then 1 <<< j else 0) ||| next (i + 1)) axes) 0

theorem relabelLinear (select : Fin rows → Fin rows) : BitLinear (relabel select) := by
  intro w i
  by_cases inside : i < rows
  · let ii : Fin rows := ⟨i,inside⟩
    change (relabel select w).testBit ii.val = true ↔ _
    rw [relabelBit]
    constructor
    · intro h
      refine ⟨(select ii).val,h,?_⟩
      change (relabel select (2 ^ (select ii).val)).testBit ii.val = true
      rw [relabelBit, Nat.testBit_two_pow]
      simp
    · rintro ⟨j,h,bit⟩
      change (relabel select (2^j)).testBit ii.val = true at bit
      rw [relabelBit, Nat.testBit_two_pow, decide_eq_true_eq] at bit
      exact bit ▸ h
  · rw [relabelOutside _ _ _ (Nat.le_of_not_gt inside)]
    simp [relabelOutside _ _ _ (Nat.le_of_not_gt inside)]

theorem wordMoveAgreement {select : Fin rows → Fin rows} {mask : Nat} {move : (List (List (Nat × Nat) × List (Nat × Nat)))}
    (bounded : Masked (fullMask rows) mask)
    (basis : ∀ i : Fin rows, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = relabel select (2 ^ i.val))
    {w : Nat} (masked : Masked mask w) : mixMove move w = relabel select w := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [mixMoveLinear, relabelLinear]
  have source {j : Nat} (bit : w.testBit j = true) :
      mixMove move (2^j) = relabel select (2^j) := by
    have m : mask.testBit j = true := by
      have eq := congrArg (fun x : Nat => x.testBit j) masked
      simpa [Nat.testBit_and, bit] using eq
    have within : j < rows := by
      have eq := congrArg (fun x : Nat => x.testBit j) bounded
      simpa [Nat.testBit_and, fullMask, Nat.testBit_two_pow_sub_one, m] using eq
    exact basis ⟨j,within⟩ m
  constructor <;> rintro ⟨j,hj,hi⟩
  · exact ⟨j,hj,by rwa [← source hj]⟩
  · exact ⟨j,hj,by rwa [source hj]⟩

theorem relabelBasis {select inverse : Fin rows → Fin rows}
    (left : ∀ i, inverse (select i) = i) :
    ∀ j : Fin rows, select (inverse j) = j →
      relabel select (2 ^ j.val) = 2 ^ (inverse j).val := by
  intro j right
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i < rows
  · let pos : Fin rows := ⟨i,inside⟩
    change (relabel select (2 ^ j.val)).testBit pos.val = _
    rw [relabelBit, Nat.testBit_two_pow, Nat.testBit_two_pow]
    apply (Bool.eq_iff_iff).mpr
    simp only [decide_eq_true_eq]
    constructor
    · intro eq
      have e : j = select pos := Fin.ext eq
      rw [e,left]
    · intro eq
      have hp : inverse j = pos := Fin.ext eq
      rw [← hp, right]
  · rw [relabelOutside _ _ _ (Nat.le_of_not_gt inside), Nat.testBit_two_pow]
    have ne : (inverse j).val ≠ i := by have := (inverse j).isLt; omega
    simp [ne]

theorem dagAutoFromMove {select inverse : Fin rows → Fin rows} {mask goal : Nat} {move : (List (List (Nat × Nat) × List (Nat × Nat)))}
    (left : ∀ i, inverse (select i) = i)
    (right : ∀ i, select (inverse i) = i)
    (bm : Masked (fullMask rows) mask)
    (gm : Masked mask goal)
    (basis : ∀ i : Fin rows, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = 2 ^ (inverse i).val)
    (sameMask : mixMove move mask = mask) (sameGoal : mixMove move goal = goal) :
    DagAuto mask goal select ∧ ∀ w, Masked mask w → mixMove move w = relabel select w := by
  have agree {w : Nat} (hw : Masked mask w) : mixMove move w = relabel select w :=
    wordMoveAgreement bm (fun i h => (basis i h).trans (relabelBasis left i (right i)).symm) hw
  exact ⟨⟨fun i => ⟨inverse i,right i⟩,(agree (by simp [Masked])).symm.trans sameMask,
    (agree gm).symm.trans sameGoal⟩,fun _ h => agree h⟩

theorem maskedBelow {mask w : Nat} (bm : Masked (fullMask rows) mask)
    (bw : Masked mask w) : Masked (fullMask rows) w := by
  unfold Masked at *
  rw [← bw, Nat.land_assoc, bm, bw]

theorem liveMaskedImage {mask goal : Nat} {select : Fin rows → Fin rows}
    (auto : DagAuto mask goal select) (maskBounds : Masked (fullMask rows) mask)
    {k t : Nat} {S : Finset Nat} (live : LiveWord mask goal k t S)
    (masked : ∀ w ∈ S, Masked mask w) :
    LiveWord mask goal k t (S.image (relabel select)) := by
  let f := relabel select
  have hmask : f mask = mask := auto.2.1
  have inj {a b : Nat} (ma : Masked mask a) (mb : Masked mask b) :
      f a = f b → a = b :=
    relabelInj select auto.1 (maskedBelow maskBounds ma) (maskedBelow maskBounds mb)
  have proper {a : Nat} (ma : Masked mask a) (ha : properWord mask a) :
      properWord mask (f a) := by
    exact ⟨fun eq => ha.1 (inj ma (by simp [Masked]) (eq.trans (relabelZero select).symm)),
      fun eq => ha.2 (inj ma (by simp [Masked]) (eq.trans hmask.symm))⟩
  have freshImage {S : Finset Nat} {v : Nat} (hv : v ∉ S) (mv : Masked mask v)
      (ms : ∀ w ∈ S, Masked mask w) : f v ∉ S.image f := by
    intro hw
    obtain ⟨w,hs,eq⟩ := Finset.mem_image.mp hw
    exact hv (inj (ms w hs) mv eq ▸ hs)
  induction live using LiveWord.ind with
  | stop hp =>
    rw [Finset.image_singleton, auto.2.2]
    exact LiveWord.stop hp
  | @unary k t U a ha fresh tail ih =>
    let v := mask ^^^ a
    have ma := masked a (Finset.mem_insert_self ..)
    have mv : Masked mask v := by
      apply maskedGate (bank := [a]) (by simpa using ma)
      exact Or.inl ⟨a, Or.inr (Or.inr (by simp)), rfl⟩
    have hnew : ∀ w ∈ insert v U, Masked mask w := by
      intro w h
      rcases Finset.mem_insert.mp h with rfl | hU
      · exact mv
      · exact masked _ (Finset.mem_insert_of_mem hU)
    have fve : f v = mask ^^^ f a := by
      change relabel select (mask ^^^ a) = _
      rw [relabelXor, auto.2.1]
    have ht := ih hnew
    have hf := freshImage fresh mv masked
    change LiveWord mask goal (k+1) (t+1) ((insert a U).image f)
    rw [Finset.image_insert] at ht hf
    change LiveWord mask goal k t (insert (f v) (U.image f)) at ht
    rw [fve] at ht hf
    rw [Finset.image_insert]
    exact LiveWord.unary (proper ma ha) hf ht
  | @binary k t U a b op pa pb ab fresh tail ih =>
    let v := binWord op a b
    have ma := masked a (Finset.mem_insert_self ..)
    have mb := masked b (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
    have mv : Masked mask v := by
      apply maskedGate (bank := [a,b]) (by simpa using And.intro ma mb)
      exact Or.inr ⟨a,b,Or.inr (Or.inr (by simp)),Or.inr (Or.inr (by simp)),by
        cases op <;> simp [v, binWord]⟩
    have hnew : ∀ w ∈ insert v U, Masked mask w := by
      intro w h
      rcases Finset.mem_insert.mp h with rfl | hU
      · exact mv
      · exact masked _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU))
    have fve : f v = binWord op (f a) (f b) := by
      cases op
      · exact relabelAnd ..
      · exact relabelOr ..
    have ht := ih hnew
    have hf := freshImage fresh mv masked
    change LiveWord mask goal (k+1) t ((insert a (insert b U)).image f)
    rw [Finset.image_insert] at ht
    change LiveWord mask goal k t (insert (f v) (U.image f)) at ht
    rw [fve] at ht
    rw [Finset.image_insert, Finset.image_insert, fve] at hf
    rw [Finset.image_insert, Finset.image_insert]
    exact LiveWord.binary (proper ma pa) (proper mb pb) (fun h => ab (inj ma mb h)) hf ht

def dagMoveWords (m : (List (List (Nat × Nat) × List (Nat × Nat)))) (ws : List Nat) : List Nat :=
  List.rec [] (fun w _ next => insertWord (mixMove m w) next) ws

theorem dagMoveSet {m : (List (List (Nat × Nat) × List (Nat × Nat)))} {ws : List Nat} {select : Fin rows → Fin rows}
    (agree : ∀ w ∈ ws, mixMove m w = relabel select w) :
    (dagMoveWords m ws).toFinset = ws.toFinset.image (relabel select) := by
  induction ws with
  | nil => simp [dagMoveWords]
  | cons w ws ih =>
    change (insertWord (mixMove m w) (dagMoveWords m ws)).toFinset = _
    rw [insertWordSet, ih (fun w hw => agree _ (List.mem_cons_of_mem _ hw)),
      agree _ List.mem_cons_self, List.toFinset_cons, Finset.image_insert]

def chartRow (chart : ({ rows : List Nat // rows.length = 24 })) (i : Nat) : Nat :=
  chart.val.getD i 0

def chartBits (w : Nat) (rows : List Nat) : Nat :=
  List.rec 0 (fun r _ packed => ((w >>> r) &&& 1) ||| (packed <<< 1)) rows

theorem chartBitsBit (w : Nat) (rows : List Nat) (i : Nat) (hi : i < rows.length) :
    (chartBits w rows).testBit i = w.testBit (rows.getD i 0) := by
  induction rows generalizing i with
  | nil => simp at hi
  | cons row rows ih =>
    change (((w >>> row) &&& 1) ||| (chartBits w rows <<< 1)).testBit i = _
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp
    | succ i =>
      have lt : i < rows.length := by simpa using hi
      simp [ih i lt, Nat.testBit_succ]

def chartWord (chart : ({ rows : List Nat // rows.length = 24 })) (w : Nat) : Nat := chartBits w chart.val

def ChartOK (goal : Nat) (chart : ({ rows : List Nat // rows.length = 24 })) : Prop :=
  (∀ i : Fin 12, goal.testBit (chartRow chart i.val) = true) ∧
  (∀ i : Fin 12, goal.testBit (chartRow chart (12+i.val)) = false)

def chartCheck (goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 })) : Bool :=
  chart.all fun c => @decide (ChartOK goal c) (by unfold ChartOK; infer_instance)

theorem chartOfCheck {goal : Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    (ok : chartCheck goal chart = true) (c : ({ rows : List Nat // rows.length = 24 })) (eq : chart = some c) :
    ChartOK goal c := by
  subst chart
  unfold ChartOK
  exact of_decide_eq_true ok

theorem chartWordBit (chart : ({ rows : List Nat // rows.length = 24 })) (w : Nat) {i : Nat} (hi : i < 24) :
    (chartWord chart w).testBit i = w.testBit (chartRow chart i) := by
  exact chartBitsBit w chart.val i (by rw [chart.property]; exact hi)

theorem chartPos {goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} (ok : ChartOK goal chart) {i : Nat} (hi : i < 12) :
    goal.testBit (chartRow chart i) = true := ok.1 ⟨i,hi⟩

theorem chartNeg {goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} (ok : ChartOK goal chart) {i : Nat} (hi : i < 12) :
    goal.testBit (chartRow chart (12+i)) = false := ok.2 ⟨i,hi⟩

theorem chartRectangles {goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} {ws : List Nat}
    (ok : ChartOK goal chart) (nd : ws.Nodup) (kw : KWPartition goal ws.toFinset) :
    PackedRect.rectOK1 (ws.map (chartWord chart)) = true := by
  obtain ⟨f, good, rectangle⟩ := kw
  let label := fun p n => f (chartRow chart p) (chartRow chart (12+n))
  let part := fun w => ((fun q : Nat => q < 144 ∧ label (q/12) (q % 12) = w),
    PackedRect.rectW (chartWord chart w))
  have partition : PackedRect.Part (ws.map part) := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro z hz
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
      intro p n p' n' hp hn hp' hn' h h'
      have divmod (a b : Nat) (lt : b < 12) :
          (12*a+b)/12 = a ∧ (12*a+b)%12 = b := by omega
      have h1 := h.2
      have h2 := h'.2
      rw [(divmod p n hn).1, (divmod p n hn).2] at h1
      rw [(divmod p' n' hn').1, (divmod p' n' hn').2] at h2
      refine ⟨by omega,?_⟩
      rw [(divmod p n' hn').1, (divmod p n' hn').2]
      exact (rectangle _ _ _ _ (chartPos ok hp) (chartPos ok hp') (chartNeg ok hn)
        (chartNeg ok hn') (h1.trans h2.symm)).trans h1
    · intro z hz q hq
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
      exact hq.1
    · rw [List.pairwise_map]
      exact List.Pairwise.imp (fun hne q h1 h2 => hne (h1.2.symm.trans h2.2)) nd
    · intro q hq
      have member := (good _ _ (chartPos ok (show q/12 < 12 by omega))
        (chartNeg ok (Nat.mod_lt q (by decide : 0 < 12)))).1
      exact ⟨_, List.mem_map.mpr ⟨_,List.mem_toFinset.mp member,rfl⟩,hq,rfl⟩
    · intro z hz q hq
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
      obtain ⟨bound, same⟩ := hq
      have hp : q/12 < 12 := by omega
      have hn : q % 12 < 12 := Nat.mod_lt _ (by decide)
      have h := (good _ _ (chartPos ok hp) (chartNeg ok hn)).2
      change (label (q/12) (q % 12)).testBit (chartRow chart (q/12)) = true ∧
        (label (q/12) (q % 12)).testBit (chartRow chart (12+q % 12)) = false at h
      rw [same] at h
      have bit := PackedRect.rectW_tb (chartWord chart w) (q/12) (q % 12) hp hn
        ((chartWordBit chart w (by omega)).trans h.1)
        ((chartWordBit chart w (by omega)).trans h.2)
      rwa [Nat.div_add_mod] at bit
  have hw := PackedRect.avOK1_sound partition
  simpa only [PackedRect.rectOK1, List.map_map, Function.comp_def, part] using hw

theorem tightChart {goal mask : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} {ws : List Nat} {fuel : Nat}
    (ok : ChartOK goal chart) (tight : ws.length = fuel + 1)
    (viable : WordViable mask goal (fuel,ws,[])) : PackedRect.rectOK1 (ws.map (chartWord chart)) = true := by
  obtain ⟨nd,k,t,cap,live⟩ := viable
  change k ≤ fuel at cap
  have card := (liveWordSize live).2
  rw [List.toFinset_card_of_nodup nd] at card
  change (ws : List Nat).length + t ≤ k + 1 at card
  have ht : t = 0 := by omega
  have hk : ws.toFinset.card = k + 1 := by
    have q : ws.toFinset.card = ws.length := List.toFinset_card_of_nodup nd
    omega
  subst t
  exact chartRectangles ok nd (kwFromLive live hk)

def dagForceWord {α : Type} (word : Nat) (cont : Nat → α) : α :=
  Nat.rec (cont 0) (fun k _ => cont (k + 1)) word

theorem dagForceWordEq {α : Type} (word : Nat) (cont : Nat → α) :
    dagForceWord word cont = cont word := by cases word <;> rfl

def dagForceWords (words : List Nat) (cont : List Nat → Bool) : Bool :=
  (List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun k => k [])
    (fun w _ next k => dagForceWord w (fun v => next (fun rest => k (v :: rest)))) words) cont

theorem dagForceWordsEq (words : List Nat) (cont : List Nat → Bool) :
    dagForceWords words cont = cont words := by
  induction words generalizing cont with
  | nil => rfl
  | cons w ws ih =>
    change dagForceWord w (fun v => dagForceWords ws (fun rest => cont (v :: rest))) = _
    rw [dagForceWordEq, ih]

def dagBoundCloses (target : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (bound : (Nat × List Nat × Nat × Nat)) : Bool :=
  let (mask, stock, lower, goal) := bound
  let (fuel, ws, history) := state
  (target &&& mask) == goal && goal != 0 && goal != mask &&
    dagForceWord (fuel - flatCount mask ws) (fun remaining =>
      if Nat.blt remaining lower then
        dagForceWords (recipeStart mask stock ws) (fun start =>
          if Nat.blt (start.length + remaining) lower then
            dagForceWords (recipeClosure mask stock history start) (fun needed =>
              if Nat.blt (needed.length + remaining) lower then
                dagForceWords (replayRecipes mask needed history.reverse stock) (fun replay =>
                  decide (replay.length + remaining < lower) &&
                    ws.all (fun w => availableB mask (replay ++ stock) (w &&& mask)))
              else false)
          else false)
      else false)

theorem dagBoundClosesEq (target : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (bound : (Nat × List Nat × Nat × Nat)) :
    dagBoundCloses target state bound = boundCloses target state bound := by
  obtain ⟨fuel, ws, history⟩ := state
  obtain ⟨mask, stock, lower, goal⟩ := bound
  simp [dagBoundCloses, boundCloses, dagForceWordsEq, dagForceWordEq, Nat.blt_eq]

def dagKnownCloses (target : Nat) (bounds : List (Nat × List Nat × Nat × Nat)) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  List.rec false (fun bound _ later => dagBoundCloses target state bound || later) bounds

theorem dagKnownClosesEq (target : Nat) (bounds : List (Nat × List Nat × Nat × Nat)) (state : (Nat × List Nat × List (Nat × Nat × Nat))) :
    dagKnownCloses target bounds state = knownCloses target bounds state := by
  induction bounds with
  | nil => rfl
  | cons bound bounds ih =>
    change (dagBoundCloses target state bound || dagKnownCloses target bounds state) =
      (boundCloses target state bound || knownCloses target bounds state)
    rw [dagBoundClosesEq, ih]


def dagAllowedRoot (witnesses : List (Nat × Nat × Nat)) (ws : List Nat) : Bool :=
  witnesses.all (fun entry => ws.contains (witnessWord entry))

def dagTrace (mask : Nat) (stock : List Nat) (fuel : Nat) (forest : (Nat → Nat × Nat))
    (i : Nat) : Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
    (fun _ previous j =>
      let (parent, token) := forest j
      if parent == 0 then
        if token < 2 ^ stock.length then some (rootState stock fuel token) else none
      else (previous (parent - 1)).bind (childState mask token)) (fuel + 1)) i

def dagRef (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))) (links : (Nat → Nat → Option (Nat × Nat))) (parent token : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  match links parent token with
  | none => false
  | some (destination, auto) =>
    Nat.blt destination count &&
      match states destination with
      | none => false
      | some saved =>
        saved.1 == state.1 &&
          if auto == 0 then saved.2.1 == state.2.1
          else match moves[auto-1]? with
               | none => false
               | some m => saved.2.1 == dagMoveWords m state.2.1

def dagPartition (directed : Bool) (ws : List Nat) : Nat → Nat → Bool :=
  List.rec
    (fun p n => Nat.beq p 0 || Nat.beq n 0)
    (fun w _ rest p n =>
      Nat.beq p 0 || Nat.beq n 0 ||
      dagForceWord (p &&& w) (fun up =>
        dagForceWord (n &&& w) (fun down =>
          rest up down &&
            dagForceWord (p ^^^ up) (fun offP =>
              dagForceWord (if directed then n else n ^^^ down) (rest offP))))) ws

theorem dagOffBits {v w : Nat} {i : Nat} (bit : (v ^^^ (v &&& w)).testBit i = true) :
    v.testBit i = true ∧ w.testBit i = false := by
  rw [Nat.testBit_xor, Nat.testBit_and] at bit
  cases hv : v.testBit i <;> cases hw : w.testBit i <;> simp [hv, hw] at bit ⊢

theorem dagPartitionSound {directed : Bool} {ws : List Nat} {positive negative : Nat}
    (fail : dagPartition directed ws positive negative = false) :
    ∃ p n, positive.testBit p = true ∧ negative.testBit n = true ∧
      ∀ w ∈ ws, if directed then w.testBit p = true → w.testBit n = true
                  else w.testBit p = w.testBit n := by
  have nonempty {w : Nat} (hn : w ≠ 0) : ∃ j, w.testBit j = true := by
    by_contra! all
    apply hn
    apply Nat.eq_of_testBit_eq
    intro i
    simp [all i]
  induction ws generalizing positive negative with
  | nil =>
    change (Nat.beq positive 0 || Nat.beq negative 0) = false at fail
    simp only [Bool.or_eq_false_iff] at fail
    obtain ⟨p,hp⟩ := nonempty (w := positive) (fun eq => by simp [eq] at fail)
    obtain ⟨n,hn⟩ := nonempty (w := negative) (fun eq => by simp [eq] at fail)
    exact ⟨p,n,hp,hn,by simp⟩
  | cons w ws ih =>
    change (Nat.beq positive 0 || Nat.beq negative 0 ||
      dagForceWord (positive &&& w) (fun up =>
        dagForceWord (negative &&& w) (fun down =>
          dagPartition directed ws up down &&
            dagForceWord (positive ^^^ up) (fun offP =>
              dagForceWord (if directed then negative else negative ^^^ down)
                (dagPartition directed ws offP))))) = false at fail
    simp only [dagForceWordEq, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at fail
    rcases fail.2 with on | off
    · obtain ⟨p,n,hp,hn,agree⟩ := ih on
      rw [Nat.testBit_and, Bool.and_eq_true] at hp hn
      refine ⟨p,n,hp.1,hn.1,?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | tail
      · simp [hp.2, hn.2]
      · exact agree _ tail
    · obtain ⟨p,n,hp,hn,agree⟩ := ih off
      have hp' := dagOffBits hp
      cases mode : directed
      · have hn' : negative.testBit n = true ∧ w.testBit n = false := by
          apply dagOffBits
          simpa [mode] using hn
        refine ⟨p,n,hp'.1,hn'.1,?_⟩
        intro a ha
        rcases List.mem_cons.mp ha with rfl | tail
        · simp [hp'.2, hn'.2]
        · simpa [mode] using agree _ tail
      · have hn' : negative.testBit n = true := by simpa [mode] using hn
        refine ⟨p,n,hp'.1,hn',?_⟩
        intro a ha
        rcases List.mem_cons.mp ha with rfl | tail
        · simp [hp'.2]
        · simpa [mode] using agree _ tail

theorem dagPartitionLive {mask goal : Nat} {ws : List Nat} {k t : Nat} {directed : Bool}
    (goalMask : Masked mask goal) (live : LiveWord mask goal k t ws.toFinset)
    (noNot : directed = true → t = 0) :
    dagPartition directed ws goal (mask ^^^ goal) = true := by
  by_contra fail
  have openPair : dagPartition directed ws goal (mask ^^^ goal) = false := by
    cases h : dagPartition directed ws goal (mask ^^^ goal) <;> simp_all
  obtain ⟨p,n,hp,hn,agree⟩ := dagPartitionSound openPair
  have pm := positiveInMask goalMask hp
  have nm : mask.testBit n = true ∧ goal.testBit n = false := by
    rw [Nat.testBit_xor] at hn
    have implied := fun ht : goal.testBit n = true => positiveInMask goalMask ht
    cases hm : mask.testBit n <;> cases ht : goal.testBit n <;> simp_all
  cases mode : directed with
  | false =>
    have same := liveAgrees live (pm.trans nm.1.symm) (fun w hw => by
      simpa [mode,AgreesAt] using agree w (List.mem_toFinset.mp hw))
    simp [AgreesAt, hp, nm.2] at same
  | true =>
    have ht := noNot mode
    subst t
    obtain ⟨w,hw,a,b⟩ := liveDirected live hp nm.2
    have same := agree w (List.mem_toFinset.mp hw)
    simp [mode, a, b] at same


def dagForceCache (tags : List (Nat × Nat)) (use : List (Nat × Nat) → Bool) : Bool :=
  (List.rec (motive := fun _ => (List (Nat × Nat) → Bool) → Bool) (fun k => k [])
    (fun tag _ next k =>
      dagForceWord tag.1 (fun up => dagForceWord tag.2 (fun down =>
        next (fun tail => k ((up,down)::tail))))) tags) use

theorem dagForceCacheEq (tags : List (Nat × Nat)) (use : List (Nat × Nat) → Bool) :
    dagForceCache tags use = use tags := by
  induction tags generalizing use with
  | nil => rfl
  | cons tag rest ih =>
    obtain ⟨a,b⟩ := tag
    change dagForceWord a (fun up => dagForceWord b (fun down =>
      dagForceCache rest (fun tail => use ((up,down)::tail)))) = _
    simp only [dagForceWordEq, ih]

def dagSignalContrast (directed : Bool) (full : Nat) (tag : (Nat × Nat)) : Nat :=
  if directed then tag.1 &&& (tag.2 ^^^ full) else tag.1 ^^^ tag.2

def dagCountStep (acc : (Nat × Nat × Nat)) (column : Nat) : (Nat × Nat × Nat) :=
  (acc.1 ||| column, acc.2.1 ||| (acc.1 &&& column), acc.2.2 ||| (acc.2.1 &&& column))

def dagCountSigns (directed : Bool) (full : Nat) (tags : List (Nat × Nat))
    (use : (Nat × Nat × Nat) → Bool) : Bool :=
  (List.rec (motive := fun _ => ((Nat × Nat × Nat) → Bool) → Bool) (fun k => k (0,0,0))
    (fun tag _ more k =>
      dagForceWord (dagSignalContrast directed full tag) (fun column =>
        more (fun acc =>
          dagForceWord (acc.1 ||| column) (fun once =>
            dagForceWord (acc.2.1 ||| (acc.1 &&& column)) (fun twice =>
              dagForceWord (acc.2.2 ||| (acc.2.1 &&& column)) (fun thrice => k (once,twice,thrice)))))))
    tags) use

theorem dagCountSignsEq (directed : Bool) (full : Nat) (tags : List (Nat × Nat))
    (use : (Nat × Nat × Nat) → Bool) : dagCountSigns directed full tags use =
    use (tags.foldr (fun tag acc => dagCountStep acc (dagSignalContrast directed full tag)) (0,0,0)) := by
  induction tags generalizing use with
  | nil => rfl
  | cons tag tags ih =>
    change dagForceWord (dagSignalContrast directed full tag) (fun column =>
      dagCountSigns directed full tags (fun acc =>
        dagForceWord (acc.1 ||| column) (fun once =>
          dagForceWord (acc.2.1 ||| (acc.1 &&& column)) (fun twice =>
            dagForceWord (acc.2.2 ||| (acc.2.1 &&& column)) (fun thrice => use (once,twice,thrice)))))) = _
    simp only [dagForceWordEq, ih]
    rfl

def dagHighest (value : Nat) : Nat :=
  (Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ offset => offset)
    (fun i next w offset =>
      let shift := 1 <<< i
      dagForceWord (w >>> shift) (fun upper =>
        if Nat.beq upper 0 then next w offset else next upper (offset+shift))) 8) value 0

def dagSampleMiss (sample : (Nat × Nat)) (full : Nat) (normal tight : (Nat × Nat × Nat))
    (x y out : (Nat × Nat)) (directed : Bool) (op keep : Nat) : List Nat :=
  let counts := if directed then tight else normal
  let dx := if keep.testBit 0 then 0 else dagSignalContrast directed full x
  let dy := if op == 2 || keep.testBit 1 then 0 else dagSignalContrast directed full y
  let rest := counts.2.2 ||| (counts.2.1 ^^^ (counts.2.1 &&& dx &&& dy)) |||
    (counts.1 ^^^ (counts.1 &&& (dx ||| dy)))
  dagForceWord ((rest ||| dagSignalContrast directed full out) ^^^ full) (fun missing =>
    if Nat.beq missing 0 then [] else [unpack sample.1 18 (dagHighest missing)])

def dagPairReject (mask goal : Nat) (directed : Bool) (ws : List Nat) (pairs : List Nat) : Bool :=
  pairs.any fun code =>
    let p := code &&& 511
    let n := code >>> 9
    goal.testBit p && mask.testBit n && !goal.testBit n &&
      ws.all (fun w => if directed then !(w.testBit p) || w.testBit n
                       else w.testBit p == w.testBit n)

theorem dagPairsOpen {mask goal : Nat} {ws : List Nat} {pairs : List Nat} {k t : Nat} {directed : Bool}
    (masked : Masked mask goal) (live : LiveWord mask goal k t ws.toFinset)
    (noNot : directed = true → t = 0) : dagPairReject mask goal directed ws pairs = false := by
  apply Bool.eq_false_iff.mpr
  intro close
  obtain ⟨code,_,check⟩ := List.any_eq_true.mp close
  simp only [Bool.and_eq_true, Bool.not_eq_true, List.all_eq_true] at check
  obtain ⟨⟨⟨hp, mn⟩, hn⟩, bank⟩ := check
  have neg : goal.testBit (code >>> 9) = false := by simpa using hn
  cases mode : directed
  · have h := liveAgrees live ((positiveInMask masked hp).trans mn.symm) (fun w hw => by
      have pair := bank _ (List.mem_toFinset.mp hw)
      simpa [mode, AgreesAt] using pair)
    simp [AgreesAt, hp, neg] at h
  · have ht := noNot mode
    subst t
    obtain ⟨word,mem,on,off⟩ := liveDirected live hp neg
    have pair := bank _ (List.mem_toFinset.mp mem)
    simp [mode,on,off] at pair

def dagLocal (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 }))
    (cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool)) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  let (fuel,ws,_) := state
  ws.length > fuel + 1 ||
    (!ws.contains goal &&
      (fuel == 0 ||
        (if ws.length == fuel + 1 then
           chart.any (fun c => !PackedRect.rectOK1 (ws.map (chartWord c)))
         else false) ||
        cut state ||
        (if ws.length == fuel + 1 then !dagPartition true ws goal (mask ^^^ goal)
         else !dagPartition false ws goal (mask ^^^ goal))))

def dagSizeFloor (n op keep : Nat) : Nat :=
  (n - (if keep.testBit 0 then 0 else 1) -
    (if op == 2 || keep.testBit 1 then 0 else 1)) + 1

def dagTooWide (n fuel token : Nat) : Bool :=
  dagSizeFloor n (token / 4 % 3) (token % 4) > (fuel-1) + 1

def valueRetains (n fuel op : Nat) : Nat :=
  let cap := (fuel-1)+1
  if op == 2 then (if n > cap then 0 else if n == cap then 1 else 2)
  else (if n > cap then 1 else if n == cap then 3 else 4)

theorem valueRetainsOK {n fuel a b op keep : Nat}
    (hb : b < 64) (ho : op < 3) (hk : keep < 4) (hu : op = 2 → keep < 2)
    (h : dagTooWide n fuel (gateToken a b op keep) = false) :
    keep < valueRetains n fuel op := by
  obtain ⟨h1,h2,_,_⟩ := gateTokenFields (a := a) hb ho hk
  simp only [dagTooWide, h1, h2, decide_eq_false_iff_not] at h
  interval_cases op <;> interval_cases keep <;> simp [dagSizeFloor, valueRetains, show (0 : Nat).testBit 0 = false by decide, show (0 : Nat).testBit 1 = false by decide, show (1 : Nat).testBit 0 = true by decide, show (1 : Nat).testBit 1 = false by decide, show (2 : Nat).testBit 0 = false by decide, show (2 : Nat).testBit 1 = true by decide, show (3 : Nat).testBit 0 = true by decide, show (3 : Nat).testBit 1 = true by decide] at * <;> split_ifs <;> omega

def dagKept (ws : List Nat) (op keep x y : Nat) : List Nat :=
  keepWord (op == 2 || keep.testBit 1) y (keepWord (keep.testBit 0) x ws)

def dagGateWord (mask op x y : Nat) : Nat :=
  if Nat.beq op 0 then x &&& y else if Nat.beq op 1 then x ||| y else mask ^^^ x

def dagDirectChild (mask : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (a b op keep x y out : Nat) : Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  let (fuel, ws, history) := state
  if fuel == 0 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b) then none
  else if out == 0 || out == mask || ws.contains out then none
  else
    some (fuel-1, insertWord out (dagKept ws op keep x y), (out,x,y) :: history)

theorem valueFresh {mask a b op keep x y out : Nat}
    {state child : Nat × List Nat × List (Nat × Nat × Nat)}
    (h : dagDirectChild mask state a b op keep x y out = some child) :
    (out == 0 || out == mask || state.2.1.contains out) = false := by
  rcases state with ⟨f,ws,history⟩
  apply Bool.eq_false_iff.mpr
  intro bad
  change (out == 0 || out == mask || ws.contains out) = true at bad
  simp [dagDirectChild] at h
  simp [h.2.1.1.1,h.2.1.1.2,h.2.1.2] at bad

theorem dagDirectChildEq {mask a b op keep : Nat} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
    (hb : b < 64) (hop : op < 3) (hk : keep < 4) :
    let x := state.2.1.getD a 0
    let y := state.2.1.getD b 0
    dagDirectChild mask state a b op keep x y (dagGateWord mask op x y) =
      childState mask (gateToken a b op keep) state := by
  obtain ⟨fuel,ws,history⟩ := state
  obtain ⟨keepEq,opEq,aEq,bEq⟩ := gateTokenFields (a := a) hb hop hk
  simp only [childState, keepEq, opEq, aEq, bEq]
  rfl


def dagTagBases (stock : List Nat) (positive negative width : Nat) : List (Nat × (Nat × Nat)) :=
  (List.rec (motive := fun _ => Nat → List (Nat × (Nat × Nat))) (fun _ => [])
    (fun w _ next i => (w, unpack positive width i, unpack negative width i) :: next (i+1)) stock) 0

def dagTagRoot (bank : List (Nat × (Nat × Nat))) (token : Nat) : List (Nat × (Nat × Nat)) :=
  (List.rec (motive := fun _ => Nat → List (Nat × (Nat × Nat))) (fun _ => [])
    (fun tag _ next k =>
      if Nat.beq (k &&& 1) 0 then next (k >>> 1) else tag :: next (k >>> 1)) bank) token

def dagTagKeep (keep : Bool) (w : Nat) (bank : List (Nat × (Nat × Nat))) : List (Nat × (Nat × Nat)) :=
  if keep then bank
  else List.rec [] (fun tag tail next => if Nat.beq tag.1 w then tail else tag :: next) bank

def dagTagInsert (tag : (Nat × (Nat × Nat))) (bank : List (Nat × (Nat × Nat))) : List (Nat × (Nat × Nat)) :=
  List.rec [tag] (fun old tail next => if Nat.ble tag.1 old.1 then tag :: old :: tail else old :: next) bank

def dagTagStep (mask full token : Nat) (bank : List (Nat × (Nat × Nat))) : List (Nat × (Nat × Nat)) :=
  let keep := token % 4
  let op := token / 4 % 3
  let x := bank.getD (token / (4*3*64)) (0,0,0)
  let y := bank.getD (token / (4*3) % 64) (0,0,0)
  let tag := (dagGateWord mask op x.1 y.1, dagGateWord full op x.2.1 y.2.1, dagGateWord full op x.2.2 y.2.2)
  dagTagInsert tag (dagTagKeep (op == 2 || keep.testBit 1) y.1 (dagTagKeep (keep.testBit 0) x.1 bank))

def dagTraceTags (mask width : Nat) (root : List (Nat × (Nat × Nat))) (fuel : Nat) (forest : (Nat → Nat × Nat))
    (i : Nat) : List (Nat × Nat) :=
  let tags := (Nat.rec (motive := fun _ => Nat → List (Nat × (Nat × Nat))) (fun _ => [])
    (fun _ previous j =>
      let (parent, token) := forest j
      if Nat.beq parent 0 then dagTagRoot root token
      else dagTagStep mask (fullMask width) token (previous (parent-1))) (fuel+1)) i
  List.rec [] (fun tag _ rest => tag.2 :: rest) tags

def dagPackWords (ws : List Nat) : Nat :=
  List.rec 0 (fun w _ tail => (w &&& fullMask 512) ||| (tail <<< 512)) ws

def dagLaneMarks (n : Nat) : Nat :=
  Nat.rec 0 (fun _ more => 1 ||| (more <<< 512)) n

def dagOmitted (a b : Nat) (left right : Bool) : Nat :=
  (if left then 0 else 1 <<< (512*a)) ||| (if right then 0 else 1 <<< (512*b))

def dagPackedPair (mask goal packed marks erased out : Nat) (directed : Bool) (pairs : List Nat) : Bool :=
  pairs.any fun code =>
    dagForceWord code (fun code =>
      dagForceWord (code &&& 511) (fun p =>
        dagForceWord (code >>> 9) (fun n =>
          let up := (packed >>> p) &&& marks
          let down := (packed >>> n) &&& marks
          let contrast := if directed then up &&& (down ^^^ marks) else up ^^^ down
          let gateOK := if directed then !out.testBit p || out.testBit n else out.testBit p == out.testBit n
          goal.testBit p && mask.testBit n && !goal.testBit n && Nat.blt p 512 && Nat.blt n 512 &&
            gateOK && Nat.beq (contrast &&& (marks ^^^ erased)) 0)))

theorem dagPackBits {ws : List Nat} {i row : Nat} (inside : i < ws.length) (width : row < 512) :
    (dagPackWords ws).testBit (512*i+row) = (ws.getD i 0).testBit row := by
  induction ws generalizing i with
  | nil => simp at inside
  | cons w ws ih =>
    change ((w &&& fullMask 512) ||| (dagPackWords ws <<< 512)).testBit (512*i+row) = _
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp [fullMask, Nat.testBit_two_pow_sub_one, width, Nat.not_le.mpr width]
    | succ i =>
      have hi : i < ws.length := by simpa using inside
      have crossed : 512 ≤ 512*i.succ+row := by omega
      have offset : 512*i.succ+row-512 = 512*i+row := by omega
      have past : ¬ 512*i.succ+row < 512 := by omega
      simp [crossed, offset, fullMask, Nat.testBit_two_pow_sub_one, past, ih hi]

theorem dagMarkBits {length i : Nat} (inside : i < length) :
    (dagLaneMarks length).testBit (512*i) = true := by
  induction length generalizing i with
  | zero => omega
  | succ length ih =>
    change (1 ||| (dagLaneMarks length <<< 512)).testBit (512*i) = true
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp
    | succ i =>
      have hi : i < length := by omega
      have crossed : 512 ≤ 512*i.succ := by omega
      have offset : 512*i.succ-512 = 512*i := by omega
      simp [crossed, offset, ih hi]

def dagCheckChildren (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 })) (cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (reference : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (sample : (Nat × Nat)) (tags : List (Nat × Nat)) : Bool :=
  let n := state.2.1.length
  (n ≤ 64) && !state.2.1.contains goal &&
  dagForceWord (dagPackWords state.2.1) (fun packed =>
    dagForceWord (dagLaneMarks n) (fun marks =>
      dagForceCache tags (fun tags =>
    dagForceWord (fullMask sample.2) (fun full =>
      dagCountSigns false full tags (fun normal =>
        dagCountSigns true full tags (fun tight =>
          let visit := fun a b op (_ : Nat) =>
            dagForceWord (state.2.1.getD a 0) (fun x =>
              dagForceWord (state.2.1.getD b 0) (fun y =>
                dagForceWord (dagGateWord mask op x y) (fun out =>
                  if out == 0 || out == mask || state.2.1.contains out then true else
                  let xs := tags.getD a (0,0)
                  let ys := tags.getD b (0,0)
                  dagForceWord (dagGateWord full op xs.1 ys.1) (fun up =>
                    dagForceWord (dagGateWord full op xs.2 ys.2) (fun down =>
                      treeBlock 0 (valueRetains n state.1 op) (fun keep =>
                        let token := gateToken a b op keep
                          let directed := dagSizeFloor n op keep == (state.1-1)+1
                          let pairs := dagSampleMiss sample full normal tight xs ys (up,down) directed op keep
                          let erased := dagOmitted a b (keep.testBit 0) (op == 2 || keep.testBit 1)
                          if dagPackedPair mask goal packed marks erased out directed pairs then true
                          else match dagDirectChild mask state a b op keep x y out with
                          | none => true
                          | some (fuel, ws, history) => dagForceWords ws (fun forced =>
                            let child := (fuel, forced, history)
                            reference token child || dagLocal mask goal chart cut child)))))))
          treeBlock 0 n (fun a =>
            visit a a 2 2 && treeBlock (a+1) (n-(a+1)) (fun b =>
              treeBlock 0 2 (fun op => visit a b op 4)))))))))

def dagStateOK (mask : Nat) (ws : List Nat) : Bool :=
  (ws.dedup.length == ws.length) && ws.all (fun w => w &&& mask == w)

theorem dagStateOKSpec {mask : Nat} {ws : List Nat} (ok : dagStateOK mask ws = true) :
    ws.Nodup ∧ ∀ w ∈ ws, Masked mask w := by
  simp only [dagStateOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
  exact ⟨List.nodup_iff_length_dedup_eq.mpr ok.1, ok.2⟩

def dagCheckNode (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 })) (cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))) (links : (Nat → Nat → Option (Nat × Nat)))
    (sample : (Nat × Nat)) (tags : Nat → List (Nat × Nat)) (i : Nat) : Bool :=
  match states i with
  | none => false
  | some (fuel, ws, history) => dagForceWords ws (fun forced =>
      dagStateOK mask forced && dagCheckChildren mask goal chart cut
        (dagRef count states moves links (i+1)) (fuel, forced, history) sample (tags i))

def dagCheckRoots (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 })) (cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (witnesses : List (Nat × Nat × Nat)) (reference : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool) (stock : List Nat)
    (fuel : Nat) : Bool :=
  treeBlock 0 (2^stock.length) fun token =>
    let state := rootState stock fuel token
    !dagAllowedRoot witnesses state.2.1 || dagLocal mask goal chart cut state || reference token state

theorem dagLocalOpen {mask goal : Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool)} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
    (masked : Masked mask goal) (chartOK : ∀ c, chart = some c → ChartOK goal c)
    (viable : WordViable mask goal state) (noCut : cut state = false) :
    dagLocal mask goal chart cut state = false := by
  obtain ⟨fuel,ws,history⟩ := state
  have ⟨nd,k,t,cap,live⟩ := viable
  change k ≤ fuel at cap
  have card := (liveWordSize live).2
  rw [List.toFinset_card_of_nodup nd] at card
  change ws.length + t ≤ k + 1 at card
  have fit : ¬ ws.length > fuel + 1 := by omega
  by_cases hz : fuel = 0
  · have kz : k = 0 := by omega
    subst k
    obtain ⟨_,eq,_⟩ := live
    have hm : goal ∈ ws := List.mem_toFinset.mp (by rw [eq]; simp)
    simp [dagLocal, fit, hm]
  by_cases tight : ws.length = fuel + 1
  · have ht : t = 0 := by omega
    subst t
    have dir := dagPartitionLive (directed := true) masked live (fun _ => rfl)
    have noChart : chart.any (fun c => !PackedRect.rectOK1 (ws.map (chartWord c))) = false := by
      cases opt : chart with
      | none => rfl
      | some c =>
        have vt : WordViable mask goal (fuel,ws,[]) := viable
        have ok := tightChart (chartOK c opt) tight vt
        simp [ok]
    simp [dagLocal, fit, hz, tight, dir, noCut, noChart]
  · have sep := dagPartitionLive (directed := false) masked live (by simp)
    simp [dagLocal, fit, hz, tight, sep, noCut]

theorem dagInsertLength (w : Nat) (ws : List Nat) :
    (insertWord w ws).length = ws.length + 1 := by
  induction ws with
  | nil => rfl
  | cons a ws ih =>
    change (if w ≤ a then w :: a :: ws else a :: insertWord w ws).length = _
    split <;> simp [ih]

theorem dagKeepLength (keep : Bool) (w : Nat) (ws : List Nat) :
    ws.length - (if keep then 0 else 1) ≤ (keepWord keep w ws).length := by
  cases keep
  · exact List.le_length_erase
  · simp [keepWord]

theorem dagWideChild {mask token : Nat} {state child : (Nat × List Nat × List (Nat × Nat × Nat))}
    (eval : childState mask token state = some child)
    (wide : dagTooWide state.2.1.length state.1 token = true) :
    child.2.1.length > child.1 + 1 := by
  obtain ⟨fuel,ws,history⟩ := state
  let keep := token % 4
  let op := token / 4 % 3
  let i := token / (4 * 3 * 64)
  let j := token / (4 * 3) % 64
  let x := ws.getD i 0
  let y := ws.getD j 0
  let z := if op == 0 then x &&& y else if op == 1 then x ||| y else mask ^^^ x
  let a := keep.testBit 0
  let b := op == 2 || keep.testBit 1
  let rest := keepWord b y (keepWord a x ws)
  let bad : Bool := fuel == 0 || j ≥ ws.length || (if op == 2 then i != j || keep ≥ 2 else i ≥ j)
  let stale : Bool := z == 0 || z == mask || ws.contains z
  change (if bad then none else if stale then none else
    some (fuel - 1, insertWord z rest, (z,x,y) :: history)) = some child at eval
  by_cases hb : bad = true
  · simp [hb] at eval
  by_cases hs : stale = true
  · simp [hb,hs] at eval
  have eq : (fuel-1, insertWord z rest, (z,x,y) :: history) = child := by simpa [hb,hs] using eval
  rw [← eq]
  change (insertWord z rest).length > fuel - 1 + 1
  rw [dagInsertLength]
  have h1 := dagKeepLength a x ws
  have h2 := dagKeepLength b y (keepWord a x ws)
  have h : ws.length - (if a then 0 else 1) - (if b then 0 else 1) + 1 > fuel - 1 + 1 :=
    of_decide_eq_true wide
  dsimp only [rest]
  omega

theorem dagKeepMem {ws : List Nat} {x w : Nat} {keep : Bool}
    (nd : ws.Nodup) (h : w ∈ keepWord keep x ws) : w ∈ ws ∧ (keep = true ∨ w ≠ x) := by
  cases keep
  · simpa [keepWord, nd.mem_erase_iff, and_comm] using h
  · simpa [keepWord] using h

theorem dagKeepNodup {ws : List Nat} (nd : ws.Nodup) (keep : Bool) (x : Nat) :
    (keepWord keep x ws).Nodup := by
  cases keep
  · exact nd.erase x
  · exact nd

theorem dagPackedPairSound {mask goal out : Nat} {ws : List Nat} {directed : Bool}
    {pairs : List Nat} {a b : Nat} {left right : Bool}
    (nd : ws.Nodup)
    (checked : dagPackedPair mask goal (dagPackWords ws) (dagLaneMarks ws.length)
      (dagOmitted a b left right) out directed pairs = true) :
    dagPairReject mask goal directed
      (out :: keepWord right (ws.getD b 0) (keepWord left (ws.getD a 0) ws)) pairs = true := by
  obtain ⟨code,mem,verdict⟩ := List.any_eq_true.mp checked
  apply List.any_eq_true.mpr
  refine ⟨code,mem,?_⟩
  simp only [dagForceWordEq, Bool.and_eq_true, Nat.blt_eq] at verdict
  obtain ⟨⟨⟨⟨⟨⟨hp, hn⟩, neg⟩, wp⟩, wn⟩, output⟩, closure⟩ := verdict
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨
    Bool.and_eq_true_iff.mpr ⟨hp,hn⟩,neg⟩,List.all_eq_true.mpr ?_⟩
  intro w hw
  rcases List.mem_cons.mp hw with rfl | later
  · exact output
  have rightMem := dagKeepMem (dagKeepNodup nd left (ws.getD a 0)) later
  have leftMem := dagKeepMem nd rightMem.1
  obtain ⟨i,inside,eq⟩ := List.mem_iff_getElem.mp leftMem.1
  have atIndex : ws.getD i 0 = w := by
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inside] using eq
  have omitted : (dagOmitted a b left right).testBit (512*i) = false := by
    have cleared (j : Nat) (keep : Bool) (h : keep = true ∨ w ≠ ws.getD j 0) :
        (if keep then 0 else 1 <<< (512*j)).testBit (512*i) = false := by
      rcases h with yes | diff
      · simp [yes]
      · have ne : i ≠ j := fun same => diff (same ▸ atIndex).symm
        cases keep <;> simp [Nat.shiftLeft_eq, Nat.testBit_two_pow, show 512*j ≠ 512*i by omega]
    simp [dagOmitted, Nat.testBit_or, cleared a left leftMem.2, cleared b right rightMem.2]
  let p := code &&& 511
  let n := code >>> 9
  let marks := dagLaneMarks ws.length
  let signal := dagPackWords ws
  have mark : marks.testBit (512*i) = true := dagMarkBits inside
  have test {j : Nat} (within : j < 512) :
      ((signal >>> j) &&& marks).testBit (512*i) = w.testBit j := by
    rw [Nat.testBit_and, Nat.testBit_shiftRight, mark, Bool.and_true,
      Nat.add_comm j, dagPackBits inside within, atIndex]
  have h := congrArg (fun word => Nat.testBit word (512*i)) (Nat.beq_eq.mp closure)
  simp only [Nat.zero_testBit] at h
  change (((if directed then (signal >>> p &&& marks) &&& ((signal >>> n &&& marks) ^^^ marks)
      else (signal >>> p &&& marks) ^^^ (signal >>> n &&& marks)) &&&
    (marks ^^^ dagOmitted a b left right)).testBit (512*i)) = false at h
  have pt := test (j := p) wp
  have nt := test (j := n) wn
  cases directed <;> cases px : w.testBit p <;> cases nx : w.testBit n <;>
    simp [px,nx,pt,nt,Nat.testBit_and,Nat.testBit_xor,mark,omitted,p,n] at h ⊢

theorem dagEarlyOpen {mask goal a b op keep out : Nat} {state child : (Nat × List Nat × List (Nat × Nat × Nat))}
    (masked : Masked mask goal) (viable : WordViable mask goal child)
    (parent : state.2.1.Nodup) (eval : dagDirectChild mask state a b op keep
      (state.2.1.getD a 0) (state.2.1.getD b 0) out = some child) (pairs : List Nat) :
    dagPackedPair mask goal (dagPackWords state.2.1) (dagLaneMarks state.2.1.length)
      (dagOmitted a b (keep.testBit 0) (op == 2 || keep.testBit 1)) out
      (dagSizeFloor state.2.1.length op keep == (state.1-1)+1) pairs = false := by
  obtain ⟨fuel,ws,history⟩ := state
  let x := ws.getD a 0
  let y := ws.getD b 0
  apply Bool.eq_false_iff.mpr
  intro closed
  have closed := dagPackedPairSound parent closed
  let bad : Bool := fuel == 0 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b)
  let stale : Bool := out == 0 || out == mask || ws.contains out
  let bank := dagKept ws op keep x y
  change (if bad then none else if stale then none else
    some (fuel-1, insertWord out bank, (out,x,y)::history)) = some child at eval
  by_cases h : bad = true
  · simp [h] at eval
  by_cases h' : stale = true
  · simp [h,h'] at eval
  have eq : (fuel-1,insertWord out bank,(out,x,y)::history) = child := by simpa [h,h'] using eval
  subst child
  obtain ⟨nd,k,t,cap,live⟩ := viable
  change k ≤ fuel-1 at cap
  have size := (liveWordSize live).2
  change (insertWord out bank : List Nat).toFinset.card + t ≤ k+1 at size
  rw [List.toFinset_card_of_nodup nd, dagInsertLength] at size
  have same : (out::bank).toFinset = (insertWord out bank).toFinset := by
    ext w
    simp only [List.mem_toFinset, List.mem_cons, insertWordMem]
  have openBank := dagPairsOpen (pairs := pairs)
    (directed := dagSizeFloor ws.length op keep == (fuel-1)+1) masked (show LiveWord mask goal k t (out::bank).toFinset by rwa [same])
  have available : (dagSizeFloor ws.length op keep == (fuel-1)+1) = true → t = 0 := by
    intro directed
    have exactBudget := beq_iff_eq.mp directed
    have first := dagKeepLength (keep.testBit 0) x ws
    have second := dagKeepLength (op == 2 || keep.testBit 1) y (keepWord (keep.testBit 0) x ws)
    change dagSizeFloor ws.length op keep = (fuel-1)+1 at exactBudget
    unfold dagSizeFloor at exactBudget
    dsimp only [bank, dagKept] at size
    omega
  have refuses := openBank available
  exact Bool.noConfusion (closed.symm.trans refuses)

theorem dagChildAt {mask goal : Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool)} {ref : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool} {state child : (Nat × List Nat × List (Nat × Nat × Nat))} {sample : (Nat × Nat)} {tags : List (Nat × Nat)} {a b op keep : Nat}
    (checked : dagCheckChildren mask goal chart cut ref state sample tags = true)
    (ha : a < state.2.1.length)
    (legal : (a = b ∧ op = 2 ∧ keep < 2) ∨ (a < b ∧ b < state.2.1.length ∧ op < 2 ∧ keep < 4))
    (eval : childState mask (gateToken a b op keep) state = some child)
    (masked : Masked mask goal) (viable : WordViable mask goal child) (nd : state.2.1.Nodup)
    (openChild : dagLocal mask goal chart cut child = false) :
    ref (gateToken a b op keep) child = true := by
  have narrow : dagTooWide state.2.1.length state.1 (gateToken a b op keep) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have tooMany := dagWideChild eval h
    obtain ⟨f,w,path⟩ := child
    simp [dagLocal, tooMany] at openChild
  simp only [dagCheckChildren, dagForceCacheEq, dagForceWordEq, dagCountSignsEq,
    Bool.and_eq_true, decide_eq_true_eq] at checked
  have width := checked.1.1
  have atA := treeBlock_at checked.2 (i := a) (Nat.zero_le _) (by simpa using ha)
  rcases Bool.and_eq_true_iff.mp atA with ⟨unary,binary⟩
  rcases legal with ⟨rfl,rfl,hk⟩ | ⟨ab,hb,hop,hk⟩
  · have fields := dagDirectChildEq (mask := mask) (state := state) (a := a) (b := a) (op := 2)
      (keep := keep) (by omega) (by decide) (by omega)
    have direct := fields.trans eval
    simp only [valueFresh direct, Bool.false_eq_true, ite_false] at unary
    have atKeep := treeBlock_at unary (i := keep) (Nat.zero_le _) (by simpa using valueRetainsOK (by omega) (by decide : 2 < 3) (by omega) (fun _ => hk) narrow)
    have early := dagEarlyOpen masked viable nd direct
    rcases child with ⟨fuel,ws,history⟩
    simpa only [narrow,Bool.false_eq_true,ite_false,fields,eval,dagForceWordsEq,early,openChild,Bool.or_false] using atKeep
  · have atB := treeBlock_at binary (i := b) (by omega) (by omega)
    have atOp := treeBlock_at atB (i := op) (Nat.zero_le _) (by simpa using hop)
    have fields := dagDirectChildEq (mask := mask) (state := state) (a := a) (b := b) (op := op)
      (keep := keep) (by omega) (by omega) hk
    have direct := fields.trans eval
    simp only [valueFresh direct, Bool.false_eq_true, ite_false] at atOp
    have atKeep := treeBlock_at atOp (i := keep) (Nat.zero_le _) (by simpa using valueRetainsOK (by omega) (by omega) hk (by omega) narrow)
    have early := dagEarlyOpen masked viable nd direct
    rcases child with ⟨fuel,ws,history⟩
    simpa only [narrow,Bool.false_eq_true,ite_false,fields,eval,dagForceWordsEq,early,openChild,Bool.or_false] using atKeep

theorem childStateData {mask token : Nat} {state child : (Nat × List Nat × List (Nat × Nat × Nat))}
    (eval : childState mask token state = some child)
    (masked : ∀ w ∈ state.2.1, Masked mask w) :
    child.1 < state.1 ∧ ∀ w ∈ child.2.1, Masked mask w := by
  obtain ⟨fuel,ws,history⟩ := state
  let keep := token % 4
  let op := token / 4 % 3
  let a := token / (4 * 3 * 64)
  let b := token / (4 * 3) % 64
  let x := ws.getD a 0
  let y := ws.getD b 0
  let z := if op == 0 then x &&& y else if op == 1 then x ||| y else mask ^^^ x
  let rest := keepWord (op == 2 || keep.testBit 1) y (keepWord (keep.testBit 0) x ws)
  let bad : Bool := fuel == 0 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b)
  let stale : Bool := z == 0 || z == mask || ws.contains z
  change (if bad then none else if stale then none else
    some (fuel - 1, insertWord z rest, (z,x,y) :: history)) = some child at eval
  by_cases hb : bad = true
  · simp [hb] at eval
  by_cases hs : stale = true
  · simp [hb,hs] at eval
  have eq : (fuel-1, insertWord z rest, (z,x,y) :: history) = child := by simpa [hb,hs] using eval
  subst child
  have pos : 0 < fuel := by
    by_contra! h
    have he : fuel = 0 := by omega
    simp [bad, he] at hb
  refine ⟨by dsimp; omega,?_⟩
  have read (i : Nat) : AvailableWord mask ws (ws.getD i 0) := by
    simp only [List.getD_eq_getElem?_getD]
    cases h : ws[i]? with
    | none => exact Or.inl rfl
    | some a => exact Or.inr (Or.inr (List.mem_of_getElem? h))
  have hm : Masked mask z := by
    apply maskedGate masked
    unfold z
    split
    · exact Or.inr ⟨x,y,read _,read _,Or.inl rfl⟩
    split
    · exact Or.inr ⟨x,y,read _,read _,Or.inr rfl⟩
    · exact Or.inl ⟨x,read _,rfl⟩
  intro w hw
  rcases insertWordMem.mp hw with rfl | other
  · exact hm
  · apply masked w
    apply keepSubset (keep.testBit 0) x ws w
    exact keepSubset (op == 2 || keep.testBit 1) y _ w other

def DagMovesOK (mask goal : Nat) (width : Nat) (moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))) : Prop :=
  ∀ (i : Nat) (m : (List (List (Nat × Nat) × List (Nat × Nat)))), moves[i]? = some m →
    ∃ select : Fin width → Fin width, DagAuto mask goal select ∧
      ∀ w, Masked mask w → mixMove m w = relabel select w


def dagMoves (cert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width)))) : Array (List (List (Nat × Nat) × List (Nat × Nat))) := (cert.map Prod.fst).toArray

def dagMoveRecordProps {width : Nat} (mask goal : Nat) (entry : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width))) : Prop :=
  let (move, select, inverse) := entry
  (∀ i, inverse (select i) = i) ∧ (∀ i, select (inverse i) = i) ∧
    (mask &&& fullMask width = mask) ∧ (goal &&& mask = goal) ∧
    (∀ i : Fin width, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = 2 ^ (inverse i).val) ∧
    mixMove move mask = mask ∧ mixMove move goal = goal

def dagMoveRecordOK {width : Nat} (mask goal : Nat) (entry : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width))) : Bool :=
  let (move, select, inverse) := entry
  decide ((∀ i, inverse (select i) = i) ∧ (∀ i, select (inverse i) = i) ∧
    (mask &&& fullMask width = mask) ∧ (goal &&& mask = goal) ∧
    (∀ i : Fin width, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = 2 ^ (inverse i).val) ∧
    mixMove move mask = mask ∧ mixMove move goal = goal)

theorem dagMoveRecordSpec {width : Nat} {mask goal : Nat} {entry : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width))}
    (ok : dagMoveRecordOK mask goal entry = true) : dagMoveRecordProps mask goal entry := by
  rcases entry with ⟨move,select,inverse⟩
  unfold dagMoveRecordProps
  exact of_decide_eq_true ok

theorem dagMovesOfCheck {width : Nat} {mask goal : Nat} {cert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width)))}
    (ok : cert.all (dagMoveRecordOK mask goal) = true) :
    DagMovesOK mask goal width (dagMoves cert) := by
  intro i m get
  simp only [dagMoves, List.getElem?_toArray, List.getElem?_map] at get
  cases e : cert[i]? with
  | none => simp [e] at get
  | some entry =>
    have eq : entry.1 = m := by simpa [e] using get
    rcases entry with ⟨move,select,inverse⟩
    obtain ⟨left,right,bm,gm,basis,mm,mg⟩ :=
      dagMoveRecordSpec (List.all_eq_true.mp ok _ (List.mem_of_getElem? e))
    subst m
    exact ⟨select, dagAutoFromMove left right bm gm basis mm mg⟩

theorem dagLinked {mask goal : Nat} {width count : Nat} {states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))}
    {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))} {links : (Nat → Nat → Option (Nat × Nat))} {parent token : Nat} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
    (bounds : Masked (fullMask width) mask)
    (valid : DagMovesOK mask goal width moves)
    (masked : ∀ w ∈ state.2.1, Masked mask w)
    (ok : dagRef count states moves links parent token state = true)
    {k t : Nat} (live : LiveWord mask goal k t state.2.1.toFinset) :
    ∃ i saved, i < count ∧ states i = some saved ∧ saved.1 = state.1 ∧
      LiveWord mask goal k t saved.2.1.toFinset := by
  unfold dagRef at ok
  split at ok
  · contradiction
  next destination auto h =>
    have hd := Nat.blt_eq.mp (Bool.and_eq_true_iff.mp ok).1
    have finish := (Bool.and_eq_true_iff.mp ok).2
    cases eq : states destination with
    | none => simp [eq] at finish
    | some saved =>
      simp only [eq, Bool.and_eq_true, beq_iff_eq] at finish
      refine ⟨destination,saved,hd,eq,finish.1,?_⟩
      have last := finish.2
      split at last
      · have same : saved.2.1 = state.2.1 := beq_iff_eq.mp last
        rwa [same]
      · split at last
        · contradiction
        next m hm =>
          obtain ⟨select,auto,agree⟩ := valid _ _ hm
          have same : saved.2.1 = dagMoveWords m state.2.1 := beq_iff_eq.mp last
          rw [same, dagMoveSet (fun w hw => agree w (masked w hw))]
          exact liveMaskedImage auto bounds live (fun w hw => masked _ (List.mem_toFinset.mp hw))

def valuePick {α : Type} : List α → Nat → List α
  | [], _ => []
  | h::t, b => if b % 2 == 1 then h :: valuePick t (b/2) else valuePick t (b/2)

theorem valuePickMem {α : Type} (xs : List α) (bits : Nat) {x : α} :
    x ∈ valuePick xs bits → x ∈ xs := by
  induction xs generalizing bits with
  | nil => simp [valuePick]
  | cons h t ih =>
    simp only [valuePick]
    split
    · intro hm
      rcases List.mem_cons.mp hm with he | ht
      · exact List.mem_cons.mpr (Or.inl he)
      · exact List.mem_cons.mpr (Or.inr (ih _ ht))
    · intro hm
      exact List.mem_cons.mpr (Or.inr (ih _ hm))

theorem dagAllNodes {mask goal : Nat} {width fuel count : Nat}
    {stock : List Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {cut : Nat → ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool)} {forest : (Nat → Nat × Nat)} {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))} {links : (Nat → Nat → Option (Nat × Nat))} {sample : (Nat × Nat)}
    {tags : Nat → List (Nat × Nat)}
    (maskBounds : Masked (fullMask width) mask)
    (goalMask : Masked mask goal)
    (chartOK : ∀ c, chart = some c → ChartOK goal c)
    (cutSound : ∀ i s, WordViable mask goal s → cut i s = false)
    (autos : DagMovesOK mask goal width moves)
    (verified : treeBlock 0 count (fun i => dagCheckNode mask goal chart (cut i) count
      (dagTrace mask stock fuel forest) moves links sample tags i) = true):
    ∀ cap i saved, i < count → dagTrace mask stock fuel forest i = some saved →
      saved.1 = cap → ∀ k t, k ≤ cap → ¬LiveWord mask goal k t saved.2.1.toFinset := by
  intro cap
  induction cap using Nat.strong_induction_on with
  | ind cap ih =>
    intro i s iBound stateEq sFuel k t kBound live
    rcases s with ⟨remaining, words, history⟩
    let s : (Nat × List Nat × List (Nat × Nat × Nat)) := (remaining, words, history)
    let states := dagTrace mask stock fuel forest
    change states i = some s at stateEq
    have checked := treeBlock_at verified (Nat.zero_le i) (by simpa using iBound)
    change dagCheckNode mask goal chart (cut i) count states moves links sample tags i = true at checked
    simp only [dagCheckNode, stateEq, dagForceWordsEq, Bool.and_eq_true] at checked
    obtain ⟨nd,masked⟩ := dagStateOKSpec checked.1
    have ok := checked.2
    have viable : WordViable mask goal s := ⟨nd,k,t,sFuel ▸ kBound,live⟩
    have scanned := ok
    simp only [dagCheckChildren, Bool.and_eq_true, decide_eq_true_eq] at scanned
    have wide := scanned.1.1
    have absent := scanned.1.2
    rcases wordProgress wide viable with hit | ⟨child, possible, cv⟩
    · simpa [hit] using absent
    obtain ⟨a,b,op,keep,ha,legal,eval⟩ := possible
    have r := dagChildAt ok ha legal eval goalMask cv nd (dagLocalOpen goalMask chartOK cv (cutSound i _ cv))
    have ⟨less,cm⟩ := childStateData eval masked
    have below : child.1 < cap := sFuel ▸ less
    obtain ⟨_,k',t',fits,clive⟩ := cv
    obtain ⟨j,dest,bound,restore,fuelEq,tail⟩ :=
      dagLinked maskBounds autos cm r clive
    exact ih child.1 below j dest bound restore fuelEq k' t' fits tail

theorem lowerDag {mask goal : Nat} {width fuel count : Nat}
    {stock : List Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {forest : (Nat → Nat × Nat)} {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))} {links : (Nat → Nat → Option (Nat × Nat))} {sample : (Nat × Nat)}
    {tags : Nat → List (Nat × Nat)}
    {choices : Nat → Nat} {bounds : List (Nat × List Nat × Nat × Nat)} {witnesses : List (Nat × Nat × Nat)}
    (maskBounds : Masked (fullMask width) mask)
    (goalMask : Masked mask goal) (proper : properWord mask goal)
    (chartOK : ∀ c, chart = some c → ChartOK goal c)
    (autos : DagMovesOK mask goal width moves)
    (stockMasked : ∀ w ∈ stock, Masked mask w) (stockNd : stock.Nodup)
    (essential : witnesses.all (essentialB mask goal stock) = true)
    (known : Known bounds) (submasks : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (rootCheck : dagCheckRoots mask goal chart (dagKnownCloses goal bounds) witnesses
      (dagRef count (dagTrace mask stock fuel forest) moves links 0)
      stock fuel = true)
    (nodeCheck : treeBlock 0 count (fun i => dagCheckNode mask goal chart (dagKnownCloses goal (valuePick bounds (choices i)))
      count (dagTrace mask stock fuel forest) moves links sample tags i) = true) :
    Lower mask stock goal (fuel+1) := by
  intro values build hit
  by_contra! small
  obtain ⟨k,t,S,hk,live,sub⟩ := extractWordLive stockMasked build hit proper
  have included : S ⊆ stock.toFinset := fun w hw => List.mem_toFinset.mpr (sub w hw)
  obtain ⟨token,tokenBound,eq⟩ := rootToken stock S
  rw [Finset.inter_eq_right.mpr included] at eq
  let state := rootState stock fuel token
  have eq' : state.2.1.toFinset = S := eq
  have v : WordViable mask goal state := by
    refine ⟨(rootWordSublist stock token).nodup stockNd,k,t,?_,?_⟩
    · change k ≤ fuel
      omega
    · rwa [eq']
  have cutOpen (s : (Nat × List Nat × List (Nat × Nat × Nat))) (h : WordViable mask goal s) : dagKnownCloses goal bounds s = false := by
    rw [dagKnownClosesEq]
    exact knownClosesSound known submasks h
  have openRoot := dagLocalOpen goalMask chartOK v (cutOpen _ v)
  have allowed : dagAllowedRoot witnesses state.2.1 = true := by
    apply List.all_eq_true.mpr
    intro entry mem
    apply List.contains_iff_mem.mpr
    rw [← List.mem_toFinset, eq']
    exact essentialRequired (List.all_eq_true.mp essential entry mem) sub live
  have checked := treeBlock_at rootCheck (Nat.zero_le token) (by simpa using tokenBound)
  change (!dagAllowedRoot witnesses state.2.1 || dagLocal mask goal chart (dagKnownCloses goal bounds) state ||
    dagRef count (dagTrace mask stock fuel forest) moves links 0 token state) = true at checked
  simp only [allowed,openRoot,Bool.not_true,Bool.false_or] at checked
  have pickOpen (i : Nat) (s : (Nat × List Nat × List (Nat × Nat × Nat)))
      (hv : WordViable mask goal s) : dagKnownCloses goal (valuePick bounds (choices i)) s = false := by
    rw [dagKnownClosesEq]
    exact knownClosesSound (fun b hb => known b (valuePickMem _ _ hb))
      (fun b hb => submasks b (valuePickMem _ _ hb)) hv
  have finish := dagAllNodes maskBounds goalMask chartOK pickOpen autos nodeCheck
  have fits : k ≤ fuel := by omega
  have still : LiveWord mask goal k t state.2.1.toFinset := by rwa [eq']
  have stateMask : ∀ w ∈ state.2.1, Masked mask w := by
    intro w hw
    exact stockMasked _ ((rootWordSublist stock token).subset hw)
  obtain ⟨i,s,hi,restore,cap,plan⟩ := dagLinked maskBounds autos stateMask checked still
  exact finish fuel i s hi restore cap k t fits plan

def dagLookupLinks (index data indexWidth sizeBits tokenBits destinationBits autoBits trials : Nat) :
    (Nat → Nat → Option (Nat × Nat)) := fun parent token =>
  let entry := unpack index indexWidth parent
  let size := entry &&& ((1 <<< sizeBits) - 1)
  let offset := entry >>> sizeBits
  let width := tokenBits + destinationBits + autoBits
  (Nat.rec (motive := fun _ => Nat → Nat → Option (Nat × Nat)) (fun _ _ => none)
    (fun _ next lo hi =>
      if Nat.blt lo hi then
        let mid := (lo+hi)/2
        let code := unpack data width mid
        let key := code &&& ((1 <<< tokenBits) - 1)
        if Nat.beq token key then
          some ((code >>> tokenBits) &&& ((1 <<< destinationBits) - 1),
            code >>> (tokenBits + destinationBits))
        else if Nat.blt token key then next lo mid else next (mid+1) hi
      else none) trials) offset (offset+size)

def dagValueLookup (ix entryAt : Nat → Nat) (sizeBits tokenBits destinationBits autoBits trials : Nat) :
    (Nat → Nat → Option (Nat × Nat)) := fun parent token =>
  let entry := ix parent
  let size := entry &&& ((1 <<< sizeBits) - 1)
  let offset := entry >>> sizeBits
  (Nat.rec (motive := fun _ => Nat → Nat → Option (Nat × Nat)) (fun _ _ => none)
    (fun _ next lo hi =>
      if Nat.blt lo hi then
        let mid := (lo+hi)/2
        let code := entryAt mid
        let key := code &&& ((1 <<< tokenBits) - 1)
        if Nat.beq token key then
          some ((code >>> tokenBits) &&& ((1 <<< destinationBits) - 1),
            code >>> (tokenBits + destinationBits))
        else if Nat.blt token key then next lo mid else next (mid+1) hi
      else none) trials) offset (offset+size)

def projectDAGStock (mask : Nat) (source : List Nat) (indices : List Nat) : List Nat :=
  List.rec [] (fun i _ rest => (mask &&& source.getD i 0) :: rest) indices

theorem stockMaskedOfCheck {mask : Nat} {stock : List Nat}
    (h : stock.all (fun w => w &&& mask == w) = true) :
    ∀ w ∈ stock, Masked mask w := by
  intro w hw
  exact beq_iff_eq.mp (List.all_eq_true.mp h w hw)

theorem suppliesOfCheck {oldMask : Nat} {old new : List Nat} {rename : Nat → Nat}
    (h : new.all (fun w => availableB oldMask old (rename w)) = true) :
    ∀ w ∈ new, AvailableWord oldMask old (rename w) := by
  intro w hw
  exact availableB_spec.mp (List.all_eq_true.mp h w hw)

def dagShift (mask : Nat) (move : (List (List (Nat × Nat) × List (Nat × Nat)))) (word : Nat) : Nat :=
  mixMove move (word &&& mask)

def dagShiftUnique (mask : Nat) (move : (List (List (Nat × Nat) × List (Nat × Nat)))) : Nat → Nat → Bool :=
  Nat.rec (fun _ => true) (fun i next occupied =>
    if mask.testBit i then
      dagForceWord (mixMove move (2^i)) (fun col =>
        Nat.beq (col &&& occupied) 0 && dagForceWord (occupied ||| col) next)
    else next occupied)

theorem dagShiftLinear (mask : Nat) (move : (List (List (Nat × Nat) × List (Nat × Nat)))) : BitLinear (dagShift mask move) := by
  apply bitLinearComp (mixMoveLinear move)
  simpa using bitLinearRight mask 0

theorem dagShiftBasis (mask : Nat) (move : (List (List (Nat × Nat) × List (Nat × Nat)))) (i : Nat) :
    dagShift mask move (2 ^ i) = if mask.testBit i then mixMove move (2^i) else 0 := by
  have select : 2 ^ i &&& mask = if mask.testBit i then 2^i else 0 := by
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases same : i = j
    · subst j
      simp only [Nat.testBit_and, Nat.testBit_two_pow, decide_true, Bool.true_and]
      cases mask.testBit i <;> simp
    · cases h : mask.testBit i <;> simp [Nat.testBit_and, Nat.testBit_two_pow, same, h]
  rw [dagShift, select]
  split
  · rfl
  · apply Nat.eq_of_testBit_eq
    intro j
    apply Bool.eq_iff_iff.mpr
    rw [mixMoveLinear]
    simp

theorem dagShiftUniqueSpec {mask : Nat} {move : (List (List (Nat × Nat) × List (Nat × Nat)))} {n : Nat} {occupied : Nat}
    (ok : dagShiftUnique mask move n occupied = true) :
    (∀ j < n, ∀ b, (dagShift mask move (2^j)).testBit b = true → occupied.testBit b = false) ∧
    (∀ j < n, ∀ k < n, ∀ b, (dagShift mask move (2^j)).testBit b = true →
      (dagShift mask move (2^k)).testBit b = true → j = k) := by
  induction n generalizing occupied with
  | zero => simp
  | succ n ih =>
    let col := mixMove move (2^n)
    change (if mask.testBit n then dagForceWord col (fun w =>
      Nat.beq (w &&& occupied) 0 && dagForceWord (occupied ||| w) (dagShiftUnique mask move n))
      else dagShiftUnique mask move n occupied) = true at ok
    cases active : mask.testBit n
    · simp [active,dagForceWordEq] at ok
      obtain ⟨existing,unique⟩ := ih ok
      have dead : dagShift mask move (2^n) = 0 := by simp [dagShiftBasis,active]
      refine ⟨?_,?_⟩
      · intro j hj b h
        by_cases same : j = n
        · simp [same,dead] at h
        · exact existing j (by omega) b h
      · intro j hj k hk b a c
        by_cases e : j = n
        · simp [e,dead] at a
        by_cases e' : k = n
        · simp [e',dead] at c
        exact unique j (by omega) k (by omega) b a c
    · simp only [active,ite_true,dagForceWordEq,Bool.and_eq_true] at ok
      have disjoint := Nat.beq_eq.mp ok.1
      obtain ⟨existing,unique⟩ := ih ok.2
      have colEq : dagShift mask move (2^n) = col := by simp [dagShiftBasis,active,col]
      have old {j b : Nat} (hj : j < n) (h : (dagShift mask move (2^j)).testBit b = true) :
          occupied.testBit b = false ∧ col.testBit b = false := by
        simpa [Nat.testBit_or, Bool.or_eq_false_iff] using existing j hj b h
      refine ⟨?_,?_⟩
      · intro j hj b h
        by_cases same : j = n
        · rw [same,colEq] at h
          have bit := congrArg (fun w => Nat.testBit w b) disjoint
          simpa [Nat.testBit_and,h] using bit
        · exact (old (by omega) h).1
      · intro j hj k hk b a c
        by_cases e : j = n
        · by_cases e' : k = n
          · exact e.trans e'.symm
          · rw [e,colEq,(old (by omega) c).2] at a
            contradiction
        by_cases e' : k = n
        · rw [e',colEq,(old (by omega) a).2] at c
          contradiction
        exact unique j (by omega) k (by omega) b a c

theorem dagShiftGates {mask : Nat} {move : (List (List (Nat × Nat) × List (Nat × Nat)))} {width : Nat}
    (bounded : Masked (fullMask width) mask) (checked : dagShiftUnique mask move width 0 = true) :
    (∀ a b, dagShift mask move (a &&& b) = dagShift mask move a &&& dagShift mask move b) ∧
    (∀ a b, dagShift mask move (a ||| b) = dagShift mask move a ||| dagShift mask move b) ∧
    (∀ a b, dagShift mask move (a ^^^ b) = dagShift mask move a ^^^ dagShift mask move b) := by
  let f := dagShift mask move
  have lin := dagShiftLinear mask move
  have uniq {j k i : Nat} (hj : (f (2^j)).testBit i = true) (hk : (f (2^k)).testBit i = true) : j = k := by
    have within {m : Nat} (a : (f (2^m)).testBit i = true) : m < width := by
      by_contra! big
      have eq := congrArg (fun w => Nat.testBit w m) bounded
      have zero : mask.testBit m = false := by
        simpa [Masked,fullMask,Nat.testBit_and,Nat.testBit_two_pow_sub_one,show ¬m < width by omega] using eq.symm
      simp [f,dagShiftBasis,zero] at a
    exact (dagShiftUniqueSpec checked).2 j (within hj) k (within hk) i hj hk
  refine ⟨?_,?_,?_⟩
  · intro a b
    apply Nat.eq_of_testBit_eq; intro i
    apply Bool.eq_iff_iff.mpr
    rw [Nat.testBit_and, Bool.and_eq_true, lin, lin, lin]
    constructor
    · rintro ⟨j,hj,h⟩
      rw [Nat.testBit_and, Bool.and_eq_true] at hj
      exact ⟨⟨j,hj.1,h⟩,⟨j,hj.2,h⟩⟩
    · rintro ⟨⟨j,hj,q⟩,⟨k,hk,r⟩⟩
      have same := uniq q r
      subst k
      exact ⟨j,by simp [Nat.testBit_and,hj,hk],q⟩
  · intro a b
    apply Nat.eq_of_testBit_eq; intro i
    apply Bool.eq_iff_iff.mpr
    rw [lin (a ||| b) i, Nat.testBit_or, Bool.or_eq_true, lin a i, lin b i]
    simp only [Nat.testBit_or, Bool.or_eq_true]
    constructor
    · rintro ⟨j,(left | right),same⟩
      · exact Or.inl ⟨j,left,same⟩
      · exact Or.inr ⟨j,right,same⟩
    · rintro (⟨j,left,same⟩ | ⟨j,right,same⟩)
      · exact ⟨j,Or.inl left,same⟩
      · exact ⟨j,Or.inr right,same⟩
  · intro a b
    apply Nat.eq_of_testBit_eq; intro i
    have l := lin a i
    have r := lin b i
    have v := lin (a ^^^ b) i
    cases pa : (f a).testBit i <;> cases pb : (f b).testBit i
    · rw [Nat.testBit_xor,pa,pb]
      apply Bool.eq_false_iff.mpr
      intro yes
      obtain ⟨j,hj,h⟩ := v.mp yes
      have disj : a.testBit j = true ∨ b.testBit j = true := by
        rw [Nat.testBit_xor] at hj
        cases aj : a.testBit j <;> cases bj : b.testBit j <;> simp [aj,bj] at hj ⊢
      rcases disj with da | db
      · have := l.mpr ⟨j,da,h⟩
        change (f a).testBit i = true at this
        simp [pa] at this
      · have := r.mpr ⟨j,db,h⟩
        change (f b).testBit i = true at this
        simp [pb] at this
    · rw [Nat.testBit_xor,pa,pb]
      apply v.mpr
      obtain ⟨j,hj,h⟩ := r.mp pb
      have notA : a.testBit j = false := Bool.eq_false_iff.mpr (fun yes => by
        have := l.mpr ⟨j,yes,h⟩
        change (f a).testBit i = true at this
        simp [pa] at this)
      exact ⟨j,by simp [Nat.testBit_xor,notA,hj],h⟩
    · rw [Nat.testBit_xor,pa,pb]
      apply v.mpr
      obtain ⟨j,hj,h⟩ := l.mp pa
      have notB : b.testBit j = false := Bool.eq_false_iff.mpr (fun yes => by
        have := r.mpr ⟨j,yes,h⟩
        change (f b).testBit i = true at this
        simp [pb] at this)
      exact ⟨j,by simp [Nat.testBit_xor,hj,notB],h⟩
    · rw [Nat.testBit_xor,pa,pb]
      apply Bool.eq_false_iff.mpr
      intro yes
      obtain ⟨j,hj,h⟩ := v.mp yes
      obtain ⟨a',ha,q⟩ := l.mp pa
      obtain ⟨b',hb,r⟩ := r.mp pb
      have ea := uniq h q
      have eb := uniq h r
      rw [← ea] at ha
      rw [← eb] at hb
      simp [Nat.testBit_xor,ha,hb] at hj

def dagShiftCheck (width mask goal oldMask oldGoal : Nat) (stock old : List Nat) (move : (List (List (Nat × Nat) × List (Nat × Nat)))) : Bool :=
  Nat.beq (mask &&& fullMask width) mask && dagShiftUnique mask move width 0 &&
    Nat.beq (dagShift mask move mask) oldMask && Nat.beq (dagShift mask move goal) oldGoal &&
    stock.all (fun w => availableB oldMask old (dagShift mask move w))

theorem dagShiftLower {width mask goal oldMask oldGoal : Nat} {stock old : List Nat} {min : Nat}
    (move : (List (List (Nat × Nat) × List (Nat × Nat)))) (origin : Lower oldMask old oldGoal min)
    (ok : dagShiftCheck width mask goal oldMask oldGoal stock old move = true) :
    Lower mask stock goal min := by
  simp only [dagShiftCheck,Bool.and_eq_true,Nat.beq_eq] at ok
  obtain ⟨⟨⟨⟨bounded,unique⟩,masks⟩,goals⟩,supply⟩ := ok
  obtain ⟨andG,orG,xorG⟩ := dagShiftGates bounded unique
  have zero : dagShift mask move 0 = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    apply Bool.eq_iff_iff.mpr
    rw [dagShiftLinear]
    simp
  apply lowerMap (dagShift mask move) zero masks (fun w => by rw [xorG,masks]) andG orG (suppliesOfCheck supply)
  rwa [goals]

def moveSchedule (stages : Array (List (Nat × Nat) × List (Nat × Nat))) (indices : List Nat) : (List (List (Nat × Nat) × List (Nat × Nat))) :=
  List.rec [] (fun i _ rest => stages[i]?.getD ([],[]) :: rest) indices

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

theorem hcsGateWord {rows : Nat} (bank : List (BitVec rows))
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp))
    (hlen : g.inputs.length ≤ 2) :
    GateWord (fullMask rows) (bank.map BitVec.toNat) (hcsGateVal bank g).toNat := by
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  have zeroAv : AvailableWord (fullMask rows) (bank.map BitVec.toNat) 0 := Or.inl rfl
  have maskAv : AvailableWord (fullMask rows) (bank.map BitVec.toNat) (fullMask rows) :=
    Or.inr (Or.inl rfl)
  rcases hop with rfl | rfl | rfl
  · cases ins with
    | nil => exact gateOfAvailable (by simpa [hcsGateVal, fullMask] using maskAv)
    | cons a t =>
      cases t with
      | nil => exact gateOfAvailable (by simpa [hcsGateVal] using toNatAvailable bank a)
      | cons b t =>
        cases t with
        | nil =>
          exact Or.inr ⟨_, _, toNatAvailable bank a, toNatAvailable bank b,
            Or.inl (by simp [hcsGateVal, BitVec.toNat_and])⟩
        | cons c t => simp at hlen
  · cases ins with
    | nil => exact gateOfAvailable (by simpa [hcsGateVal] using zeroAv)
    | cons a t =>
      cases t with
      | nil => exact gateOfAvailable (by simpa [hcsGateVal] using toNatAvailable bank a)
      | cons b t =>
        cases t with
        | nil =>
          exact Or.inr ⟨_, _, toNatAvailable bank a, toNatAvailable bank b,
            Or.inr (by simp [hcsGateVal, BitVec.toNat_or])⟩
        | cons c t => simp at hlen
  · cases ins with
    | nil => exact Or.inl ⟨0, zeroAv, by simpa [hcsGateVal] using notNat (0 : BitVec rows)⟩
    | cons a _ => exact Or.inl ⟨_, toNatAvailable bank a, by simpa [hcsGateVal] using notNat (bank.getD a 0)⟩

theorem hcsBuilds {rows : Nat} (bank : List (BitVec rows))
    (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (hfan : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2) :
    ∃ vs, vs.length = gs.length ∧ WordBuilds (fullMask rows) (bank.map BitVec.toNat) vs ∧
      ∀ v ∈ gs.foldl hcsStep bank, v.toNat ∈ vs ++ bank.map BitVec.toNat := by
  induction gs generalizing bank with
  | nil => exact ⟨[], rfl, trivial, fun _ h => List.mem_map_of_mem h⟩
  | cons g gs ih =>
    let v := hcsGateVal bank g
    have hg := hfan g List.mem_cons_self
    obtain ⟨xs, len, build, sub⟩ := ih (hcsStep bank g) (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))
    have eq : (hcsStep bank g).map BitVec.toNat = bank.map BitVec.toNat ++ [v.toNat] := by
      simp [hcsStep, v]
    rw [eq] at build
    refine ⟨v.toNat :: xs, by simp [len], ⟨hcsGateWord bank g hg.1 hg.2, buildsWeaken ?_ build⟩, ?_⟩
    · intro u hu; exact Or.inr (Or.inr (by simpa [or_comm] using hu))
    · intro u hu; have m := sub u hu; rw [eq] at m
      simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using m

def hcsCheckPow (p : Nat → Bool) : Nat → Nat → Bool
  | 0, s => p s
  | k + 1, s => hcsCheckPow p k s && hcsCheckPow p k (s + 2 ^ k)

theorem hcsCheckPow_spec {p : Nat → Bool} {k s i : Nat}
    (h : hcsCheckPow p k s = true) (lo : s ≤ i) (hi : i < s + 2 ^ k) : p i = true := by
  induction k generalizing s with
  | zero =>
    have e : i = s := by omega
    simpa [hcsCheckPow, e] using h
  | succ k ih =>
    simp only [hcsCheckPow, Bool.and_eq_true] at h
    by_cases hlt : i < s + 2 ^ k
    · exact ih h.1 lo hlt
    · exact ih h.2 (by omega) (by rw [Nat.pow_succ] at hi; omega)

theorem hcsLowerEq {m1 m2 g1 g2 min : Nat} {b1 b2 : List Nat}
    (hm : m1 = m2) (hb : b1 = b2) (hg : g1 = g2)
    (h : Lower m1 b1 g1 min) : Lower m2 b2 g2 min := by
  subst hm; subst hb; subst hg; exact h

theorem hcsEvalWord {n : Nat} (raw : List (BitVec (2 ^ n))) (goal : BitVec (2 ^ n)) 
    (f : (Fin n → Bool) → Bool)
    (hRaw : hcsCheckPow (fun r => (raw.map fun v => v.getLsbD r) == List.ofFn fun j : Fin n => r.testBit j.val) n 0 = true)
    (hGoal : hcsCheckPow (fun r => goal.getLsbD r == f (fun j : Fin n => r.testBit j.val)) n 0 = true)
    (C : PEqualNP.CircuitLowerBounds.Circuit)
    (hfan : PEqualNP.MetaComplexity.FanInTwo C)
    (hev : ∀ x, C.eval (List.ofFn x) = f x) :
    (C.gates.foldl hcsStep raw).getD C.output 0 = goal := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let y : Fin n → Bool := fun k => j.testBit k.val
  have hbank : raw.map (fun v => v.getLsbD j) = List.ofFn y :=
    beq_iff_eq.mp (hcsCheckPow_spec hRaw (Nat.zero_le j) (Nat.zero_add _ ▸ hj))
  have hfg : goal.getLsbD j = f y :=
    beq_iff_eq.mp (hcsCheckPow_spec hGoal (Nat.zero_le j) (Nat.zero_add _ ▸ hj))
  have hbits := hcsFoldBits raw ⟨j, hj⟩ C.gates hfan
  have hevj : (C.wires (List.ofFn y)).getD C.output false = f y := hev y
  change (C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
    (List.ofFn y)).getD C.output false = f y at hevj
  rw [← hbank, ← hbits] at hevj
  rw [hfg, ← hevj, ← hcsGetDBit]

theorem hcsLower {n : Nat} (raw : List (BitVec (2 ^ n))) (goal : BitVec (2 ^ n)) (min : Nat)
    (f : (Fin n → Bool) → Bool)
    (hRaw : hcsCheckPow (fun r => (raw.map fun v => v.getLsbD r) == List.ofFn fun j : Fin n => r.testBit j.val) n 0 = true)
    (hGoal : hcsCheckPow (fun r => goal.getLsbD r == f (fun j : Fin n => r.testBit j.val)) n 0 = true)
    (claim : Lower (fullMask (2 ^ n)) (raw.map BitVec.toNat) goal.toNat min)
    (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize n f t) : min ≤ t := by
  obtain ⟨C, hfan, hsz, hev⟩ := h
  obtain ⟨vs, len, built, sub⟩ := hcsBuilds raw C.gates hfan
  let eb := C.gates.foldl hcsStep raw
  have same : eb.getD C.output 0 = goal := hcsEvalWord raw goal f hRaw hGoal C hfan hev
  have av : AvailableWord (fullMask (2 ^ n)) (vs ++ raw.map BitVec.toNat) goal.toNat := by
    rw [← same, List.getD_eq_getElem?_getD]
    cases h : eb[C.output]? with
    | none => exact Or.inl rfl
    | some v => exact Or.inr (Or.inr (sub v (List.mem_of_getElem? h)))
  have lb := claim vs built av
  have hs : C.gates.length ≤ t := hsz
  omega

def moveStage0 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xff0000ffff0000ffff0000ffff0000ff, 0), (0xff000000ff000000ff000000ff00, 8)], [(0xff000000ff000000ff000000ff0000, 8)])
def moveStage1 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xffffffff0000000000000000ffffffff, 0), (0xffffffff00000000, 32)], [(0xffffffff0000000000000000, 32)])
def moveStage2 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0x55555555555555555555555555555555, 1)], [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 1)])
def moveStage3 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0x33333333333333333333333333333333, 2)], [(0xcccccccccccccccccccccccccccccccc, 2)])
def moveStage4 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xf0f00f0ff0f00f0ff0f00f0ff0f00f0f, 0), (0xf0f00000f0f00000f0f00000f0f0, 12)], [(0xf0f00000f0f00000f0f00000f0f0000, 12)])
def moveStage5 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xffff00000000ffffffff00000000ffff, 0), (0xffff000000000000ffff0000, 16)], [(0xffff000000000000ffff00000000, 16)])
def moveStage6 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xff00ff00ff00ff00ff00ff00ff00ff, 8)], [(0xff00ff00ff00ff00ff00ff00ff00ff00, 8)])
def moveStage7 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xffffffffffffffff, 64)], [(0xffffffffffffffff0000000000000000, 64)])
def moveStage8 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0x99999999999999999999999999999999, 0), (0x22222222222222222222222222222222, 1)], [(0x44444444444444444444444444444444, 1)])
def moveStage9 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xcccccccc33333333cccccccc33333333, 0), (0xcccccccc00000000cccccccc, 30)], [(0x33333333000000003333333300000000, 30)])
def moveStage10 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xffff0000ffff0000ffff0000ffff, 16)], [(0xffff0000ffff0000ffff0000ffff0000, 16)])
def moveStage11 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xffffffff00000000ffffffff, 32)], [(0xffffffff00000000ffffffff00000000, 32)])
def moveStage12 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xc3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3, 0), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0x30303030303030303030303030303030, 2)])
def moveStage13 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xf0f0f0f00f0f0f0ff0f0f0f00f0f0f0f, 0), (0xf0f0f0f000000000f0f0f0f0, 28)], [(0xf0f0f0f000000000f0f0f0f00000000, 28)])
def moveStage14 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xff00ff00ff00ff0000ff00ff00ff00ff, 0), (0xff00ff00ff00ff00, 56)], [(0xff00ff00ff00ff0000000000000000, 56)])
def moveStage15 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xcc33cc33cc33cc33cc33cc33cc33cc33, 0), (0xcc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0x33003300330033003300330033003300, 6)])
def moveStage16 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xf00ff00ff00ff00ff00ff00ff00ff00f, 0), (0xf000f000f000f000f000f000f000f0, 4)], [(0xf000f000f000f000f000f000f000f00, 4)])
def moveStages : Array (List (Nat × Nat) × List (Nat × Nat)) := #[moveStage0, moveStage1, moveStage2, moveStage3, moveStage4, moveStage5, moveStage6, moveStage7, moveStage8, moveStage9, moveStage10, moveStage11, moveStage12, moveStage13, moveStage14, moveStage15, moveStage16]
def sBase : List Nat := [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0xcccccccccccccccccccccccccccccccc, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00ff00ff00ff00ff00, 0xffff0000ffff0000ffff0000ffff0000, 0xffffffff00000000ffffffff00000000, 0xffffffffffffffff0000000000000000]
def sGoal : Nat := 0xfffffffffffc0000fc00a000f0000000
def s0Mask : Nat := 0x8800880088008800
abbrev s0Goal : Nat := sGoal &&& s0Mask
abbrev s0StockWords : List Nat := projectDAGStock s0Mask sBase [2, 4, 5]
def s0Fact : (Nat × List Nat × Nat × Nat) := (s0Mask, s0StockWords, 4, s0Goal)
def s0Cuts : List (Nat × List Nat × Nat × Nat) := []
def s0Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[31, 47, 59, 31, 31, 31, 31, 31, 31, 31, 31, 31, 15, 27, 43, 15, 15, 15, 15, 15, 15, 15, 15, 15], rfl⟩
def s0Sample : (Nat × Nat) := (0x158ec363b158bc1e2f0d87c1e1f, 6)
def s0Witnesses := unpackWitnesses s0StockWords [24107, 292395, 554523]
def s0Links : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x1 0x7 2 1 3 1 1 1
def s0Data : (Nat → Nat × Nat) := fun i => decodeNode 1 4 0xe i
def s0Tags := dagTraceTags s0Mask 6 (dagTagBases s0StockWords 0x3cccf 0x28485 6) 3 s0Data
def s0States := dagTrace s0Mask s0StockWords 3 s0Data
def s0MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := []
def s0Moves := dagMoves s0MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Autos : DagMovesOK s0Mask s0Goal 128 s0Moves := dagMovesOfCheck (by decide +kernel)
def s0Choices : Nat → Nat := fun _ => 0

def s0Check := fun i => dagCheckNode s0Mask s0Goal s0Chart (dagKnownCloses s0Goal (valuePick s0Cuts (s0Choices i))) 1 s0States s0Moves s0Links s0Sample s0Tags i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Roots : dagCheckRoots s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) s0Witnesses (dagRef 1 s0States s0Moves s0Links 0) s0StockWords 3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Blocks : treeBlock 0 1 s0Check = true := by decide +kernel
theorem s0Known : Known s0Cuts := show Known [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Stock : Lower s0Mask s0StockWords s0Goal 4 := by
  apply lowerDag (choices := s0Choices) _ _ _ _ s0Autos _ _ _ s0Known _ s0Roots s0Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s0StockWords; decide +kernel
  · decide +kernel
  · simp only [s0Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    exact False.elim h
def s1Mask : Nat := 0x111100000000000011110000
abbrev s1Goal : Nat := sGoal &&& s1Mask
abbrev s1StockWords : List Nat := projectDAGStock s1Mask sBase [2, 3, 6]
def s1Fact : (Nat × List Nat × Nat × Nat) := (s1Mask, s1StockWords, 4, s1Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Stock : Lower s1Mask s1StockWords s1Goal 4 := dagShiftLower (width := 128) (moveSchedule moveStages [0, 1, 2, 3]) s0Stock (by decide +kernel)
def s2Mask : Nat := 0x222200000000000022220000
abbrev s2Goal : Nat := sGoal &&& s2Mask
abbrev s2StockWords : List Nat := projectDAGStock s2Mask sBase [2, 3, 6]
def s2Fact : (Nat × List Nat × Nat × Nat) := (s2Mask, s2StockWords, 4, s2Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Stock : Lower s2Mask s2StockWords s2Goal 4 := dagShiftLower (width := 128) (moveSchedule moveStages [0, 1, 3]) s0Stock (by decide +kernel)
def s3Mask : Nat := 0x4000400040004000400040004000400
abbrev s3Goal : Nat := sGoal &&& s3Mask
abbrev s3StockWords : List Nat := projectDAGStock s3Mask sBase [4, 5, 6]
def s3Fact : (Nat × List Nat × Nat × Nat) := (s3Mask, s3StockWords, 4, s3Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Stock : Lower s3Mask s3StockWords s3Goal 4 := dagShiftLower (width := 128) (moveSchedule moveStages [4, 0, 5, 1, 2, 6, 7]) s0Stock (by decide +kernel)
def s4Mask : Nat := 0x8000800080008000800080008000800
abbrev s4Goal : Nat := sGoal &&& s4Mask
abbrev s4StockWords : List Nat := projectDAGStock s4Mask sBase [4, 5, 6]
def s4Fact : (Nat × List Nat × Nat × Nat) := (s4Mask, s4StockWords, 4, s4Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Stock : Lower s4Mask s4StockWords s4Goal 4 := dagShiftLower (width := 128) (moveSchedule moveStages [4, 0, 5, 1, 6, 7]) s0Stock (by decide +kernel)
def s5Mask : Nat := 0x8888888888888888
abbrev s5Goal : Nat := sGoal &&& s5Mask
abbrev s5StockWords : List Nat := projectDAGStock s5Mask sBase [2, 3, 4, 5]
def s5Witnesses := unpackWitnesses s5StockWords [24107, 294455, 554539, 816667]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Stock : Lower s5Mask s5StockWords s5Goal 5 := by
  apply essentialLift (witnesses := s5Witnesses) (cut := s0Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s0StockWords) (by decide +kernel)
  · exact s0Stock
  · decide +kernel
def s6Mask : Nat := 0xaa00aa00aa00aa00
abbrev s6Goal : Nat := sGoal &&& s6Mask
abbrev s6StockWords : List Nat := projectDAGStock s6Mask sBase [1, 2, 4, 5]
def s6Witnesses := unpackWitnesses s6StockWords [293433, 554539, 816667, 30265]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Stock : Lower s6Mask s6StockWords s6Goal 5 := by
  apply essentialLift (witnesses := s6Witnesses) (cut := s0Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s0StockWords) (by decide +kernel)
  · exact s0Stock
  · decide +kernel
def s7Mask : Nat := 0xcc00cc00cc00cc00
abbrev s7Goal : Nat := sGoal &&& s7Mask
abbrev s7StockWords : List Nat := projectDAGStock s7Mask sBase [0, 2, 4, 5]
def s7Fact : (Nat × List Nat × Nat × Nat) := (s7Mask, s7StockWords, 5, s7Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Stock : Lower s7Mask s7StockWords s7Goal 5 := dagShiftLower (width := 128) (moveSchedule moveStages [8, 4]) s6Stock (by decide +kernel)
def s8Mask : Nat := 0x111111110000000011111111
abbrev s8Goal : Nat := sGoal &&& s8Mask
abbrev s8StockWords : List Nat := projectDAGStock s8Mask sBase [2, 3, 4, 6]
def s8Fact : (Nat × List Nat × Nat × Nat) := (s8Mask, s8StockWords, 5, s8Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Stock : Lower s8Mask s8StockWords s8Goal 5 := dagShiftLower (width := 128) (moveSchedule moveStages [0, 1, 2, 3]) s5Stock (by decide +kernel)
def s9Mask : Nat := 0x222222220000000022222222
abbrev s9Goal : Nat := sGoal &&& s9Mask
abbrev s9StockWords : List Nat := projectDAGStock s9Mask sBase [2, 3, 4, 6]
def s9Fact : (Nat × List Nat × Nat × Nat) := (s9Mask, s9StockWords, 5, s9Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Stock : Lower s9Mask s9StockWords s9Goal 5 := dagShiftLower (width := 128) (moveSchedule moveStages [0, 1, 3]) s5Stock (by decide +kernel)
def s10Mask : Nat := 0x555500000000000055550000
abbrev s10Goal : Nat := sGoal &&& s10Mask
abbrev s10StockWords : List Nat := projectDAGStock s10Mask sBase [1, 2, 3, 6]
def s10Witnesses := unpackWitnesses s10StockWords [305232, 569424, 42064, 832538]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Stock : Lower s10Mask s10StockWords s10Goal 5 := by
  apply essentialLift (witnesses := s10Witnesses) (cut := s1Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s1StockWords) (by decide +kernel)
  · exact s1Stock
  · decide +kernel
def s11Mask : Nat := 0x5050000050500000505000005050000
abbrev s11Goal : Nat := sGoal &&& s11Mask
abbrev s11StockWords : List Nat := projectDAGStock s11Mask sBase [1, 3, 5, 6]
def s11Fact : (Nat × List Nat × Nat × Nat) := (s11Mask, s11StockWords, 6, s11Goal)
def s11Cuts : List (Nat × List Nat × Nat × Nat) := []
def s11Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[82, 88, 112, 58, 82, 82, 82, 82, 82, 82, 82, 82, 26, 50, 56, 80, 26, 26, 26, 26, 26, 26, 26, 26], rfl⟩
def s11Sample : (Nat × Nat) := (0x1c1e0a07028160a05209148703a190e8343a, 8)
def s11Witnesses := unpackWitnesses s11StockWords [42064, 307280, 581712, 847928]
def s11Links : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x301 0x492c362023141008000f 6 3 12 3 1 3
def s11Data : (Nat → Nat × Nat) := fun i => decodeNode 3 15 0x4961620262840208078 i
def s11Tags := dagTraceTags s11Mask 8 (dagTagBases s11StockWords 0xf8c7a71f 0x7086850b 8) 5 s11Data
def s11States := dagTrace s11Mask s11StockWords 5 s11Data
def s11MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := []
def s11Moves := dagMoves s11MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Autos : DagMovesOK s11Mask s11Goal 128 s11Moves := dagMovesOfCheck (by decide +kernel)
def s11Choices : Nat → Nat := fun _ => 0

def s11Check := fun i => dagCheckNode s11Mask s11Goal s11Chart (dagKnownCloses s11Goal (valuePick s11Cuts (s11Choices i))) 5 s11States s11Moves s11Links s11Sample s11Tags i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Roots : dagCheckRoots s11Mask s11Goal s11Chart (dagKnownCloses s11Goal s11Cuts) s11Witnesses (dagRef 5 s11States s11Moves s11Links 0) s11StockWords 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Blocks : treeBlock 0 5 s11Check = true := by decide +kernel
theorem s11Known : Known s11Cuts := show Known [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Stock : Lower s11Mask s11StockWords s11Goal 6 := by
  apply lowerDag (choices := s11Choices) _ _ _ _ s11Autos _ _ _ s11Known _ s11Roots s11Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s11StockWords; decide +kernel
  · decide +kernel
  · simp only [s11Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    exact False.elim h
def s12Mask : Nat := 0xa0a00000a0a00000a0a00000a0a0000
abbrev s12Goal : Nat := sGoal &&& s12Mask
abbrev s12StockWords : List Nat := projectDAGStock s12Mask sBase [1, 3, 5, 6]
def s12Fact : (Nat × List Nat × Nat × Nat) := (s12Mask, s12StockWords, 6, s12Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Stock : Lower s12Mask s12StockWords s12Goal 6 := dagShiftLower (width := 128) (moveSchedule moveStages [2]) s11Stock (by decide +kernel)
def s13Mask : Nat := 0x11110000111100001111000011110000
abbrev s13Goal : Nat := sGoal &&& s13Mask
abbrev s13StockWords : List Nat := projectDAGStock s13Mask sBase [2, 3, 5, 6]
def s13Fact : (Nat × List Nat × Nat × Nat) := (s13Mask, s13StockWords, 5, s13Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Stock : Lower s13Mask s13StockWords s13Goal 5 := dagShiftLower (width := 128) (moveSchedule moveStages [9, 5, 10, 11]) s10Stock (by decide +kernel)
def s14Mask : Nat := 0x44004400440044004400440044004400
abbrev s14Goal : Nat := sGoal &&& s14Mask
abbrev s14StockWords : List Nat := projectDAGStock s14Mask sBase [2, 4, 5, 6]
def s14Fact : (Nat × List Nat × Nat × Nat) := (s14Mask, s14StockWords, 5, s14Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Stock : Lower s14Mask s14StockWords s14Goal 5 := dagShiftLower (width := 128) (moveSchedule moveStages [12, 13, 14, 5, 1, 11]) s10Stock (by decide +kernel)
def s15Mask : Nat := 0x5050505050505050505050505050505
abbrev s15Goal : Nat := sGoal &&& s15Mask
abbrev s15StockWords : List Nat := projectDAGStock s15Mask sBase [1, 3, 4, 5, 6]
def s15Fact : (Nat × List Nat × Nat × Nat) := (s15Mask, s15StockWords, 8, s15Goal)
def s15Cuts : List (Nat × List Nat × Nat × Nat) := [s11Fact, s3Fact]
def s15Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[96, 82, 88, 58, 96, 96, 96, 96, 96, 96, 96, 96, 26, 42, 50, 56, 74, 80, 26, 26, 26, 26, 26, 26], rfl⟩
def s15Sample : (Nat × Nat) := (0x1c1e0a070191c0946a151a894681c1a080602816090581c160a0522114824521c0e8643a150e8343a, 18)
def s15Witnesses := unpackWitnesses s15StockWords [42064, 307280, 570442, 843856, 1110072]
def s15Links : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x54c0000918000000798000000003483801 0x3e1c4d8806628c63cd99e2c0f0f8712620118a0f0e05258ec396e1c2a4dd3266892d349654cce864f131428199009c2010001f 9 4 12 4 1 4
def s15Data : (Nat → Nat × Nat) := fun i => decodeNode 4 16 0xc391c38163cb03cb9371933192d1c38792c103310271c38292c2008101f0 i
def s15Tags := dagTraceTags s15Mask 18 (dagTagBases s15StockWords 0x3fff0ff03f83ff9ee3c607f 0x15760aa23b8add9e62cf037 18) 7 s15Data
def s15States := dagTrace s15Mask s15StockWords 7 s15Data
def s15Move0Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 3, 2, 1, 4, 5, 6] 0 i.val)
def s15Move0Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 3, 2, 1, 4, 5, 6] 0 i.val)
def s15MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := [((moveSchedule moveStages [15]), s15Move0Map, s15Move0Inverse)]
def s15Moves := dagMoves s15MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Autos : DagMovesOK s15Mask s15Goal 128 s15Moves := dagMovesOfCheck (by decide +kernel)
def s15Choices : Nat → Nat := fun _ => 3

def s15Check := fun i => dagCheckNode s15Mask s15Goal s15Chart (dagKnownCloses s15Goal (valuePick s15Cuts (s15Choices i))) 15 s15States s15Moves s15Links s15Sample s15Tags i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Roots : dagCheckRoots s15Mask s15Goal s15Chart (dagKnownCloses s15Goal s15Cuts) s15Witnesses (dagRef 15 s15States s15Moves s15Links 0) s15StockWords 7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Blocks : treeBlock 0 15 s15Check = true := by decide +kernel
theorem s15Known : Known s15Cuts := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s3Stock) s11Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Stock : Lower s15Mask s15StockWords s15Goal 8 := by
  apply lowerDag (choices := s15Choices) _ _ _ _ s15Autos _ _ _ s15Known _ s15Roots s15Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s15StockWords; decide +kernel
  · decide +kernel
  · simp only [s15Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def s16Mask : Nat := 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
abbrev s16Goal : Nat := sGoal &&& s16Mask
abbrev s16StockWords : List Nat := projectDAGStock s16Mask sBase [1, 3, 4, 5, 6]
def s16Fact : (Nat × List Nat × Nat × Nat) := (s16Mask, s16StockWords, 8, s16Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Stock : Lower s16Mask s16StockWords s16Goal 8 := dagShiftLower (width := 128) (moveSchedule moveStages [2]) s15Stock (by decide +kernel)
def s17Mask : Nat := 0x11111111111111111111111111111111
abbrev s17Goal : Nat := sGoal &&& s17Mask
abbrev s17StockWords : List Nat := projectDAGStock s17Mask sBase [2, 3, 4, 5, 6]
def s17Fact : (Nat × List Nat × Nat × Nat) := (s17Mask, s17StockWords, 7, s17Goal)
def s17Cuts : List (Nat × List Nat × Nat × Nat) := [s8Fact, s13Fact]
def s17Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[96, 28, 84, 88, 96, 96, 96, 96, 96, 96, 96, 96, 44, 52, 56, 76, 80, 44, 44, 44, 44, 44, 44, 44], rfl⟩
def s17Sample : (Nat × Nat) := (0x7078281c0986c161b0a05824160a0542215028541c0f0683c160f0181c, 13)
def s17Witnesses := unpackWitnesses s17StockWords [43088, 307280, 571468, 1110072, 843856]
def s17Links : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0xe1 0x58714c50804001f 5 2 12 2 1 2
def s17Data : (Nat → Nat × Nat) := fun i => decodeNode 2 14 0x30e1008407c i
def s17Tags := dagTraceTags s17Mask 13 (dagTagBases s17StockWords 0x1ff0f0767fef1e67f 0xde09076572d16637 13) 6 s17Data
def s17States := dagTrace s17Mask s17StockWords 6 s17Data
def s17Move0Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 3, 2, 4, 5, 6] 0 i.val)
def s17Move0Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 3, 2, 4, 5, 6] 0 i.val)
def s17MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := [((moveSchedule moveStages [16]), s17Move0Map, s17Move0Inverse)]
def s17Moves := dagMoves s17MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17Autos : DagMovesOK s17Mask s17Goal 128 s17Moves := dagMovesOfCheck (by decide +kernel)
def s17Choices : Nat → Nat := fun _ => 3

def s17Check := fun i => dagCheckNode s17Mask s17Goal s17Chart (dagKnownCloses s17Goal (valuePick s17Cuts (s17Choices i))) 3 s17States s17Moves s17Links s17Sample s17Tags i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17Roots : dagCheckRoots s17Mask s17Goal s17Chart (dagKnownCloses s17Goal s17Cuts) s17Witnesses (dagRef 3 s17States s17Moves s17Links 0) s17StockWords 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17Blocks : treeBlock 0 3 s17Check = true := by decide +kernel
theorem s17Known : Known s17Cuts := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s13Stock) s8Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17Stock : Lower s17Mask s17StockWords s17Goal 7 := by
  apply lowerDag (choices := s17Choices) _ _ _ _ s17Autos _ _ _ s17Known _ s17Roots s17Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s17StockWords; decide +kernel
  · decide +kernel
  · simp only [s17Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def s18Mask : Nat := 0x55550000555500005555000055550000
abbrev s18Goal : Nat := sGoal &&& s18Mask
abbrev s18StockWords : List Nat := projectDAGStock s18Mask sBase [1, 2, 3, 5, 6]
def s18Fact : (Nat × List Nat × Nat × Nat) := (s18Mask, s18StockWords, 8, s18Goal)
def s18Cuts : List (Nat × List Nat × Nat × Nat) := [s11Fact, s1Fact]
def s18Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[28, 82, 84, 88, 112, 58, 28, 28, 28, 28, 28, 28, 54, 26, 56, 80, 54, 54, 54, 54, 54, 54, 54, 54], rfl⟩
def s18Sample : (Nat × Nat) := (0x1c1e06c761b1d0a0701c1c0345a28160a0540a150a0521b0f8703c1a0f0703a1b0e8343a0d0782c1c, 18)
def s18Witnesses := unpackWitnesses s18StockWords [305232, 569424, 42064, 843856, 1110072]
def s18Links : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x54c00000048c0000798000000003483801 0x9e1c1e4b06629a634598e28070f871292c118a0f0e04c40ec396e1c564de3258c6374b19d18ad0c426620281b9007c2010001f 9 4 12 4 1 4
def s18Data : (Nat → Nat × Nat) := fun i => decodeNode 4 16 0xc391c381637131ca01ca63316211c3876201037101f1c3826202008101f0 i
def s18Tags := dagTraceTags s18Mask 18 (dagTagBases s18StockWords 0x3ff00f83f218ff61b8d119e 0x4d00e83e2305660aa5908f 18) 7 s18Data
def s18States := dagTrace s18Mask s18StockWords 7 s18Data
def s18Move0Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 5, 2, 3, 4, 1, 6] 0 i.val)
def s18Move0Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 5, 2, 3, 4, 1, 6] 0 i.val)
def s18MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := [((moveSchedule moveStages [9]), s18Move0Map, s18Move0Inverse)]
def s18Moves := dagMoves s18MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Autos : DagMovesOK s18Mask s18Goal 128 s18Moves := dagMovesOfCheck (by decide +kernel)
def s18Choices : Nat → Nat := fun _ => 3

def s18Check := fun i => dagCheckNode s18Mask s18Goal s18Chart (dagKnownCloses s18Goal (valuePick s18Cuts (s18Choices i))) 15 s18States s18Moves s18Links s18Sample s18Tags i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Roots : dagCheckRoots s18Mask s18Goal s18Chart (dagKnownCloses s18Goal s18Cuts) s18Witnesses (dagRef 15 s18States s18Moves s18Links 0) s18StockWords 7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Blocks : treeBlock 0 15 s18Check = true := by decide +kernel
theorem s18Known : Known s18Cuts := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s1Stock) s11Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Stock : Lower s18Mask s18StockWords s18Goal 8 := by
  apply lowerDag (choices := s18Choices) _ _ _ _ s18Autos _ _ _ s18Known _ s18Roots s18Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s18StockWords; decide +kernel
  · decide +kernel
  · simp only [s18Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def s19Mask : Nat := 0xaaaa0000aaaa0000aaaa0000aaaa0000
abbrev s19Goal : Nat := sGoal &&& s19Mask
abbrev s19StockWords : List Nat := projectDAGStock s19Mask sBase [1, 2, 3, 5, 6]
def s19Fact : (Nat × List Nat × Nat × Nat) := (s19Mask, s19StockWords, 8, s19Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19Stock : Lower s19Mask s19StockWords s19Goal 8 := dagShiftLower (width := 128) (moveSchedule moveStages [2]) s18Stock (by decide +kernel)
def s20Mask : Nat := 0xcc00cc00cc00cc00cc00cc00cc00cc00
abbrev s20Goal : Nat := sGoal &&& s20Mask
abbrev s20StockWords : List Nat := projectDAGStock s20Mask sBase [0, 2, 4, 5, 6]
def s20Fact : (Nat × List Nat × Nat × Nat) := (s20Mask, s20StockWords, 7, s20Goal)
def s20Cuts : List (Nat × List Nat × Nat × Nat) := [s7Fact, s14Fact, s4Fact]
def s20Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[30, 58, 90, 106, 47, 30, 30, 30, 30, 30, 30, 30, 79, 27, 43, 46, 79, 79, 79, 79, 79, 79, 79, 79], rfl⟩
def s20Sample : (Nat × Nat) := (0x279bc5c6e2797c965b0d96c5c3e0d0e85c2f158bc341e, 10)
def s20Witnesses := unpackWitnesses s20StockWords [286251, 573007, 24110, 843343, 1104942]
def s20Links : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x61 0xa4b0b10001f 4 2 12 2 1 2
def s20Data : (Nat → Nat × Nat) := fun i => decodeNode 2 14 0x24b1620407c i
def s20Tags := dagTraceTags s20Mask 10 (dagTagBases s20StockWords 0x3e0c78f9e5ee6 0x2c045829e52e2 10) 6 s20Data
def s20States := dagTrace s20Mask s20StockWords 6 s20Data
def s20MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := []
def s20Moves := dagMoves s20MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Autos : DagMovesOK s20Mask s20Goal 128 s20Moves := dagMovesOfCheck (by decide +kernel)
def s20Choices : Nat → Nat := fun _ => 7

def s20Check := fun i => dagCheckNode s20Mask s20Goal s20Chart (dagKnownCloses s20Goal (valuePick s20Cuts (s20Choices i))) 3 s20States s20Moves s20Links s20Sample s20Tags i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Roots : dagCheckRoots s20Mask s20Goal s20Chart (dagKnownCloses s20Goal s20Cuts) s20Witnesses (dagRef 3 s20States s20Moves s20Links 0) s20StockWords 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Blocks : treeBlock 0 3 s20Check = true := by decide +kernel
theorem s20Known : Known s20Cuts := extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s4Stock) s14Stock) s7Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Stock : Lower s20Mask s20StockWords s20Goal 7 := by
  apply lowerDag (choices := s20Choices) _ _ _ _ s20Autos _ _ _ s20Known _ s20Roots s20Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s20StockWords; decide +kernel
  · decide +kernel
  · simp only [s20Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel
def s21Mask : Nat := 0x33333333333333333333333333333333
abbrev s21Goal : Nat := sGoal &&& s21Mask
abbrev s21StockWords : List Nat := projectDAGStock s21Mask sBase [0, 2, 3, 4, 5, 6]
def s21Fact : (Nat × List Nat × Nat × Nat) := (s21Mask, s21StockWords, 8, s21Goal)
def s21Witnesses := unpackWitnesses s21StockWords [305745, 569937, 834125, 23084, 1106513, 1372729]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21Stock : Lower s21Mask s21StockWords s21Goal 8 := by
  apply essentialLift (witnesses := s21Witnesses) (cut := s17Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s17StockWords) (by decide +kernel)
  · exact s17Stock
  · decide +kernel
def s22Mask : Nat := 0x55555555555555555555555555555555
abbrev s22Goal : Nat := sGoal &&& s22Mask
abbrev s22StockWords : List Nat := projectDAGStock s22Mask sBase [1, 2, 3, 4, 5, 6]
def s22Fact : (Nat × List Nat × Nat × Nat) := (s22Mask, s22StockWords, 10, s22Goal)
def s22Cuts : List (Nat × List Nat × Nat × Nat) := [s15Fact, s18Fact, s17Fact, s14Fact, s8Fact]
def s22Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[96, 28, 82, 84, 88, 58, 96, 96, 96, 96, 96, 96, 46, 54, 78, 26, 56, 80, 46, 46, 46, 46, 46, 46], rfl⟩
def s22Sample : (Nat × Nat) := (0x6c7e1c1e8347a281e070781b1d86c741a1d06c72191c8a0701c1c09c6e171b89c6c261b09c6a271988c66171984c661b1909c5e0d168a0582716094581c16030580b158a054221506c542814884520d1486c3e170f8703c1b0f0683c170f0703a190e85c3a0d0e86c1e0d0782c1e1b070181c, 51)
def s22Witnesses := unpackWitnesses s22StockWords [305232, 569424, 834638, 42064, 1106000, 1372216]
def s22Links : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0x15ca0000000000000000503800000000000027c32e8941800000126100000000011e4000470620c000000000000104600040080000007f0ba2dc840007108001bc40000000000000d45652b189844c015e10000000ba100000000000005c080016c2a870002984000000511232c00000045080010860000001f8c0000000001f040000000001c180006c200000000006820000000c8400000014a4a020002708000982463000110400000000010847860001c100000003420000c840000001710898060001 0x6f7a6b53d2569e88a894d494a49224b06069a16314790213c00997de8ab2f44344a197a4fcb125a4692c121a1880cac28628ec0437501fba00adcc04ee40136d008384941bde88d2c3e5e61c37192488c40d804a0900434250198c80c4340687a2333d1195870423146401b313d11aa4a0d2f4e6731a0f98818c668c20345f9282f3d38c52823c92c5d0252e009875870106205700e2d3d1565e88a09434849f95a4b471258283430f195838c516007eac027537a427b1214de889cc485102427bd11398709a92c4731f26009951e88a4c485061c25a52118c7c84628381942098a0dc6507e31c474a41f0c70e80207e63c3d312213d1105870806203e1a1150c50f003c0c0083a0081c3d10dd87093250487a2232538a52588a64244310218c78ec6387201e3600e028020cc68069250327a518b0e0be4a05092c2e3271518a0b24a056f44294a51424f89c09c4c0421d7a202188084c68400341d7a201988091e8a46f44226218fb0fc7987238c380218a0d810c6806e2ef48177a20a812061e882cc481461c09494038650212500f7a206a52821e880892c087a201a4b01863808f440361c05bd1429e8812c430761c0298fc08c40eef45717a235b10d8187eb6c395561c25190cd4c7e606372d31992988464c40260431101b86007c040100003f 13 5 13 7 1 5
def s22Data : (Nat → Nat × Nat) := fun i => decodeNode 7 20 0x2178013787a281021f201ff2015f2013f2009f27a2019286c7a26c324ec0086d0256c62181928617a7617a26831a617a26461c6401b6419a617a26201a6161f819285c7a75c0255c0135c61c817a2d67a25601fd600e57013d661c017a24b7a2536244b0245161c4b7a24c61c4c4964c0134c4a44b32181928367a2364a4474a736321363103618f367a23c61c3c3103c31e3f1a13c3123d00f3c18e360083a00f367a23761c3700e3631f81928311a0337a53161c3131b819282e3272e31981928267a2263142a4a52649f260272602126310817a29a7a21a6219a31a2001a2061f9a61c9a7a21d61c1a0219a01b9a310017a2147a217624140241561c14021819281201b819280d7a20d1940e4a50d00f817a2827a202621827a20861c0218e0631f827a20361c03310020040101f80 i
def s22Tags := dagTraceTags s22Mask 51 (dagTagBases s22StockWords 0x3ffffffffc0007ffffe0007fe0fff003ffffffff01f07f01fffe1c3df81e3f0ff2667d823e1fc 0x40af8b8d800067ea0e0847fd2fff0059edbb7cd03fa6f02cda61e3ff916372bd3677fb25eafe 51) 9 s22Data
def s22States := dagTrace s22Mask s22StockWords 9 s22Data
def s22MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := []
def s22Moves := dagMoves s22MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Autos : DagMovesOK s22Mask s22Goal 128 s22Moves := dagMovesOfCheck (by decide +kernel)
def s22Choices : Nat → Nat := fun i => unpack 0xf8000000e820000f8880d80009037b01008980600026506c05000005fc004200500000000001000002f600201b0436000100011601900050003011e006c00f83600011f00d001808000fe7 5 i

def s22Check := fun i => dagCheckNode s22Mask s22Goal s22Chart (dagKnownCloses s22Goal (valuePick s22Cuts (s22Choices i))) 122 s22States s22Moves s22Links s22Sample s22Tags i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Roots : dagCheckRoots s22Mask s22Goal s22Chart (dagKnownCloses s22Goal s22Cuts) s22Witnesses (dagRef 122 s22States s22Moves s22Links 0) s22StockWords 9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block0 : treeBlock 0 64 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block64 : treeBlock 64 58 s22Check = true := by decide +kernel
theorem s22Verified : treeBlock 0 122 s22Check = true := (@treeBlock_merge 0 64 58 s22Check s22Block0 s22Block64)
theorem s22Blocks : treeBlock 0 122 s22Check = true := s22Verified
theorem s22Known : Known s22Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s8Stock) s14Stock) s17Stock) s18Stock) s15Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Stock : Lower s22Mask s22StockWords s22Goal 10 := by
  apply lowerDag (choices := s22Choices) _ _ _ _ s22Autos _ _ _ s22Known _ s22Roots s22Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s22StockWords; decide +kernel
  · decide +kernel
  · simp only [s22Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s23Mask : Nat := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
abbrev s23Goal : Nat := sGoal &&& s23Mask
abbrev s23StockWords : List Nat := projectDAGStock s23Mask sBase [1, 2, 3, 4, 5, 6]
def s23Fact : (Nat × List Nat × Nat × Nat) := (s23Mask, s23StockWords, 10, s23Goal)
def s23Cuts : List (Nat × List Nat × Nat × Nat) := [s16Fact, s19Fact, s9Fact, s0Fact]
def s23Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[97, 29, 45, 83, 85, 89, 59, 97, 97, 97, 97, 97, 55, 79, 27, 43, 57, 81, 55, 55, 55, 55, 55, 55], rfl⟩
def s23Sample : (Nat × Nat) := (0x367b289e472791b9dc6e751a9d46673289c47271279bc9e6d279ac566b149a49e672399c4e672797c365b289649e591c96432591b95c2e57289548a552894c86531b8fc723d1b8f46a3d1c8ec663b158ec363b278bc562f138bc4a2d068b46e1f0d87c2e1f1b8741a1d, 47)
def s23Witnesses := unpackWitnesses s23StockWords [305745, 569937, 835151, 1106513, 42577, 1372729]
def s23Links : (Nat → Nat → Option (Nat × Nat)) := 
  dagLookupLinks 0xea2000dc7000da1000000000d62c68000000c41000be3000000000b45000b02000000ae198b0000009420000000008e30008648220000000007e20007c17440007210000006c30000000006636410006210000005e20005c14e70004c10000004a14620000000000003e40000003a20000003810000003420003212a4034001 0x27bd3501e8888f453f7a213a4fc812582033f0718a2900fd3069098f441f3102849413de8886c384e3248f18813409496048060042430e124c688e3344601a2249410de9c529411d496210098718700a6203d00e203d14fde88709433149f9224b46d2582e3430c195820c50f807e78027376241c8120dd8706c92c350131d3120e187068948330241798a0b06505ec382e3101630e0c5e88606422d18e158070a58704f2502349613193891e884693e220210e3d107c69038f44033100d0cf081e883cc431d61c8db0e03c666043141901b8bb0e0506282a0281300e0849403d2581632a0e027063d102c07c0af44057a201a4b00d8700ef44066218230e008c40a6f45517a225310d1587e82c393b61c19190ca8c7e506372531990988460c402c0431201f8880dc340661401f0900d840024040100003f 12 5 13 7 1 5
def s23Data : (Nat → Nat × Nat) := fun i => decodeNode 7 20 0x7a28101fd27a2019284b7a24b324cb0254b7a24c0244b6218131a4661c4819a4601a4661f81928427a7420134261c817a2bc7a23c01fbc00e3d013bc61c01624330243961c3361c3549635013354a43302433321817a22b3212b61c2e3102e18e2b61c2c00e2b31f8161c2931b819282632726319817a22249f2202122310817a2191a41f6219961c997a21c61c1919e1a01b993100161c17021810141318a1400e1301f8101b819280e4960e0270e019817a20b01f0b00f8100d81004817a202621827a20561c0261c03310020040101f80 i
def s23Tags := dagTraceTags s23Mask 47 (dagTagBases s23StockWords 0x3ffffffe00007fffc003ffe0ff807ffff83fc0f8fc0ffffc718f079e1ffc92df0ce3f9c 0x105cd61e01001f464283f9d2ff8037d7e83d41fcdc04bca471cf269617bcd3df4c69f9e 47) 9 s23Data
def s23States := dagTrace s23Mask s23StockWords 9 s23Data
def s23MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := []
def s23Moves := dagMoves s23MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23Autos : DagMovesOK s23Mask s23Goal 128 s23Moves := dagMovesOfCheck (by decide +kernel)
def s23Choices : Nat → Nat := fun i => unpack 0xf0b800007ff0eff048f030007f050009ff0000a0bb0f04f004bb0000300b0ff0eff004f00fffb8030bf3 4 i

def s23Check := fun i => dagCheckNode s23Mask s23Goal s23Chart (dagKnownCloses s23Goal (valuePick s23Cuts (s23Choices i))) 84 s23States s23Moves s23Links s23Sample s23Tags i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23Roots : dagCheckRoots s23Mask s23Goal s23Chart (dagKnownCloses s23Goal s23Cuts) s23Witnesses (dagRef 84 s23States s23Moves s23Links 0) s23StockWords 9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23Block0 : treeBlock 0 64 s23Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23Block64 : treeBlock 64 20 s23Check = true := by decide +kernel
theorem s23Verified : treeBlock 0 84 s23Check = true := (@treeBlock_merge 0 64 20 s23Check s23Block0 s23Block64)
theorem s23Blocks : treeBlock 0 84 s23Check = true := s23Verified
theorem s23Known : Known s23Cuts := extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s0Stock) s9Stock) s19Stock) s16Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23Stock : Lower s23Mask s23StockWords s23Goal 10 := by
  apply lowerDag (choices := s23Choices) _ _ _ _ s23Autos _ _ _ s23Known _ s23Roots s23Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s23StockWords; decide +kernel
  · decide +kernel
  · simp only [s23Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel
def s24Mask : Nat := 0xffffffffffffffffffffffffffffffff
abbrev s24Goal : Nat := sGoal &&& s24Mask
abbrev s24StockWords : List Nat := projectDAGStock s24Mask sBase [0, 1, 2, 3, 4, 5, 6]
def s24Cuts : List (Nat × List Nat × Nat × Nat) := [s22Fact, s23Fact, s16Fact, s19Fact, s21Fact, s20Fact, s12Fact, s7Fact, s2Fact, s4Fact]
def s24Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[96, 28, 82, 84, 88, 45, 58, 96, 96, 96, 96, 96, 55, 79, 27, 43, 46, 57, 81, 55, 55, 55, 55, 55], rfl⟩
def s24Sample : (Nat × Nat) := (0x279fc6e7f171f8727d1c9ec667b0d9ec367a289e472791c1e06e771b1d8a2751b9d4a2731b9cc6673191c8a2711c9c47071199c46271289c0a070279bc9e6e271b85c6e171b0586c279ac966b159ac5c6a279a49669249a47269149a49e672399c6e671399c9e66171984a652219096632198c46632898488602118048602797c2e5f28974a25b2796c965b0d96c365a0d168a2592796496592496472591c164325928960a0582416070580d1609e572395c6e570b95c8c56289549e55229546e5528950a0542795088540a150a2532794c86530d94c2e530b14c265328948a0522794884521c8fc6e3f198fc2e3f1b0f85c3e1c8f46e3d1c8f0703c170f0583c1c8ec6e3b198ec563b0d8ec703a1b0e8663a190e85c3a150e8343a278bc722f1b8bc5c2f158bc4e2f0d8bc1e2f278b4722d160b4562d148b44a2d078b41a2d2787c6e1f0d87c2e1f0787c6e1e17078341e27874721d1b8741e1d06874721c1a0705c1c0d070301c0a070181c, 162)
def s24Witnesses := unpackWitnesses s24StockWords [567889, 832081, 1097295, 24110, 1368657, 304721, 1634873]
def s24Offsets (i : Nat) : Nat :=
  let page := i >>> 7
  unpack (if Nat.blt page 10 then (if Nat.blt page 5 then (if Nat.blt page 2 then (if Nat.blt page 1 then 0x7706000000000000000740c000001c6280000000000d634000000000000000d114000000000000000cc14000003204000000000018a182eca05d020b904000002e01000000000000000000005a080ad1c000000000000000a91000000000000000000000000000000509009d10000000000000000991000000000000000095101165000000000000000000000000000000000010250000000000000000fe100000000000000000000000000000000000ea50000003888000000000000000000006d1000000000000000000000d41800000000000000000000000000000670c0b270158300000000000a8100000000000000000000148200000051040943800000230800000000001102000000000008410000002082000000000000000000003e0c000000f410199402148003000001 else 0xeb021d504000007501000001d10c39c18000000000000000000000000000000000390306d530d984000000000000000d8060000035e080000000001ac0c34a3800000000019e1c3361866810cc820000032a20000000000193083240800000c882000000000000000c412187040000061810c282000000000000000be90000000000000000000017718000005d030b98217204000005b840000000000000005a8400000000000000000000b308000000000000000b108000002c01000000000015e0800000000000000000002ba08570100000000002b410000000000000002a0500000000000000029a184d97091a61200c00000000008f0400000238100000000000000000000000008c861121c0000042c700000000001fc68000000000000000000000000791800000000003c41) else (if Nat.blt page 3 then 0x2a00800000000014f0429a1053208a601000002960800000000000000000000000000001478e2842c50608a0030000027f0400000000013e8400000000009e441361a26b044d408000000000000000000099841308a000000000000000000025e0c00000954912a02253044a40893c30000024d084980800001258224a04482488f830000023d0400000000011c8800000470080000000002350c45a408ac21148422804442380000000000000043e10000010f020000042a48000000000214044241000000000021104000000000104122070440620000000000201080000000000ff84000003fc080000000001f71c0000000000f98800000000007c420f8021ed0c000000000000001eb080000000000f11200000000007784000001dd040000000000ed84000003b01875c1 else (if Nat.blt page 4 then 0x71a18e148000000000000000e0c200000000007040800001c08237b186da70da8300000000006d01000001b304000006ca080000000000000000000d8831ad8e3551800000d5010000035208000000000000003492400000d2010000000000684300000000000000067a2800000000033b080000000000000033a0400000cc880000000000000000000000000000065440ca41194023270400000c885000000000000000c841000003200400000000018f823181c00000000000000000000000000001890c3053400000000017f0e0000000000bc4d000002f00400000bbc1176060000000000000000000000005ca38b5ce00000000005a620b385000000000059a0800001660200000596080000000002bc3c57608adc4000000000056c08ad41000000000054888a882 else 0x11203000004460888a080000221844420488010000021f8243e04000000000000000000087228000000000000000000000000000000000000010c090000000000000010b820000000000000000000000000000084c4104160000040d0c000010301000004090c000000000203840000080c08000000000000000000100c3000004020400000000020082000000000000001ff063f1347b6b0f507000003d30400000f4420000000000794380000000000000078a28f1011e1820000000000f08100000000000000000001de0c3b420000000000000003b010000000000000003af040000000001d2940000000000e8c21d1020000000000e8410000039d1000000000000000000000000000001ca9000000000000000000003930800000e4420000000000720080000))) else (if Nat.blt page 7 then (if Nat.blt page 6 then 0x280244ff049fa113ec227d020000000000000027a0c000009e2180000277844e1389c00937c126f024db0c00001368126c824d8049ae093581000004c9349900931c1000004c508000000000000004c01400000000025f044b818000012d430000000000000012cc20000000000960180000000000000095a180000256020000000000000000000000009521926500000000000000012601000000000091a58000000000000000000123010000000000906480000000000000090210000000000480048f43000000000000000000011e4100000000008f008000000000477048ec0800000000047504000011d012339a466048c4200000230040000000000000022e8645c04000011604000000000000001154300000000008a6100000000004520400001144100000000000000112c6 else 0x301920000000000000000000602040000180410000000000000000000000005f530bca800000000000000000001758f00000000000000000000000000000b84a000002e082000000000000002e0025b334b60196bc1000005ac0cb541000000000000000b4c200000000005a114b3048000000000000000000165c12c71200000b142000000000058904af2815dc2000005740c000015c820000000000000015b062b21056208ac01157820000000000aba0800002ad060000000000000000000000000000154880000055104000000000000000000000001528729d9e0000000000000029c8400000a663000000000053204a583000000000000000000014a820000000000000014a410000051e2c000014684000000000000000000028b86000000000144c40000000000a24080000) else (if Nat.blt page 8 then 0x3788a00000000000000000006ed10dbe71b40f3650c0000000001b241363060000000001b102000000000000001b004000006be080000000000000000000000000000000006b71cd5859aac1000006a22400000000034d8e00000d340800003498e0000000001a4420000000000d1c1800000000000000d1031a14300000000000000000000000067e1c00000000033d080000000000000000000000000000000000000000000000019b4d00000000000000000000000000000000019ac233502669040000000000000065d30c988992820000064124c7e10000031b9000000000018d420000000000c5e300000315886280c00000000000000620200000000000000061b1400000000030b8800000000000000000000000000000000030616000000000000000000000000000000000 else (if Nat.blt page 9 then 0x7e01000001f7c1000007de040000000003ed0800000000000000000007d70c0000000003eb027c640f58d1e9860000000000f442000003d08200000f400800000000000000f3040000000000000000000000003cb827901c0000000000000078c100000000003c582000000000000000000000000f0839ddcd3b80e76e08ed811d9083b10475a2000001d6023ab04754080000000003a88674a1ce9011d1433a20274304e840800003a08273a1ce7209ce0139b8200000e60380000000000000000001ca47393060000000001c9020000072208000000000000000000000001c7c338c0e00000e2e09c581000000000000001c5410000071404000000000384187050c0000000003800a00000df62800000000000000df0180000000006f70400001bd810000000000000000000 else 0x1182222bd2000000000115c080000000008ac08000000000000000000113880000044c08000000000000000000000000000022543000008940400000000043e300000000000000000000000010e4500000000000000000000000043510000010ce1800004330200000000000000431860000000002180342628848100000000000000084314000020fc441f02000000000000000000083a10000020dc30000000000000020d030000000000000020c0441218823050440a0841000000000000002080100000000000000000000000081c1101e68000000000000000000000004040e000000000000000000000000000000000000007fb340000000000000000000ff40800000000000000ff20800000000000000fda6000000000000000000000000000000000000001f909)))) else (if Nat.blt page 15 then (if Nat.blt page 12 then (if Nat.blt page 11 then 0x4d8820000136008000000000000000000000004d68600000000026ac20000099e340000267410000099c040000000000000099b0532c2800000000000001326180000000009920400000000000000000000000000004c39600000000000000000009860400000000000000000000000000000000000000000025d904ba82000012e80a53284a38a00000000025142000009440400000000049e8e0000000000000049c889380526e0800004990a00000000024c024978292e04000000000496829261c00002494149202000000000000004900891f040000245c84861600000000000000000008fc400000000000000000000000000000000008e4600000238c1000000000000000000046f888d2351a01000000000000000000000000466868cb08000023281000008c610000023141 else 0xa9d0c00002a70154c080000152c10000054a82a920c00002a40200000a8f0400002a24600000a880550e08000000000a860550a08000053e1200000000029e8253c8200000000029e0153b82a7604000029a8c00000a69054d00a990400000000014c41297c351a560000146218000051412a270400000000051188000014421287c250f020000000000000050e82a171800002854200000000000000283c6000000000141a127fce000009fe040000000004fc8a9f41400000000000000000000000000004f51400000000027a0200000000013ca18000000000000000000278c2000009d9280000275c200000000013a620000000000000013a40800004e8820000138e500000000000000138c080000000000000137a4800000000000000000026e444dc029b70536c0a6c84) else (if Nat.blt page 13 then 0x2ee1000000bb31400000000000000000000000000005d026000000000000005ce080000000000000000000b9b0400002e48900000b8e1000002e341000000000000002e283000000000170c22dd9000000000016dc42db4100000000016d80800005b5820000000000000000000000016cc2800005ad180000000000000000000b522167aaacf0100000000016760800005971a000016465ac84258f84b1e056322ac60158b82b140c00002c3c500000b0b1000002c281583860000000002c10300000b00115fe0abf8100000af2315e012bbc157702000015d812bac157016000015be0ab78156d86000015ae22b58156a82ad4055925ab20156382ac605584200000000000000157e18000055d0a0000157012ad8255a82ab40400000000055124aa105540080000 else (if Nat.blt page 14 then 0xccd059941b3241000000000198e100000000000000198a132fc600000cbd080000000000000000001978080000000000000195c7000006568200000000032b016530c00000000000000000000000194a080000000000000000003268b000000000000000000000000c9124000031c606349000000000031983631860000000003168900000c580800000000062810c4f0589c080000000000000000000000062508c431c0000000000000000000000030e0b0000000000000000000000000000186040000000000000018523800000000000000000000000000000000000003074c0000000000000030587603200000000002ff8800000000017de7800005f7020000000000000000000be9157b670000000000000017ae22f4c45e5900000000002f2810000000001790100000 else 0x37b056f114dc575b7e30000000000dbb11b664000000000000000000036bc46d70200000000036b4100000da61c000000000000000000000003680600000000000000367c100000d9b11b1c6b634100000d8034000035fc100000d7919af00b5d8200000d70180000000006b60800001ad2180000000000000000000000000000000000000000000000000001aac98000000000d5505aa41800006a68a0000000000000000000000000000350ca69532000000000349840000000001a346000000000000001a320b44c60000000001a2210000000000d0e0c00000000000000d013400000000067d8ccfa04000033dc300000cf01d9de0b3b426760200000000033ac167502ce22000000000066f860000000000000066f02000019ba08000066e02ccf3599c080000))) else (if Nat.blt page 17 then (if Nat.blt page 16 then 0x7830600001e0a080000000000000000000000077f8cef13800003bc017770400001dd810000077582ee519dc418000000000ee00800003b78276b8eec645d7c43af0275c86eb60dd6810000075982ea34000003a80374f04e9c09d1c73a34174602e851dd06100000000000000000000000000000e743c00000000000000e6f15cdc0b9b4173602e6b0400003994600000e6405cc608000073084e600400000000072f82e5139c9a20000072602000000000391080000000000000038f4700000e3c0400000000071d0400001c701000000000000000000038c080000000000000038b04715820000000000000000000e280c0000389c17110a00001c16bb828170482e0804000000000000000000000000000070208dfd1dbf2237e010000000001be82000000000000001be2180000 else 0x82c98000020ae10000000001056060aa080000826130375606c08000081692000000000409c60000000000000000000000000000204c0c070a00000000020360c0603000000000202628000080903011060200c03c18070300429fd4d000000000000001fb678000000000000000000000000000000001f86c000007e1020000000000000000000fbe11f6463eb840000000001f5813eac1000000000000003e9c400000fa50800003e8447cb940000000000000000000f8e2400003e2840000000001f120bde507afb4f55280000000007a78cf4a1400003d20200000f3f2400000000079f02f3d05e6e30000000000f340de6218000000000f2d1000003c84c79002f1f0400003c7810000000001e2a4bc4440000000001e1e10000000000f0b1000003c28100000f0904000000000) else (if Nat.blt page 18 then 0x8e1091be10000000000000011bb0e3664465dc00001192140000000000000118048000045fc100000000000000000000000117b10000045b4e8b506000022d01459c100000000000000458c4000011610a2b048000000001153140000454810000114d140000451c600001146040000000000000000000000044e4d000000000226c1c44a400000000000000000008802400000000000000000000000000000000000000000021fa18000087e030e07000000000086d0c00000000043641000010cc340000431478618400000000043042000010bf0a1742c2e4185c020000216e0800000000000000000042cc4851a00000000000000084f8800000000042703000000000000004254783bbd07310000041c81838830700400000000083314000020ca0800000000000000000000000 else (if Nat.blt page 19 then 0x1332180000000009929a0000000000000098d940000000004c5469870e0000000004c24500000000026043cbfc3970bc000025be1000000000000000000000000000012cf4259c0800009601d2be0800000000095e832bb0800004ae81957972ad0800004aa44000012a80654c100000000000000252c84a54194a020000252024a3c10000128e04000000000000000000251a08000000000000025161000000000127d38000049e050000000000000049c47930a1233b8000048a89913860000244c0800009108a000024400c870490d8321a0642e1c84859088320d124122000009009000000000047f838fd86000023f40800008fc831f510000047d0100000000000000479cd8f1891e2040000000008ed8e0000000000000000000000023ae24720f8e38200000000047181 else 0x4dc050000136f0400004da85000000000000004d8499ad8c000026ae24ce1f))))) 19 (i &&& 127)

def s24Arcs (i : Nat) : Nat :=
  let page := i >>> 7
  unpack (if Nat.blt page 19 then (if Nat.blt page 9 then (if Nat.blt page 4 then (if Nat.blt page 2 then (if Nat.blt page 1 then 0x1ea55007f55c01e496807725001d3d10072c4901c30e006e94901b24b006a65a00d00c805d2500153d10048c3800c98f805d250014bd10046c3800c18f8055250014bd10044c380124940046f4401130e00672510194940062f4f0183d2c05ef45016bd10058c4b015b0fc050c38013a52c04c93f012a4cc04292c00b8cc803b25000ca4b002c32a00ec94003092c00cc940030f4400b494003f25000f3d3c038f4400d993c03464300b988002a01e008494001af4400430e000893e008494000ec38006c94000cc380058ca0011250003bd1000cc3800249400272510094940022f4f007bd1001cc4b00630e001494b004a4cc00a92c00198c81172510444940104f4f03f3d2c0f4f4503abd100e2c4b036b0fc0cec3802ea52c0b293f02924cc09092c020193c068643010188002803200100792ff2514b54941262f4f47bbd2d18ef454473d110eac4b42c30fd054c383f2a53cef294b3ae250ce6493f367a4ccd3492d32224b0ba464f2a3990ca4462b236188089634f1fb8d2c7c03431d40cfc6e033311e0cc83e032b0f10c9c35231f04d0c7811a3150008c5000007f else 0x45012c11203f043d57010d25003e3d1010ac5503530e010895502824b0078659018988010605600f00c802201e0403d1010264103f990006062003ed5700f925a027b0e007494d017a4b00f6032034c94009cf4401730e003a64a00818d80f325103c49400e8f4b0343d100ccc4b02bb0fc09ac38022a53c05a92c00e0cf801e32a03b812c0ec03303a49400e6c4e03918d405862000700780e155c037b16809892c03718d4056620034c940096f4401530e001a636034c940094f44014b0e00d9251035c9400d4f4f0343d100cac4b024b0e008694f01c250c05092c0060ca80c4934030a4d001601c0313d100c2c3803024b00be02a03349400caf4403225380c662902f18a004e62000500780b955c02da5680b462901318800b155c02bc9400ac95a02aa5380a892c02998a404a620004807809d250025bd10048c3800418d809d2500253d10046c3800398d80972500253d10044c3800318d80a32500283d3c09ef45026bd10098c3f024b0e008294f01b250c04292c0028ca808f55c0234940078f59022bd10088c55021b0e0084955020a4b006a64200d80c807cc54) else (if Nat.blt page 3 then 0x5c192416663d04e9880190f44063b0e018893e06124c818c6200540cc8188954060a4c814e3320530cc014a330061255018293e060193014833005f494017ac3805e24b014662605cbd10170c3805798c816e31405ac940168f44059b0e016263e058992015c632057995015c63e05324c014a930053252014a9320564940156f4405530e015294a054192414e63305218941466200510cdc14231404fc94013cc3804ea4b01c7251070c9401c0f4406e313c1b0c4b06b310c1aac3906930e01a294b06724cc19492c064992c18a64906198cc17e62705d988017434b05b0d2416433d0580ccc15a3270500c981383140d349443472500cbbd3c326f4b0c4bd14300f440bcb12c2dac3f0b130e02b494b0a9a4fc29093309e24b027064b09818fc24c63307798c81c862004d8d3812f55c04ac940122c3804bd570120c3804ad57011ec38048d570121250047bd1013355c04c496c12d25004a3d1012695b049253c11c92c04349640f32500363d1008c959019a4b002632a04600f80fb25103c49400e0f4b035bd100b8c4b02c30fc0a2c3801fa53c06492c00f8cf802432a else 0x8f8d0023a03c08dc940230f4a087b0f4210c3807a24b015464e08d00f4230f4408bb10820c64d079988022a62808a0ca021c930086b0f022495a0538d6821cc4e0528d38221250087bd1021ac3e086250821692c080990c1fe63f079188014834e084c940210f44078a4b014664e083312020864c0818c7020293107f18f014435a07e8c701f431c07e18c01f893007ea4c41f662607d0d001fec3d07f25301f231c07ac9401e8f44079b1281e4931078a4b014264e092c944249250090bd3c23cf4b08e3d14232f4408b312822694b088a4fc214931083a4b020a64f081192c20064307c18fc1ee62707b18841e06200500d381d7250073bd101d72500733d1013c94e07498d01cf2500733d1013a94e07749401daf4f0763d141d4f4407430fc1cac3804e19381a8f44066b0e017c92c05a992415863204f98801c4026069bd10198c3805598c81b6c4806d31201b2c4806fa5501bc65406e8d501b694806d19201b2f5806b8d501a9250069bd10196c38064252417a92c05c992416863d05518c813c6200548cc01a0648067a56019b2500663d10196c38063a52417892c)) else (if Nat.blt page 6 then (if Nat.blt page 5 then 0xb525502d06400b381002c925009f3d101ccc38065a5382d92510b5c9402d2f4f0b33d2c2caf450b1bd102c0c4b0abb0fc27ac3809d252c26a93f072a4b019464e0af18d02ba6340af3d102bac380ae24b02283320b0c9402c0f440afa53822663e0ad8ca02a09320ab19502246320acd5702b12500abbd1029ec3e0aaa56829493e0aa24b022263e0618d68220948087a52021c6300a8316821a63c0608d6829c6540600d302186300a58ca021693c0a955702a32500a7b12829a95a0a6253829494a0a4a4b021463c05f8d6828725009fbd10212c3e0a3255028725009f3d10210c3e05ea53828263409fc94027cf4405e253828f2500a2bd3c288f450a13d10280c3f09eb0e020e93205d993816865805c98a016665805c18a026664809dc940274f4409a252825a93e09c993816435805b0c702666280588d6026665409bd57026d25009abd1026895609624f826465a09418f82626200580d6815e328095193015c35a09518f025f55c097494025a956096252825665a094993825064a093988015a35a055996023725008830f4212c3807aa4b0246c540911950240640 else 0xd4012834e03e0c9494430f2500bc3d2c2d6f440acb12c2a4c3f0a3b0e026e94b097a4fc24893e07724b034a04b0d200fc3349540d018c024663c09118c033e3340cd4940322f440b530e028c92c09118c833262006b8d3834555c0d0c94032cf490c83d1033cc550b4b0e033a9550a2a4b03386560cd995433065409098c81da62006b0d3832af440c7b0e02d092c08f8c9832d2590c749402ccc3808f18c83283400c8a55031e64c08ea4f032555c0c8496831d2560bbbd242caf440ac3124288c3809b252423893e07624b01aa65a0c6816831803e0c580c8314026069a5602c92500a1bd10236c4a075b0e030a02808d31203112510c3c9402fef4b0b1bd102c2c4b0a8b0fc284c3809da52c25c93f08ca4f81d492c069193830c04f0c2012c30603f0c100cc30202708c25202f86400bf192022e6300be3d102f6c380bfc9402fac4e08b18f02f43340b919002e26400bb195019e3580b949402e2f44067b1382e0c380b798c42826200748c502f155c0bbc9402eac5a0ba30e02949310a024b0250631074188019c35a0b98cd82dc33406625602c925009fbd101cec38) else (if Nat.blt page 7 then 0xfcc9403eec560fb18803e835a0f90c7847755c11cc96c46f25111a4940466f4b1183d1044ac56110b128434c3e10b996c42264f10518803f634a0f88cf83db55c0f5c9403ccc380f6d5703cac380f5d5703c8c380f4b1803cd55c0f2c9403c8f440f7d5703dd25b0f649403d4f440f4256c3ce94f0f1a4b03b955c0eb494039ec560e631283746560d819283c09600dc99503bc0300ee55703ab2500e9b158396c4a0e2a56837e6560d799283b60310ed00643b06400eb55703ab2500e9315838895a0df195837064a0e9c9403a4f440e8a53836e34a0d70cf839f55c0e7256836c33c0e655703972500e5256839294e0e424b038465a0de8d5836a34a0e3557038af440e230e03866560e118c83823560da0cf835a33205c98a01706280578c7037f2500df3d1037a93e0de0d3816c31c0d98ca036c94c0d9995037555c0dcc940370f440dba55836a93e0da196836435a0d8557035f2500d7255835a65a0d60d6835634e0f0d5703bf25b0eec9443b32500ebbd2c3a8f440e8255839a94a0e3a4f838065a0dd8d5836234a0d50cf83432590c449402d8f44092a4f81c0658 else (if Nat.blt page 8 then 0x1203d1047e92c12b49444ab250129bd3c4a2f44127253c49894b125a50c49492d123a4b048a64f122190c48462b11f18806d72511b249406baf4f1a83d2c694f451a23d1067494f191252c63894318c24fc61a92d17f24b05e264f172990c5b262b161988057834f15a0d0c55832b14d0c7c4ae31e11e8c5046d55c1194940448f561103d2842092c10499583f464a11d318041065411c00f046d55c118c94045ef5610fbd2841e92c0fc992846a03d11955704632501173d5841c92c1039928454940114a500458c3e1153d10452c3811424cc44e92c1030cf83f0332117c94045cf44116b13845663511318d041a6201028d283ee33e1125570446c5a11118d44186201020cf044155c10fc94043cc5a10eb138438c3810c196c42664f10d98d44166201018d28432c6010c30f8428c4810a3d5042cf5510ab150426c3e109255042155c107c94041cf44106b158418c4a105b0f840464a0fb18f840c6341008cd0408c4c0ff8c784029540ffb0f83fc63e0fe989041355c104494040ef44102b158406c3e101188040035a0fe0c783f06340fa8cd03ea9540f998903f555c else 0x159d570565250158315855e6201568d6853631e1542550538334151315053c34014f0d00538624155d570555250154b0e054e95a153255854a94e15224c854692c150996854064e14f8d6853a34e14d8cd84d46581484940504c38137a4b04c464e14b99504be35814aa5005286401498d004ba64c1484940502c3813724b04d264e1473d5051ac5414619505146281448ca050c3281420070505250140bd104da92c13319384b664214000744fcf5413eb1504f895413d18d04ca35813b98f04ee94c12d0d304e662413ab0f04e4624139a4c04e4934137c9404dcf44136a4b04c864e12c99084d72501353d104bec4d134b0e04d094a13399244cc6201328cf44c8314130a5204c064813149404bef4e12f3d104bac3812e18f44b662012d0cc44b231414cc94453125014b3d3c524f4b148bd1451ef44145a53c51094b143a50c50a93f141a4b44fe92c13d993c4f264b13c190c4ec63f13a18ac4e262713818844d86201318d384b03421294940492c38120a4b04a80541294940490c3812024b04a0c54127815049a628124c940490f4411fa4b048cc54121b0f0483250)))) else (if Nat.blt page 14 then (if Nat.blt page 11 then (if Nat.blt page 10 then 0x13598a05f2f5413518a05f0f5413498a04d031c17cc9405f0f4417bb0e05e692c1510c7448c31416e18a05ea3281338c705e6c5413318a05fb55c17e49405daf5917dbd105f4c5617b31505e895517924b05cc64216d18a854e3591508c744c631c1228c504c46281308c704c031c177b1505dc95412f8c705d834c12f18a04ba62812e0c704b662817855705db25a175c9585d5250174bd105d0949173a4b05cc65a1528d3456e3411500c744b031c1220c505c0f4816fbd205b86341710cd05c125016fbd105bcc3816d993848631416e25505b693017255705c7250170b1585bac3c16d1968484314168c94058cc38120a4b05aa94016a19005a3250162b0e048092c167bd5059cc541668150596628163494058af4411fa4b05b125116bc9405acf4f169bd2c5a4f451683d1059894f165252c59294316424fc58e92d16224b057a64f15b190c55e62b11f188055c328161557058325015d3d64580f4415fa55457c92c153996457a62015a8d0855a32a14f8c7853c31c15dd57057525a15cbd6857092c152993456e64115b188056a35a14e8c785626341570cd055c954 else 0x160193c56463715518ac51e62a128988068e04b1a280cc68525419f3d50685250167988051c31e19ebd5068005419f494067af4419e30e059c6201468c784a03141a1c940682f5419fbd10676c5419ba5285986201458c7849c314198a4d064e63419824d064c63419698a06483281950c70666c3c1450cd051231c198c940660f44197a4c465c92c196993862a6201960ca849a3141950c7064f2501933d1064a92c19219386286201450ca459631419cd57067125019bb168626c3819b253866a92c19a18a866462919598a05946201948ca86503291918ca051031e1260c5064064c18f8d3064355c18f495863af44164988050e31e1258c5050c31c18dd570624c3818d2568632629164188050a31e18aa4d06286341420c7062f55c18b4940626c56189312858e92c14198a8494620188816862004e18780a861c01e182494058cc3814124d849292c184a5006106401838100609250162b0e050293612424b050062818649446172501853d3c60cf4b182bd14606f44179253c5ce94316224b057c64f15c190c55262b13f98a848e620181013c60204318000ac5fe01f) else (if Nat.blt page 12 then 0x1be49406f6c381bca5686f094e1bba4c86ec92c1ba99686e864e1b98d686e434e0f90cd874f55d1d2d57074925b1d1494073ec571ce30e073495b1cca53c72a92c1c8996871c64e0f898d835462a1c30d686fc34e1b88ca86c32591ae49546932501a1b164672c5518630e05f895916c24b058265914c98a84ac6201b781386dc0321b680a86d801e1a7c944691250190b13c636c4b18bb0e4616c38178253c5c893716ba4b057664f15998dc55662b14c18a84aa6201b5013c6d204b1b400dc6ce0331b300ac6ca01f1b180706be31c1b155706c32501adbd2869cf441b0255461492c17699645ac62015d0d646bc35615c8d0452c31e1298c506b4c4c1aba5306a664c1a90d006b525016a988052a31e14a0d3052631c1abc9406acf4418498806aa3421a9c9406a4c4e184188052834116a0c506b955c1adc9686b294018324b06b06411aa19005a66201a88d0052431e1a6007069f55c1a7496863ac4d182b0e05d294d16924b052262a1a681586960321823d105a2c3814824d84a492c1a300a06932511a4494067ec4f19c312c62cc39181b0e05f694f171a4dc5a092c else (if Nat.blt page 13 then 0x10124d877265a1e255707866201dc0d6875431e1e0d5707812501dfbd6477cf441deb154778c381dda55477492c1d799647726201dc0d0840032a0d90c78762c541d825503fc3360fe8cd076d55c1dac940768f441d9b0fc764c381d7a56875c93e1d6a4c875892c1d5996875434e0fe0cd87bf55d1eed5707b925b1ed49407b0f571eb3d107a6c571e830fc798c381e5a56c79494f1e2a4b078464e0fd98d836262a1db8d6875232a1ca25907186641d1d57073cf441cc30e072095a0fd25083609361c299686fa6361d300a47083641c18d3074755c1cebd1072ec381c9a5683f29420d7a4d871665a1be18d87429341d00cd073d55c1cec94072cc381c4996870464e1bd98d8736f600d698a06f23641ba8ca06f03581c08d306e83281cc557072f2501cb30e072495a1c7a5383ec9361c4196870064e1ca4940726f441c918806fe3421b98c7872155c1c7988070e35a1b90c7871b55c1c64940708f591c5bd107149551c4a4b06f26591c4188070e3420fa0ca835831e1c2d57070925a1c1bd6870492c1bc19347026411c018806fe35a0d58c786f49540f98cd06fb55c else 0x206c940812c3820024b07f664e05c18a8814f44204b0e07fe92c203193016e6282014940802f4420030e07fe92c1fd19387fac381fe25247f692c1fd0c508232502083d3c81cf4420630e081693320424b038664f203990c80a633202189c8066211ff18807f234e05b0c7889555c224c96c88f250222bd10886c3f21eb0e087895b21da53c86a92c218196837662a2158d3883c3342090ca87f03281f849407dcf551f53d107cc92c1e2192872063e1fa3d107ea64d1f999307ca6201f855707c892c1f755707dac5a1f618d47c66201f555707c492c1f355707cb2561f23d107c6c491f130e078663e1c798c87ed55c1f949587e2f5b1f7bd107d6c491f4b0e07d065b1f3990c7c26201e10cf871c3321e019907b755c1ebc94079ef441e4b0e078895a104a5083749361db18d87bc0291edd57079cf441e430e04109420dca4d877c65a1da98d87b23401ebd57079af441e3b0e040e9420dc24d877865a1da18d87aa9341ea0cd07a4c581e88cd076632a1e7d57079d2501e6bd1078cc381dd19687646360da18a075e3641d58ca079355c1e4494078ef441e330e078694e))) else (if Nat.blt page 16 then (if Nat.blt page 15 then 0x2303d108b2c5522c30fc8aac3822a193c8a4643226188086034a1c88cc889155c2234940874c38217996885464020e98d88226342148cd0820328214253081e9402245570884f4421cb0e086895a0dfa4d884e64020e18d881c634213253081a9402235570882f4421c30e086495a0df24d884a64020d98d88186342220cd08163282052500880328204a50087e3282203d1087ec3821ba4b0885250220bd1086cc38217193883463620418d087c01c2120cd038632820c8d6084633420a0ca0844940210a50084094021b80a087555c21cc940870f4421b30e086295a216993883e6341fe98a07f831c1fd98a0868f44219b154864c3821898808583422098c787f231c217d57077f25a21724b083264d216988085835a0de0c788512502133d1084492c214494084292c213494084092c2114940842f4421030e0855250214bd3c84ef44212b0e084864f211990c83e62005c98a017062820c253016e62820ed57083925020dbd10834c3820ca53882e93e20b24c882a92c0e1996882864e2098d6816c31c207c94081af4420124b081f25020530e080292c1fe993817262a else 0x24ba55891493e24b24b059063e0131880922f54246a53092955c249c940924f56248316891ec4a24130e091c95a246255891694e245252891292c012988090f55c243494090af442423158906c4a24130f858e93e240816890004e23bc9408e6f4416330f8048c3823e25508f404023bc9408e4f44162b0f8046c38239c9408e4f4401130e08de94823f49448fb25023dbd3c8f2f4b23c3d148ecf4423ab12c8e8c3f238b0e086c94b1e324fc72c93316224c804292c238013c8dc04328ec944a2b250286bd3c9f6f4b2783d149c4f4426e312c9acc3f26530e096494f252252c93c94324aa4fc91093323fa4b48da92c226193c86a64b1f0990c78a63f1ca98cc58663210518ac3c6627047188404062023549548c725022fbd548aef44228a4b072863e23555708cf25a23499048a0620233bd508ca060231c9408bcf5522b3d1089e92c21a192872663e23101548c201922da4f08bf55c22f49408bac4e22e30e08b4635227188086635622bc9408acf44226a4b086464a229c9808a32502283d5489ef44227315489ac382189928724632235c9408d0f552333d3c8c8f45) else (if Nat.blt page 17 then 0x27380dc9ca03327200ac9c6027270d5709c125526fc9409bcc4e26c31289bac3824924f491893123aa4b005862026dd5709b525026cb1689b0c5626bb0e091493123a24b005662026649408e6f4401530e09a6954268b1009a094026781009992502393d10052c3826ac9449a92502693d3c99cf4b266bd14996f4425db13c95ec4b24fb10c934c3f242b0e48e2c38226a53c87094b1f1250c78e93f10724dc3c8933047a4b405092c263c950982f5425d255096c354263c94098cf4425e30e092293216798c8980f5425ca55096a354262015059c63c260c940980f4425fb0e097c63225e3d5097095425a0d5097525025cbd10970c3825b494096af4425a30e059a632264c940990f55262bd50986f44261315497ac5425db0e095c94a24824c896e65416618c8966054254a4d0950934253a4d095800c254c940950f44253b0e094c932258d570961250257bd1095cc5a24230e095a94e24ba52891893e255a4b059463e25518a894a628013988094755c2514958942f44250312493ec3824ca4f859263224ed57093925624dc940934f4424cb13891ec3e241b0e093095a else (if Nat.blt page 18 then 0x2908138a4004a28f80f8a3c03227d49449dd25026dbd2c9a8f44251b13c93ac4b24a30fc90ec3923eb0e07cc94f1e4a52c73093f16ba4f84209370f324cc12292d01924b0a3804f28d812ca3403f28c80dca3003328b80aca2c027287a550a1f25027cbd109a6c3823e24b0a2955c289c940a16f4a2853d249f0f4428931549a4c38288a5548f692c2881958a1c65416b18c806262028131309fc94c28480f0a100302838030a0893428018d0a0893428149409eec38268a4b05aa62628024d09fd25027b30e09fa93d26824b0a1955c285c968a1525927ac940a0cf442703154a0ac4226c30f499cc3824e2524a06942280a50092e93d23ca4b09fe64227e19005a663201818809f295427bb1309ec94c27d55709f125a27ac9589b4f49266bd10942c4d24db1248f0c381f2253479094916924f805e92c27a01689e605627900f89e203226649408eef44168b12805cc382753d209d293c2740cf09cc034277c9449dd25026fbd2c996f44261b13c960c4b249b0fc90cc3923b30e089e94f21ca52c72e93f16824f841e9370f2a4cc12092d016a4b09da04f276012c9d603f else 0x2a9bd10aa4c562a8b0e0aa093d2a7a4b0a9c6552a6989ca986201730c9806a3142a48d20a926582e85574b9d55c2e5496cb6f25a2d9495cb632562d84944b552502d3bd6cb48f572d1bd14b3af442cc315cb2ec4b2c83124b1ec3f2c430e0b0695b2bfa55cafc94f2be252cae29492b7a50cadc93f2b424ccac892d2ad24b0a9665a2290d6c8763572a50d3ca9034b1f38d0c79433f1cc8ccc5ca3321088cac3ce3270490c540683142a05570a7925029abd58a64f4a1721928a8ac602a20d80a8403c2a05570a7725029cbd58a62f4a295a5685c664a29f80f4a7955c29dc940a70f562952568a50940293a500a7325029c3d10a6ec4e29318d05c233e29ad570a68c5a17019205be64816f18f0a6555c298c940a60c5a297b138a5cc3829299685ba33c2943150a4ec542943d10a4ec3825624b05b833216d8cc0a5955c295bd10a54c38294a558a4c954292a4c8a4865616d0cc8a8d55c2a1c96ca8325129f4940a7af4b29d3d10a6cc56299b128a5ac3e29199685b233e289c964a19255277c9409c2f5526abd10992c59258b1548fcc38228a56487495516c24f806692c))))) else (if Nat.blt page 29 then (if Nat.blt page 24 then (if Nat.blt page 21 then (if Nat.blt page 20 then 0x1e0c50b6cc542dad590b6894c2aa1990aac64c2d98d30b52f592cf3d10b16c382aa99305d63322d7d570b14f442b030e0aa695a17518f80766202d70168b5a03e2d600c8b560292d4c950b503602d32500aac6402d28d00b42f542d03150b4555c2cfc968b3d2562cabd24b12f442bd3124abec382a8a5685d263e01d1880b26c482ce2520b28f542cdb160b34c4c2cc98d0b26c402c9b150b2d55c2cac940b28f562c93168b22c382b5a4c4abc92c2a8196842c32b01c8c50b1ac542c75570b1925a2c5c958b152502c4bd10af2c492aeb0e0a9e95a01c1880b0f2602c33d80b0ac602c20d80ae89482bc1920aee6482bb3150b049582c098a0b003282bea520afac582ba24d0af06342bb8cd0aeac542ba2550af755c2bd4940af2f442bb3158ae0c4e2b6b0f8acec382b9a568ad693e2b924b05d033e1090cd406e3142b82520ad494c2b524f0adac542b62560ad69542b4a530a9a6662b3b150acc0582b280a0ac4c542b1d570ac325a2b04940abef442af3124abac382a625685ce63201b1880ab804d2ad80a4a0ef442acd570ab12502abbd58aacf552aabd50aa8f49 else 0x2f42560a9a64e2f398a017e31c2f2b180bc806405f24d017a93417998f01789342f15570bc32502b0bd64bc0f552efbd10bbcc552eeb0e0a9894217918c81766280209880bb80592eb0d50baa3542ed3d80bb2c602ec2580ba83542eb3150baa9542ea19903826280e18ca0c8755d31f5570c7b25131e4940c70f5b2dbbd64c66f57318bd54c5cf4f315bd2cc52f45312bd10c48c5730f3154c3ac4b30c30fcc28c38308256cc149573012554bf494f2fc252cbec9432f7a4fcbcc9332f1a4b4bb692c2a59908a4662a2eb8d6cba635722a0d3c87834b1f40d0c79633f1cd0ccc5e233210b8cac3d03270e00c7413631c0498c540803142e45590ab09642e88150b5f55c2d14940b2cf552c73d10af6c552b1b0e05e063e01f9880b9e0552db4950b6b2542e6b180b989602e58d80b8af542deb150b809542dd0d505de33c2e18c70b8b2502d0bd10b88c382b124b0b8433201f0c50b80c542dc8d50b7b2502d03d10b1ac382de24b05dc33201e8c50b74c542dca550b9355c2e44940b3ef442e3b158b8cc552e0b150b18c382dfa558b7c9552dda550ac292c2dc0d585da332) else (if Nat.blt page 22 then 0x6a24d01a69343145570c4f2503113d54c2af443043154bbec38295a4d85f663e0e298a41a46280229880c4c05517d0cf01a231c17c99205f06482c9b120c4294817b98f0c4755c3114940c38f4a3103138c3ec382f724f4bd29312ef24b073633d17b0cf00883142c9b1001a031c2c9b150c369540678c70c38f6030d3190c326340670c7019a93406624d019693430bd570c2d2502c63d64c2af44303b154bbac382a7a508a549360e218a41946280219880c1e9543072550c1a954309bd80c24c603062550c22360307bd50c1cc543068d50c18c6429218d0a526283058ca019231c29424d0190628293a4d018e6282ba252018c628304d570c11250303bd10bfac5a2fab128bdac3e2f2b0e0c0c94e2f4a4f8c0a92c2a71938c0862a29318a05e833e0f48cc4c0632a0628c700843142ffa550bfc9542ffbd50bfcc542fe0d50bf8954300bd80c00c602fea550bf636029498a0bf23282fbc980be495a2ba24d018831c2fa3150ae89542f92550beac602f630f8be69642f8a568be06280618c7018431c0608c70bd494c0600c70bdcf602f6b180bd8c4a2f5a590bd2960 else (if Nat.blt page 23 then 0x2eeb13cabac43238b0e088294b1e6a4fc27a936024a4b0cb234f3290d0cc8e33732b3d64cb4f4432cb0e0bb895923824b06046323258108c8c02a3282550c9e9483272520ca1250327bd10c9cc38237a4b0c9a62a32bd570cad25a32ac940ca8f44329b124ca4c382ae25348dc92c3289928c9864818098c8c9605a324d570c91250323bd10bb8c5a2ae3138ab694e18018f8c8c05a34bc944d292503463d3cd0cf4b33dbd14ce4f44337312cccec3f32db0e0bb694f2ad250c8da92c21e992c79863f1ce18cc5fc63209e18a809062032c013cc9404332280ac1c662807118a0c5125030bbd10bc4c382aca538a5893617e98f838c62907098a008e6203210138c8203e32000c8c7e0292e44964c65255313c940c46f5530b3d10c12c552f0b0e0ab094e17e18f81c06280231880c6ef5406f8c70c6cf5406f0c701ba31c31abd50c76c6031d2580c7236006e0c701b631c06d0c70c6ec5431b25501b231c31ac990aa464c2ab9900c6834006c0c70c6555c3184968bc092c2aa99001ba31c3183d50c5e36006b0c70c5a9402ab9900c583402cfc990aa294c06a98a0c54060 else 0x34c8128d3003e342c944cf3250336bd2cccaf442b1b13c8fac381e7a52c73c93f185a4f828e936028a4b0cae34f3248cdcd2c04b34a80fcd1e954347c940d08f4433230e08f892c34718a8d2755c3494940d16f49341bd10d22c55331b0e0ac295923da4b0d2065634699506146320a298a80a062032b0164d12f4434130e0cc492c1849898d02c38330a4b08f46201838c98d172593404940cbec383452504d1094023ca4b060c6323438100d089543413130d0234c342d570d0725a3404958cd8f4932f3d10abec4d23c30e079c949182a4f8288936027a4b0ca834d33f8168cfc03e33e80d8cf801232ec9408eef441823128286c4202730e0cf525133cc940ce2f4b32e3d10bbec4f23b30e088494b1cea4fc60693e0a124d809a92c32d0d3cc9033733c013ccee04b33b00fccea03733a009cce6013338c940ce0c4e337a4d48ea92c0a098a0cdb55c3364940cd6c5a33530e0cd293523a24b028062a0261880cd003532ec9408e6f4409fb108096c383322550cc4c403308d00cc004032ec9408e4f4409f3108094c383334944ccb250331bd3ccbef4b32f3d14cb8f44))) else (if Nat.blt page 26 then (if Nat.blt page 25 then 0x3742538dcc94b3712528dc292d36ba4b0bcc65b2b4193cdac62b36898a49106202218d5c7a034b3680c9c29031e0290c50d9355c3624940d70f563593d2890ec3818ba528d4e35a34f0cd8d9ac603661980d4c06435bbd50d4835832a80f0d9355c361c940d82f56358bd2890cc3818b2528d5635a34e8cd8d9003d35730f0d8c0403625570d872503603d58d6cf4a242b0e0d5435a3510d38d3833635eb100d78c4035ebd10d78c3835da4b062a632360c940d80f4435fb138d7c93535d24d090892c18998f8d7155c35bc940d6cf4435ab168d5cc3e33e30e0d68935241a4b062463e3508138d420363595570d632503583168d5ec4e3573128d5a93524124b0d5205a3533d64d56f4435530e0d529322f219649026201888cc8d4f55c3534968d4b2503523d10d46c4935130e0d4294a350a4f8acc64d2401880d4034a1880cc8d3d55c34ec940d38f442f22568acc94e2b2993861e33e3675570d9725b3654944d8f250362bd2cd84f4435cb158d66c4a35630f8bc695b2b2253c8fe92c18698f8d5005a34f8138d3602a3494964cf52503333d10bc2c5923f30e061893e else 0x38dbd38e1ec4a3862564dbc92c2491880e3125438c4940dba92c2489880e3325038bbd50e2cf443752508db892c36918a49206203829960e0896438a18d0dd295838831002a031e388d570e1ef563873168de494d36da4b0bd865b247988029e31e3863d50e009543858d80e0635438298a0e06c54384d570e11250377bd64e0ef443833158e0894935824b0bd66592f4193491c6203810d5829a31e02b0c50dfc62837f1960e00c6437fa560dfa62837b24d0df2f442469880decf4437aa4b0df725037d2538df094c37b98a4de86282461880de4c48373a520dda3543785570ddf25a3774940dd8f5a375bd10dd495a374a4f4d5e92c2b61934ad264124598807a433d0a60c780aa314373b16029631c372d570d5cc383722568dc6629245188029431e36ebd50dc155c36fc940dbcf5636e3168db6c4a244a4b029262a02a1880db405a36c8138db002a36ad570da92502f5b168ad8c4e369b0e0da495a356a4b0bce65a0298c50e5f55d3965570e4f25b392495ce4325138ec940e34f5638ab168e26c57389312ce1ac4a35630e0e1495b380a568df8957379a558de294f) else (if Nat.blt page 27 then 0x24e1880ead55c35bbd10e8ec5a39ba4d493692c0ac18a8e20930387b120ea89403a95570d6cf443a2b168e6c93524d24b02ae62a3a83160e869643a224d0e9e6343a6d570e8495a24c9880e9555c3a4c94077ef593a43d58e8ef443a33154e8ac383a22554e869493a12508e1c93235aa4b0be66592f8993c9306203a08d586343320aa8c780b631439f24b0e7e62939e98a092e62039dd570cf8c3824b24b02a862a35280c8e7155c39bc940e6cf442f9b168e6ac3e39a30e0d6892c2f8196863233e02d0c50eb755d3acd570eb125b3abc958eab2503a9bd5cea2f443a7315ce98c4e38930fce1ac3e359b0e0e9695b3a02568e7895637124f8e7492c2f7996cadc64f39c98ace6662924a988063033e0a98c780b231438cbd90e10c6439880f0e600303905570e22f563593d10de0c5a372b158dc0c3836aa4d492892c0a918a80b062039700f4e5a031376a530e56f603953180dde964394a580dd894c3940d80e4c94c3929930dd6c583918120e440303905570e3925638b3d68d62f44383b168df6c5636fb0e0da8935249a4b02a262a02b9880e3e04938f00c4e39250 else (if Nat.blt page 28 then 0x3c78c74f1431c2550c50f0b2503c13d10efec3e25498804029543c2c940f02f443bf30f89506203c14940f02f442539880eff2503bf3d10efa92c3be0ca494c3143c44940f0ef4f3c33d14f08f443c1b0fcf00c383bda4c8bf234f2c00d0c94a3143f25570fc525b3f0c944fbb2503edbd2cfb0f443eab168e9cc4b389b0fcd72c383ea253cf9a94e39e2528de693e3e4a4b0bf065b2bf993cf9062b3e198a8f726293ca18a09486201e98d2c73e33f1910cf8f1232a3bd0ca02b431e02e8c50edb2503b43d54ec2f443a6b12894692c19098f8eecf443b630e0ec092c1900c98ee4f593b9bd34ed6f443afb0e0eee64d3ba993094462018f0cc8ee72603b94950ee29603b80d80d4a0543b62530edb55c3b5c958ecef493af3d1094292c18e98f8ed40493b45570ecf2503b33168ecac383b218d49406203b02530ec355c3afc958ebcf4424fa4b0ef155c3ba4958edef5b3b73d14ed2f443b1b124ec4c3f3aeb0e0e9893e2fb196cade64324f18806383323a4b190ead55c3a94940e9af5a388bd28d70f44372b128e76c3839c24d493a92c18d99282b262a02e1880eb4031 else 0x3e8bd10fa0c493e7b0e0f9c95a3a22524ea093d35fa4b0b0464d256988066c3320af8c780c83143e64940f96f44255a4b066a63e3e500f8f1e3283c718a0f1a6283c618a0f8f2503e33d10f8ac383e2193866833e3c50c702bc6280ae98a0f7ec4c1998cf02b86283ddb0f0f8555c3e0c940f80f442c13138f7cc3e3deb0e0f7895a35f24b0a5265a2c0993866433e3dd0cd82b631c0318c50f692503d8bd10f4ec3819898f8f6e3543da4940f60f443d330e0f4494e35ea4b066063e3cf18d80c46203d8c940f60f443d2b0e0f4294e35e24b0f3a6360309880f5c6483d5a53065e33c3cb98d0f520183d3c940f4cf443d2b0e0f4094e35da4b065c6320301880f480193d130e0f4292c3d0188065a3263cdb0f0f36c383cd24b0f306203cc24c0f3cf443ceb0e0f389323cca4c0f2e6203dc4940f6cf4f3dabd14f66f443d930fcf5ec38294a53cf5a9433d624fcf549333d424b4f4692c3cf9938e9e63f38a18ccc0862735d18807aa33f1d08ccc6563323cb0ca8f2a32702f0c50f1c6283c698a0f1631c3c73d10f1ac383c624b0f166323c9c940f24f443c8b0f8f2064e)))) else (if Nat.blt page 34 then (if Nat.blt page 31 then (if Nat.blt page 30 then 0x3fb8c510172504043d3d00ef45402bd10e0cc4f401b10d004c3f400b0e4ffcc38300193cb0a6433fe18dc97a6203fb0cc8fe8f603f8c950fd09543f8c94097892c3f78150fe52503f83d50fdcf443eb312897692c3f39950fd52503f43d1097492c3f5494097292c3f4494097092c3f64940fd6f4f3f4bd10fcec382fd993cb0864325b98810532504133d55042f5440e3d3d032f45409bd11018c553fab150fe6c3f3f6b0e0faa94a38aa4c8bf464f2c1990c9646203f30d506743323f05570fb52503e9b168f849353dc24d096292c19c9928f106343db98a04023283db18a0fc63603c38ca0fa2c583daa4d0f0c6343da3100f0a9403ef80d0fc155c3ecc940faef5a360bd10df6c4a3e630e0f8e9363e0a4d4f6693425824b067064a3c998d8f086340b098a80cc6203ef00c4fb89403d918a0f063283d8b100f049403d83100f029403ed5570fb32503eb3d68d80f443e7b138f96c383e324d8f809353d7a4d095e92c3c918d8f006340b018a80ca6203d124d0f429343ebbd10facc383e72508f786293cf98a095c62019b8cc8f886283c80ca0fa755c1dfc968fa5250 else 0x22b253c4629430eaa4dc2c693603424b105c04b41600fd0a92514264941088f4f41b3d2d062f45415bd10fdac4f3ec312cebac433a8b0fcd84c3932db0e0c2894f2c4250ca7493726524b08aa64f222992c7d26431eb18fc4606370f518cc3a862b0b118a81286210339881051255412c9510312504093d55016f543f93d10e32c3e264a4b0fd86541a198f905155c40fc969040f5a2c3193504e64126418810492503f8bd10e30c3e263a4b068463e412494098c92c412c940e90f4f411bd10fe0c3838ba4c8c0264f411190c98a6201a08cc9014c54404b15104156040fbd51010c5440f258103a3603f58d5100ef6040d81810340304034950fd495440b0d5102d2503f7bd1098892c1a018f9031250408bd5500af543f73d10faec4a38b30f898692c3f4995067e63e40b815502a05440a00c467c64819e992067863c40955710232503fa3d29020c4e407b0e101c635261188067633c4068cc900d2504003d1098292c3fd98f90149544048d5100d2503ffbd1098092c3fd18f90083483fc98f10012503ffbd1097e92c3fe8cf0ff72503fd3d10ff2c3825f1880ff031e) else (if Nat.blt page 32 then 0x437316d0cec5a431b1590c0c383f9a56cfb69573b1253d0be93737124c4d8a92d333a4b0c3065b2c7993d0bc63742c98d4a7a62b26b18808b035b1198cac3ae31f0b68c780da31442549650872554184940fe4f593ed3d54cccf4430b31649aac3822ba56488c9550b624d80d892c42b81390ac03e42a80d906b251417c940ec2f4f3a93d2cd88f45332bd10b1cc4f29e310c9a8c381f5253c7ae94b119250c3d693f0eb24dc2d693604aa4b40d692c429813d0a404b428810d0a003f42780dd09c02b426809d08e954423c940cc8c38269a4b108c62a425d5710952504213d29068f44424b154cc6c382c625649a492c424195908a6540b498a80d4620420bd3107cc4c41d253107034c420c9409a292c0b418a107d25041ebd10cc492c41e1909075250268188107125033024b099e6200b38c7908755c4214969080c4032fb0e107e94141da50099c92c41c99002cc62a41b810106b55c41a4968ebcf4d32f3d10b12c4d266b0e02ca936419815906403e32ec940998f440b231080d2c3841680d1061251417c940fdcf4f3ecbd2cd86f4532e3d10c2ac4f29db10c996c38 else (if Nat.blt page 33 then 0x3a988116404f456812d15603f45200dd13403344b00ad12601f447806d11155c441bd690f4941270a4b11183602701881102f5844455710faf4438e3124df6c3d338b0e10f294126fa4b02fe62a03a188110e03d4428d5110755c4414941102f444402524e3693133824b0b3664d2cd19049bc62043f8d282fa31e0398c510fb25026ea4b02f86280bd98a10f555c43cc940b36f4e43c3d110ee93d337a4b0b3264e0bd0c700e4314446d57111725b44549551132514434941108c4f43f31390c6c4a43e30e0ea694b38d24f4de693133724b0c3a65b2cc193d0f663743b18d49b86201ec0d2c2f231e0388c510d8f6443855710c4f44372b0f4cdac3842ea5049b692c0bc18a80e062043980f50e155c435bd68cd8c3842e25049b492c0bb98a90d231c436d5710d9250435bd110d4955335a4b0c3465926c98810d03560ba8c780de314432b0e10cc63543218d09b06204315570cd4c3826ba4b02e862a43080c82e631c0b918a02e26280b818a02de31c42ed5710b925030d3d690b6f4442d24f4cd292c30c99683b031d0b70c700dc31443a55750e555c438c96d0df250 else 0x45d995117464845c98c116e034417c940e40f4b364bd14cf2f442a0310c9dcc381d1a52c69094a11b250c3da93f0ee24dc30e93604ba4b40f092c4560d2d1543434518cfd13233744a8cad124327460812d18004345f80fd17c03745e80ad17802745c004d16c00f45a4941166c5533c30e09da92c0c318a916004a0c298a116355c4174940ceef4427630e068e94a0c224d80ee92c4580d6914433e4438128fbc03e45780d915c0084565570e3ef4933b3d109d6c380c1a4d910e05638f00f9151254453252115125027524b114d250274a4b115555c454bd5914ef48273a4b114a63c44e8cd1142010450815113b250416bd109cc92c44e18f914755c4164941028f5a3643d109cac381a2a52830493603b24b11443564500168fbc05638f012913e03644f00a5136028352002113355c33abd11130c5644bb0f912b55c27230e11289564495570ce8f44271b0e08c295a0ed24d912205a44800d918525145ac94110cf4b415bd11026c4f3eeb12ce3ac3f363b0e4ce4c38312a53ca7c93727124b08c064f223992c74463f1a218f84686370f618cc3b262b0c018a812c621))) else (if Nat.blt page 36 then (if Nat.blt page 35 then 0x475a5511d725034230e09f292c47518a918755c477c9411dcf5541a3d111dac55341b0e0b3e95927c24b11d8656474995069c63e0c818a80f862047401551caf5847131611bc958472c9409ee92c0c798a11c5250470bd10d0492c47019091bd25027b18811cd55c4723130d00c38471a5351be94c27aa4b11ba64c0c718a919e03246dc9411b495533fa4b09e86200c68c791b0058419bd109e692c1a698f877e04e46b00a91a955c391b0f4cfcc3827924b031862a39100c91a4028468557119f2564193d11034c5a32ab0e09e292c1a598f831662a03d988119c05a39100f919a02a466007519555c33eb0e119293247ad5751e355c478496d1cf25a46e4959112f57437bd25062f4440cb16cfc2c573b7313ced2c4d3aab124e42c3f36530e4cf6c38314a56cb4694f2cea534a8293727824b08c865b1f799347b46491a518f846e6370ee98ac31262a03d18811b205a46b815d1aa05646980f91a203346580c919002a444495506125040c3d64fc0f5533d3d10c4ec59277b0e08c6959224255469294a0c424d80f292c45a0d65162355463012918a03e46200d918600e else 0x48e250120234048cb10122e9404801901232c3848bb0e123525048c24d122c63447f8cd032a62848a5571227250471bd11224c4941fb0e122294934524b0aae65a2ab190922034e1ac0cc832831c0408c512192504713d1107cc381ab98c920c64c48649411c2f4441eb0e0d1292c1ab18c8100620485806520cc3847024b120a63d41e188121d2502abbd3d21af454853d11212c4f2ab310d1bec3848424fd07692c48398fce4a62734418812083421aa0c980fe3142800c51200f4448124d120233547f8cd09fe31446f3d111f6c4941d30e09fc62047dc9411f432927e8c511fb25047e313d1bac3847ca4f507292c3160d3cb4a33727e0c5125f55c497496d25525a493c9651b92504923d11114c55491b1090c6c3d41b30e0eae949490a50923c94039e24f4e4893334324b0c5665b2d2193d23664348a990921e64148199009f662047f0d091f03401a80cc832631e03f0c511df56447355811b636445701611ec00c438495506b2503b6bd64eacf55342bd10b44c5927d30e07e09591eda55469e94a0c924d80fa92c46a0d291a033e4650cd91e805947981551e400d) else (if Nat.blt page 37 then 0x1af0cc927631e49d0c511d7250423bd10d1ec38287a4b126c62a49b49411d4f4442330e0d1c92c49a98c926862006e8d3927125149bc9411d2f44446312d08ac3840ea53cfc694b3b8250ce5093336624b4d1a92c317993cb506432a218aca1c6204998c792d155d4b0d5712c12514af494125cf4b4953d2924ef494783d151cef444aeb15d2acc55445b12d0e2c3f42230e12a695b4a8255d29895540e253cfc494b3b7a50ceb093f393a4ccd9692d34624b129065b2db9964c5c64f2d3990ca8662b286988128e35b4a28d5d2723564990d508cc34f2248d2c7e23431ee0cfc7483331ae8cc847232b0f70c9c3be31f0cb8c781303150410c511cd55c421bd11240c4c48a253521c94c28624b11fa64c1ae18f926003e48fa50121264047e0d0125a04c4965571084c3828598812563561ad8cc925204c4945570d1692c285188032c31e284a4b0a1092c28324b124c03c49280c124493448e98d52306342829881204334282188124493448e18d522c63428198811caf44420b0e0a0492c1ad18c924125048fb13d1c8c3842024b0c5a64f2d318dca026201ac8c9923ac40 else (if Nat.blt page 38 then 0x28b30e11e325145ac9410e4f4b4263d10ef0c4f3acb12ce58c3f36730e4d28c382e7253ca8c93728aa4b07ec64f1ee992c74a63f1b218f84766370f798cc3c262b0d198a813262104418812fa04f4bd012d2ec03f4b980dd2e40334b780ad2d801f4b5806d2886604b480711e555c4964959251255461c941096f44349b0e0a2892c1b118f834462a04398812ce0594b301352ca03e4b200c92c602a4b1007527066047955711df2504ae3d55094f444a7b154d24c382e42564a2692c4a1995926e6541b098f834262a04318812be0554a10d806bc3300d00c712b493c0cf8c712b031c4ae55711dd2504adb0e0e5693d394a4c4d2292c4ac98d4a246204ab8cc833c31e0428c512a49544a08d512aac604a8a5512a83604a00d512a4c544a8b19127e3604a7d5711db250424bd1103cc5a3b8b138e54c3e366b0e104095a3b9a538e5293e4a724b129a62928898806c033e0ce8c7810831449f0d5127a3544a5b1812949604a48d812783544a30d5128c6644a0b15127cc5449ea55128955c4a1c941256f4a4763d11284c5542430e128095949fa554d2092c49e1964a20620 else 0x115cf444c631250aec3829098806de3324c50190d32c3829024b035062a1df816931002a498495518d25034c30e0a3e92c0d398a81186204c28138e600324c200a918b25042b3d10e62c3e28f24b06dc63e39800f918925042abd1130293e1b68cf92c125b4af496525f25547ac945185250446bd550e8f4b42a3d11052c593f23154eb6c4b397b0fcd2ec3831ea56cc789592e8253ca3a92c23599648946551ef992c74e63f1b598f834c62a045988131604e4c4812d30e04a4c300fd30603e4c100c930002a47a49412fcf55429bd10a3892c1b518f92f804a479d5710a525034b3d10a36c381b4a52834a93604524b12f835a4bc8d290e604a3ad00f92f603646d802118355c34abd10a34c380d224d811292c4bc8d592f005a4398158e5a03e4bb80d918155c428c9412eaf564ba3d28a3292c1b4192917f55c4284940e5cf4a28c30e06ce94a3ad0158e5a04a45f557109f2504b8b1592e0c4a1b3192917b55c4274940a2ec384b725592da94a1ef195874c64a45e557109b250)))))) 26 (i &&& 127)

def s24Links : (Nat → Nat → Option (Nat × Nat)) := 
  dagValueLookup s24Offsets s24Arcs 6 13 12 1 6
def s24Parent (i : Nat) : Nat :=
  let page := i >>> 7
  unpack (if Nat.blt page 10 then (if Nat.blt page 5 then (if Nat.blt page 2 then (if Nat.blt page 1 then 0x32003fbd2c00aab80f725a07b01903dbd1400a4a20ed25007602583b00cc1d9e8800525007262703918d41c989600555c06e62d03718d41b987e0052510689280343d3c1a24a00d2f4406861c0014940179e880bc94e05e31482f3d1017d8700be92c05f01502f98a017929600555c05a4ad02d18a416927e00555c053928029a56814d29c0a692c053314829a4cc00a4a0092f4f0497a2824c940139e88092c3f0499280253d1012987009292c002aae020c940105e88082c5504161c020a55410525808264f002aae01ab1500f52a807b25a03592801abd100d589206ac380354a481aa4b00d4cb406a643002928810c940085e9e042f4b0217a2810c9400b9e88042c4b02161f810c9400a5e88052c380214a5810a4fc0852660432500227a201130e008925804262000292800abd3c0564a003af4401532780a990c0564a0030f4401831000ac94005803c02a032002928801c94000de9e0072500107a2001b12c00e4a001ac38003194005a52c00d2660072500067a200330e0019258007250004319001807800862800207f000 else 0x61e87ca5303e52621f49300fc31307d0d003e86381f263f0f031387818843c24a01e2f440f1625078a4c43c52581e26200f031904dc940395e9e1caf450e5928075bd10394c681d2c3f0e59280733d103998701ca62009b92884e009838a4a0138f4409c4aa06e99503746a81bac4f09c4a406d1920369eb01b2c4b09c1aa06bb10c2718721392500d37a2069b0e02712961386480d04ac067a4cc2724a0196f440cb61c065a4b0270c96138f440c661c0631880318c921389540c431984e255030127c18064c0c031384e49402f187017892c0bc31004e0d2c271e8816ec380b718a05b8d242724a0166f440b361c0598cf4270c9016233309c32a05718f82b864e1392500a17a2050b0e02852941426490a1319850a52029526414a6250a13100508cdc28462814232609c92804eb0e027525813a31409c1a704d8c78006ab811d25b08eaae04bc94023aab812af4408e4ad847253c23aab811f25008f7a2047a4b023862a00203e08c928801012c22407e113250002aae041c94020d8aa10695508302b041bd3c008c820fef44080) else (if Nat.blt page 3 then 0x9280bd19205f989c2f4f4417b61c0bd8cd05e989613755c16e9280b719505d98b42dcc3816e19b0b749405bde882dec3816f3188b78cd05b987e1372511639280b1a5505a9e9e2c66401670200b3bd2c58de8a2c72501647a20b1b0e026e4a02b6f4415b4a70adbd105718702b892c15c1940ada52c26eab82a92501547a20aa19505592b42a892c15449f84dd5705264a0292c5a1506250a499505392b429294e1491940a5a52852525829293309b92809ea550519e9e27af4513d9280a1bd104f4c68282c3f13d92809f3d104f987027a92c09b92809cbd104e4c9c27264b09baae098c9404c5e8826295613132a09999684c4c4026263f09baae093c94049d2ac24e94a12732d09398f04a8c9c24e64a12731009398cc26e4a21e12500f062a0911950489e9e1e064011f1a008fbd2c3c007823af450f092808d00f4469e881e0f4411762108bb1283c0c502283281144a5878256844927e1e125010b7a2085b13843987c21694210b496085a4c43c24a0210f441084960783120418c9e1e064c10318e081992c3c12622026430f0 else (if Nat.blt page 4 then 0x61f0fe98f87f4c483fa31e1fc1a50f8d5707ca4a03e46341f862b0f918807c92a83ea35a1f23120f98c787c867c3e232b001aae0f1c96c78eab83db2501e3aae0f5bd1078d8c03d295b1e34a78f1d5707924a03c8f441e44960f18c9c006ab83549601e092d8d500c077a4a235555c1da0188ed006476a4a03546401d87a58d555707564a03aaf441aa9280e8bd1074529c3a29561aaaae0e7256873929435555c1c89280e4256872129c39092c1c849f0d55570705e88382c381c132b0e098c87046ac38265a1aa9280de3d106f127c37834e1bc1ab0d555706ca4a0364f441b24ab0d925306d927c36465a1b232a0d98d686c869435555c1ab9280d5a5586accb435635a1ab1a70d58cf86a863e00204a1a701f0d3c94426c09634803f1a492804dd5706624a03306301a019a0cfb1546612aa33065619832a8cc4940664c403326541987a784dc964651e8832a3401947a584dd5706292a832325a18a3260c7c9586280b431403e18a0190c50098629e8a1372511819280c0813c60405030a04b18101f8c080cc60404e302f4409b else 0x49612c3d509f18a84f895427c32792c18d09e8c964b06432584a613b98fc9618784ea62b258498139a4d09c8c4e4b0621258928136bd109b52584da6202589281323d109918704c894a264324932188099067a4c83142641a712c49409652904c06482607a712cbd109658704b263d25931012c8cc49646284b234225818f11ec9448fa4a047c0542547a791f4940949e8847cc5424f02a127a53c8f8c5049a94b23e4a191f24b48fa4a0490f4424849611f3150918c9e47c64323e61e12198ac8fa4a047ef4423f49611f98808f862847a332001aae0f8b1808ea4b63e203c2389288f8d5708d407a46b2501f17a58f8d5708c64a0462f441f19281133d1089989c44cc3e22c31a9133d1089d87044e93322749611398d08998ac3e355c22262d11118d48898943e355c21b92810db16886d89c436c3821b31a90db0f87c58c0430c3e21832d8f8bd548498a8424f5421461f1092550848c9e3e355c20b928105bd1082d8ac416c4a20b61f10598807c6ab83f92501fc7a20fe18d08198ac3f8c4c20461f0fe18807f12a840235a1fc))) else (if Nat.blt page 7 then (if Nat.blt page 6 then 0xf97fa4b08f6ab85e52502f27a21793158bca4a05eef442f761c17bb150bc86505ea9552f262a179a4b0bc8c9e47b55c2e662a1772550bba4b45cc34c2ec92b1734940b99e885cc9492e64961731968b98c8647b55c2da92816d0cd0b898ac5b52502de7a216f30e0b798785b49542db49816d9968b68c5647b2512c49281623d3cb112805a86402d47a59623d14b124a05a2f442c47aa166b150b340a859a94f2c4314165a52cb1128658893f2c44969624940b15e8858a92c2c431011ed570af64a057af442bd4aa95ea4b0af4c4057a34f23daae15ac968ad5eb456a92c2b532095a9880ad46b456a34323daae156c940ab4c68562c562ad310156a550ab86b455a32b23daae14dc940a6d8705369542a84ad14da558a6d29c53693229b49614db150a88cb453664e29b1ad14d8d00a7869c53662429c19b14d8c7c8f64a24b125025832a14bbd3c9612805266402931a0149bd2c961e8a4b12502907a212c3d50a318a851865428c4a792c18a0a2465051294b2584a192c0ca0a1927e4b001c28449692c4940a01e8850001d280 else 0x1ad1bf8d38dc6ab86e525037261c1b92550de92b46e494e3724991b924b0dc8cb46e464e3721ad1b90d38dc86546e23330010271b600c8db00546d801e36c92891e813cd940966ca0373650199b280acd9403e6cb25023d00e1b1d570d7a4a06bc95535e18e1af8d58d79e9e47b55c35192d1a8c940d692806a26413519281aabd10d546846aa6403519281a93138d486806a2f4b23daae1a5c968d2c0ac69601c34c0191a5bd148f64a268b2503450259a280a0d1806668af4423d92819dc940d09ea86760543407a219dc940cf1e88678c3833c62a19da53c8f6ab864725032362d191a538c8d25864662a32361e19998a4c8e4a0658f4432c49899624b0cb0c9c65832a32c3141918c70ca86546463293239281923d10c9125864864e324194191a52c8f6ab863a64c31f1a618fc958c75e8863a94323daae18ca568c64c5263293f23daae1874940c3926862863431462b1873128c380b461c04e30e0151870078c3925a47b2512ff92817fbd3cbfd28060e640307020183bd2cbfde8a5ff2503047a217f813cbfc0865fe02b2ff) else (if Nat.blt page 8 then 0x4961ff9880fe58707f49493fa4961fd0c50fe869c7f23283f81a5800d570f84c9a7e6f443f43261f9c958f85eb67c355c3f07a21f0d570fb18b47d86353ec6249f0d570fa98707c265b3e13219f0d570f8a4ac7c4f443e26249f130e0f88c407c2343001aae9d480a4f7aab875325b3a9aae1edc940ea46807b2f573a9aae1ebbd10ea52687a83343d462b9d4b160f446687a2c3f3a9aae1e6c940f35e8879ac383a94ad9d4a53cea6ab878d2503c67a21e330e0f1925875355c3c33101e19938ea6ab87712503b87ac9dc3d10ee18aa770c383b84aa9dc24b0ee0c407703423b81ad1d4d570eaa4a0754f443aa61f9d530e0ea98a87609543b04ad1d524f8ea926475492c3aa32d1d50d38ea865475233f001aae9b880a4e9aab86e325b371aae1d1c940dc52687403343a062b9b8d570e764a073ac383717b01cda56cdc529e6e355c3969281cb30e0e592586e32503927a21c91880e48cb46e355c38f3101c79938dc6ab870f2503877a21c3a554e1d25870e6203871a11c38d68dc6ab86ff25a37f7ad1bfa4b0dfcc826fe62037f else (if Nat.blt page 9 then 0x496a36c9451ba4a08dc95447c7a7a3701011e9e968dcf4546e92823bbd111b98968dcc3f46e9282393d111c98708dc04f46e4a4237810d1b92588da62000192822655711a4c828d2f5544c7aa233bd3d1300c08caf4544c92823081551840328c2f4444caae22d494116989c8b4c3845a49e22d98d51698aa898c3f44c92822b3d1115987089864f44c930229990d1324a089af5544d7a2226b15513587089a62044c1a7800d570fe24b67f155c4489281fc5571119e887f033444461f9fc49410f9e8887cf4443f61c21f80710f98707f095b3f84a79fc55710da4a086cf4443601421bb0e10d92587f0f4443162aa18b0e10c4c4086265a3f8aae21624b10b0c4085835a42c1a71fc494107de9e83f2504287a220fc94109987083e64f41f321a0fc941081e88840c3842031020f8cd0fe2ab88272504137a2209b0e104d29c82694c41849f209a4c904d25882664e4131ad2098ca8fe24a07f2f4f3f9928207bd10fe64a081ac383f94999fcbd1102587081292c3f93219fc9931018c667f26273f93109fcc940ffde887fec383ff else 0x32127e49413f527a9fa6404fc7a5a36d5713c52a89f325a4f162627b25313da4ac9e205a4f102b27880f93c40649e2f4546d928a71c94138c09e9c604b4e301fa71bd213a12789d033c4e801ba7180d13980669c602b4e3013a71bd111b6ab89bb2554dd92826eb1393758709bac4b46daae26bc94135d8b49aec564d761c26bb0fd1b64a29972504cb4aa269bd3d32d88099e9404cf020267bd2d32de8a9972504cc7a2265b0e11b64a0966f554b39282633d11319ea89660544c47a2259b1552ce4a097cf444be61c25f18c92f98a8966f544bc61c259c9412e1e88970c384b832a259c9412d1e88968c384b402a259a53d1b6ab894b2504a57a2252b16929529c94a00c4ac49625298a92964a094cf444a661c25324c9298c5094a94b46daae24fc95927de8893ec4949f61c24fa50d1b6ab892d25649692824b3d1125989c92c95a4964ab24b24b125927e8db55c489928244bd59225ea8922c5a489625244a56922529891a9564894a7244a52922525891293346daae2404941201e88900c5648062524030f92000b490004e480)))) else (if Nat.blt page 15 then (if Nat.blt page 12 then (if Nat.blt page 11 then 0x4abaa4253d5218b0afa94b548aae2b949415c9e88ae463457719a2bbb1595c98a8ae89545744ad2b924b15c9292a909485704a1aa424fd5218a8ad29585694aa2b4a4f15a9298ad293354862a2b28161594050aca92d548aae2adb15158a4b4ab725055b7a22adb12556d870ab604d55b014aada4b1522ab8a9925054c7ab2a63d55531ea8a98f4954c7a22a63159531870a9893d54c4962a61955530c4ea9862054c32d2a40d3d520cb0a9234b548321800d57148d8c0a8836054492da9180f150a4a2a4755c53f01ea9fc94148de96a4755c53b92829dbd1148e4a0a6ef4453762729bb15948eab8a68c5a534625291d5714ba4a0a5cc5a52e62729730e14b987ca4755c5247a229230e14912aca48f4452761c293a551491264a4865652432d29198ac00409ca3c04a51e01f28f00c947a4a28da04f516025a8b00fd45806ea2c033516015a8b009d45a4a08db55c50e92828731554392aaa1c65650e9282879951439e9e8db55c4fc92d27e49653f0078a0e030507006283bd113f18849f89345044a127e49414092809f8934500 else 0x7aa2ff31517f92a8bf69545fc1b02fda53d74c650bf294b5d39302fba50d74d8c0be0c545f44b22f825517c92b4be06285f049fae9bd8179d8c0bcec4a5e74b22f3a5317a92c0bce9585e73142f3a4cd74d8c0bc80645e4496ae9d5717724a0bb8f555dc7a22ee3155771870bb80595dc4962e9bd817618c0bb09605d81adae9b1517552a8baa6645d41abae9993c0040a8ba355d54802aae7d5715218c0b969605cb1b02e5c96d522ab8b712505b862b2dc31556e24a0b84c385c218e2e18cc97098a8b70c545c04ab2dc25556e24a0b7892c5bc4aa2dc31516e52a8b723565b892d2a431516daac8b6694c5b31a62d9c95d5224aca91251548aae2d581696ac07cb560325ab014ad5c9415224a8b503605a87adaa42501694680b4af575487a2aa45571679ea8b40c545a092d2cf4959679e88a9094859c62c2ccb131664c68b32c57548625aa455716464a0b22f5659162a2c9b169645870b22c4954861faa455716258a8b1b25a58992b2c4c941625e88b12c385489302c23d816118c0b083605844adaa42561600c50b00328580) else (if Nat.blt page 13 then 0x2d33e00f99f006ccf801267c7a2b22c9459ce4a0ce604f673025b3980fd9cc06ece6027673009b39bd119164a0cdec4e66f49ab37b12d916ab8cd125066862d33430e19a126acd003566861fb22c9459724a0cb89546647a7b2e3101980680cc00406607a5b2e3d159724a0cbaf4465c61c322bd11965870cb204f645aae325c96992e4a0c96f4464b624b25b0e192cc94c9725064d7a2326b0e1934c54c9a64864b02d325810d916ab8c8d2506467a23230169918056c8a92c001aaeae981398fc07cc7e03263f014b1fd57174e4a2ba72505d363031ca5818e46c0c72f5b5d362a31b25518da4c8c683406347abae9d5718c9eaaba6f5462f1b0317bd3d74d280c5834062c7a5ae981818a9e8aba755c6269283130155899e88ba6c575d3aae30fc94187d290c42c4e61f61c30fb15574d896ba6f606194aa30db191864c68c32c3f5d3aae30ac941855e88c2ac385d37b0308b1818446c0c2295b5d37aa306b1518346a8c1ac6460b194305a55d74eab8c072506037a2301a53980d258c0662a603195301a55574dec0bf6c605fb else (if Nat.blt page 14 then 0x4ac37e9961bf8c50dfa9576d092837a2539bd1e88df294c6f4314b7a3d11bd5258dea6286f44ab3683121bc929eda155c6e992d374c941ba46a8ddaf5a6e97a2374a569ba527add294e6d062c373a52db42ab8dc695a6e3314b71a529b4125ada155c6d892836c3d59b61ea8dbac5a6d862536c0169b6009cdb002a6d849636818adb42ab8da52506d261c3692569b48c52da03276d0499800d571a6d8c0d986606cc92db4dc945a6eab8d9003d6c892834d8101b19e96d3755c6c3928361bd11a6e4a0d74f446ba62735d24d5ae9e88d76c386bb49635da4d1ae98acd3755c6b492835a3d11ad18b4d689356b462534dd571ab64a0d5ac5a6ad627356b129ab526ad5ac3e69b7a2354b0e1aa5264d5205a69baae3504969a824a0d40f446a0624b5030e1a8127cd4034a6a002734dd571a724a0d38f4469c01534da4b4004094d3003e698928b22812da5407ed2b250645aae346c941a358aad1a65668d92834718a9a38ca8d1af4f64592cb43a505a1de88d12940687020343bd2d916ab8cf895468492d33e3131a04698d0325667c else 0x9283be3d11df1258ef832977c4993bd8ca1de929600355c75d326bbabd11dd8c98eeb25675d9303b84951dc12c0ee03607707adbaebd15d76ab8ed494c76c92b3b50125da9e88ebb55c7649283b23169d91870ec8635764624baeb0fdd76ab8ebc94c76092b3af3d11d79870eba943001aaeb9980c5d6aab8e6725b73392b399d571d5a4a0e669407547abb99d571d49e88e66c5874f31a3a7b15dcceab8e9ac4e7334adb99d571d064a0e82f567417a23a0b155d05870e829557414a4ba0a509d046ace8295a733314b9ea4b1cf8c50e7a956733aae39da4b1cccc56e6755c73492839a3d11cd187ce68c38734314b99a4fc004078e60030730aaeb6800f5cb4062e5b55c6d07b03943181ca12c0e5036072892db682531c94c98e4b2576d002439100c1c8a4a2da155c71e024b8f00c5c7a4a0da125071b7a738dbd59b424a0e2d2507187aa38b3d11c598b4da063471462bb68312db42ab8e1cc407107ab3873169c39894da0f5470b1b0385a56db42ab8e052507027a23813159c08c50e0a94970262a3818d59c092b4da0c646fd))) else (if Nat.blt page 17 then (if Nat.blt page 16 then 0x7a23ffb0e1fd8678ffa6377f69283fbbd11fdd870fee31e7f718a3fb8cc9fd98a8fccf607f461fbf34941fba4a0fe2f547ee02a3f7bd11fb9870fcd2507e77a7bf3c941fa9e88fcf2507e861c3f38d51f9929e00355c77a1b03f1c96ddea4a2ef555c7de01a3ef80c5f7a4a0ef49407dc7a5bbd5571f664a0fb2f4477a7a23eb30e1f598b4ef494f77aaae3e74941f39e88f9cc497ce61c3e72569f3929cef52507ca7a23e500f9f29258ef462b77a9283e23d11f11870f8864e7c43153bd5571eea4a0f74f447ba6263dfb0f9ee9870f7495a7ba61e3dd8cd9ee8c52ef52507951aa3dbbd3de55e8af2b2507b47a23cab0fde564a0f60f447b061c3ca9921eb9286f2a93f7954a63d5a4cde54030f5292d7959283d23d11e91870f480197a44963cab0e1e81258f406207a03273cabd11e5d870f2e93279761c3cd24b1e69260f2e9307983103cb8ca9e5464ef2a62877a9283c53d11e2987cf1464e78a18ebc53d11e2d870f1692c78b3193c58c71e28654ef525077b7a7bbdbd15dee4a0f0af4477b61fbbdc941e05e88f02c3877b else 0x1a543fb13a1da4a10fac3887631bc3b55721de4a10eef4487749ec3b98d61d989600355d85901ec39d5721664b70b355c87092842cb16e166ab90d12508687a243425561a06390d235686862d42c98d61918710ca63486462b42cd5721840650c2c3885949bc2c98de166ab90b525085a7a242d24f6168c6b0b2c3f00102742a80fa15406d0ab25182b027c26812e13408709a03f84d01bc2680ae13404f09b25082baae422c9421158ab08a65684592842318aa118ca908af4f82baae41bc96a0de4a1082c408374a0c1bc9420f1e8907864283c4a041bc9420e8c8106f25083802041bbd2e0aeab906525a83202b41900fa0c9e8b05725182c928416012e0b006905a03f82c7a2415b0e00064a0fcd55c827320c13bd55f9a4a10452508247a2411190e089ea8fcd56081d7aa40ea5820746c103af4f7e603040d00c2069e8afcd25081402ac0a49420580a90280318147a23f355720364a101ac4e80d61c40698d603466501ac557e69283fb25520246a9012f4f7f67a2bfb4942019e88fec348804621bfb30fdfd9872fed2507ff) else (if Nat.blt page 18 then 0x19a47f8d0a3e24a11f2c4f8f992847d0ca63e927b1f23408f87a580080323daabb1900598f202ac7900363caab919125b8c89284743d563a18ab1d06568e892847518aa3a8ca91d00558e892d46455723764a11cac4c8dd4a6c6ec942381e891c06428e04a646ec942378c991bb2568c892846d25563680b51900588d802bc6400aa3580ad19155c8d401f46400a234806719155c8cc92b466016a33005519801d8cc019464557232526519202a8c87a2800812a30c07d1860368c3007461c94623c09716c0438b601fc5b00de2d805716c0278b632a45c99222e4c611720138b601a45b803e2da4a111f2508b362ac59813e23eab915c35a8ae01b45700222b809711f55c8ac01fc47d572295ead14b2508a87a4452c942298c7914a03788faae44d8d5a26c0a914205a89b01b44d80a626e4a113863e89c01444d80ce23eab912ec5689761f44b80ae23eab912895689400fc47d5722400b512003689000dc47bd10006ab90ec36088c92dc3b49561da4a30ed55c88701ec43c9421d86a910ac4f876aae43fc9421fde890fe94987f else (if Nat.blt page 19 then 0x928800bd565f809f2d635a97b01b4bd812e5ac6ad2ee05a97701b4bb80fe5adead2e8f4a97401bcb580ce5ad8ad2e0c4a970015cb5a55a5b52952da01f96b00dcb5c9400040392d355d93202ccb1013658807d2c40329620154b1007658aab926525193202acafc9424c98af26555c95761c4aba4f2568c6b2ae31c9581994abb1564c98c12a83609544adc9931525498c92a2957932aae4a6a4b2534c5329a9559326304a4a5825246c129265b9321adc9919925186af26555c93a92849d31564e98a928295993a4aac9d31524f52a927a65993a18f49d0c524e86ad265251933928499c9424d0c6526862093418f4998d524c9e9e00203e930aae47c496e3e009925b55c92b1ab495c96a3e009925355c92892cc7c00f249406124af448f862147c24d24892851f125091f627c8fa5023e188123894091c321c7c494245987123293491661c48b98d2458c851f155c910928488312644129322034e910320c7c4942411e8b20925090b00cc85bd1241189f20893f90431fc8230e2414c7b20a34290432047c24d23fc66b1fef44900 else 0xc4998c0274c0019262809730002a9880254c000fe60009d30802a98401f4c000ca60127d30202a980))))) 25 (i &&& 127)

def s24Data : (Nat → Nat × Nat) := fun i =>
  let e := s24Parent i
  (e &&& 4095, e >>> 12)
def s24Tags := dagTraceTags s24Mask 162 (dagTagBases s24StockWords 0x3fffffffffffffffffffffffff000000000000000ffffffffffffff000000000003fffffffffc00003ffffff00000003fffffffffffffffff0000fffffffe0003fff8000fffff8000003fffffffffffffffc07800fc01fe0380001fff800fff000fffffffffef19e03cf07e70df8007c01ffff03ffffc03fc0037b5f7c83bfe5e3f9fc1ef07f0f30f80fffff8f80 0x2021443e33993baf1e399ef70f0000008080808007c7aef07319b11000611040003bffdf9f1f1199c17fffff00044021cf1f669ccfcfbcef962407566ebb600c3fffc6408fbf3c108a0a1be71f6feeaf777806a00fe61fe1720801f73a625d3424b5a7debb3e71ae23efc7e72cfb00fd48fcdf49efefe4bfec637f5f6ec3bff5e3fdf61efa7daf38f90efdffcfc0 162) 11 s24Data
def s24States := dagTrace s24Mask s24StockWords 11 s24Data
def s24MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := []
def s24Moves := dagMoves s24MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Autos : DagMovesOK s24Mask s24Goal 128 s24Moves := dagMovesOfCheck (by decide +kernel)
def s24Choices : Nat → Nat := fun i => unpack 0x221c1120c01484890040163587009852fc0221c00004d3020090043d0040221c8700402214010208724c0f0458300000802000840269d83005d30241208400054020093d00411014000100100402015a701405014050040100422004080000500400000010142141c0304c0102401035170fc0822d0b000000048300000405816059560d8168c23405a72048121406001810018160c81406092040169483404000000340485204000008360d8120400605a308d0100000485a76fe0060c010042227d830050000401000014040269c08001210840000000404004852900a004141140c8122c026140348c22080020840269c01085854fc02004010892f00801004010040000000000050000203c0208905008000040149c02414050080048400485250080000002084020000008d27004020850500002494020080548c0f6240200d8960c020092d0088904600404810259d0058d2148100402205c12f5830089d40c0248d02084124000200802c64810018168c010858540c0500401008013453d004010052d0040100401004010000d0880100401000014052d0080000121084000000040400484004052300d01008224140302402000024340d21c210152108c004840169d01404044142500d20494050080008c2009c120487108d05009bf08c000000100c0008c000360008c00000230000900000000000002329e004944100121001414b4330440048400485b72bc8b0080360c020002249c02208020092d0802028c8300402004080040027c150550065c83008020180122c81084210002940421004014b4830000100c0000c020000002400004210002300003000000000000c000000020c00000020000020c00000830008b008020200108400000000008322c830040300023008000002900000000040b4af2fc870840020cab004000000108503004000882209c0200920004096b40300400088014b4af60c0134d01684016041140401484000052100121406000c501045004040100000405b720400605a9009a50140100401010026153f02402224090089d084092080300d0100da90860042403084224b421024a701400684056b4030a40902400204214240100c29084324800200000000026f40000c0000c23480010008920400000892a400024091c40200080025000018d0000300900005030a401004010000500401044016b4050140500804704230f48f0040308d2300c2249d0080c0300c2d088220042100000000832ac01004010c40138c0200a1000402004ad008020008b044118001140011000013cc21084218a4af0040223c010088f80001048010000104cd3000810008320cab00c00004000002800802004022fc0300c0200802004020082f00819204890080204801004122740302400004000000008803000090b4020088b004118000104801004000000000413200e308421084808a42f2140100802001252149d004014040100000400210048149500404050842122402414020040249409008020010100561214000010120103008010056108421084210000000000084012042108401400210852508421080200802008425084830842100000404000008040c210240048400a0004200030842108c022048100402004210f5210842108420081200043d004850049d00401004010a01100412000000000001400004010000001400000010f40000001004032b5050080200a000009d0000101401004094140100000045204b4004040420083024040080000100004d100c010010148002004710840100401094012040120c0100005004010040000000000000c40261400014050240901000010410041108025004000c40200404004110809d0008008401604000000040004400000008062c01000010f485004010860048c0108825c04010056109024004ad00501494020092002401784000000008400000830000020cad00401008010f401004020040100400036000041200401000150f44000000000000001101000800008040080000002010f403000010000010002008028003d00c0500802008000000000400008000080d0080800819004710080204a000047100c4100001000000000400c00104410042100000804000041200000000008040002400000008440000000806010100401020004000440400000000008043d006000040200601004200040100031180020f40300c21000010261000200024020047100c0300e0000402008118240301400004001800300004008020000010402000010b40d21c21085310043100d33000020002702008024010000d4b700000004b435080210002100008002012bc9b04c0248c0248d0148c02008000009326c8304c0401004000040f42008020081a304411045004c4930440048400484210440000000845b72040501421044000342100c110853524c11001010010140400000930440001421404000000000013000000000060d936fc8708400605a34840148408020094a40148521054018000102001805a72cc0026c11001210410000121000204800000039000000003b4042100000000000f400001210001004410400100801004100c4c050140500005000004040d01403604012753f2cc012643300923008084880200839080330cc02008021c400000004f4010052100408022000200840319044090401104011401310140501400484090140220010010057453d00401004014f40100401004010041d0000204401004014f40800000484010000000101000004052900c11008000090500c09008000090d0540048400054000000008d3d00802000010540208401000000840000020024000080200000000000252d00400001000052d005010052100c03000000080100811004020f40302411000000000800c0002402044010083d0200100401000000002500001000015840100000044004800200401005001c401004000100000000094000000058403104110000010003000410000000011000040040100c00000411440100802008020093d044010401104011401310040100100004000013d00c0300c0048434004050080204812010104040001571014410400100000000080140010400000000142000002014000040001400000001040000000004000480100011000010000001413000000005100000000000000000000064000000004000000000000000019104030640000400404000010500100004030000006400004010000100000000514741d21c110c60048c0108827c44010052d08822044000840000000000832ac0140401484080202802401035ad084000840000400000000d401004018000102201000000000004000000000000000000000010cc01004004000100000000054f4af24c310012100121080310c40000000845b7214050c4044cc010100209410c4401005610d034044bd0150149404010280240178410040100840400093088220a1016b400000000c0000a010000000f40300c7004840405712b4010088d0040223600004000400201401004000008523400000852b403000010002800802800022b4050140200002008220082d0080002400000893040200810008050080000000000193040510400004000002200c001046108822004000000020cad0040100400084022b40501400024008004100002014e10940000403000240000200000184ad08822004ad004010052000021008ad00c030a0290a00002412004e1304410001000400000a8000090000010400020a50800020800024050140002408014a5000003840008800000220000900000000000000000002088230000000005000611842508403000240000200000184ad0140005485004014040100000400210000100c000000300c00040020000000009084000000021400004000000000c000000020c2100000001830000000083001010000000c00000000040000000000010000000089000000008322c2d24c3100121001210c43100000002116dc0263c010089f4002180001005a740400605b900c21401a500c030090049c0220401224028000148c0302421001014b5004000104400000000008326c01084014840300e0002401015ad08c2100c0008c0200000024af0080100402004310052500400000210080101001004012009d00c050847000c000140200800000410500100c00000008043d0a42100121004010000082400c01ad00c058040041402001050010000c000000080400c03050fc0f 10 i

def s24Check := fun i => dagCheckNode s24Mask s24Goal s24Chart (dagKnownCloses s24Goal (valuePick s24Cuts (s24Choices i))) 2445 s24States s24Moves s24Links s24Sample s24Tags i
def s24RootAt (token : Nat) : Bool :=
  let s := rootState s24StockWords 11 token
  !dagAllowedRoot s24Witnesses s.2.1 || dagLocal s24Mask s24Goal s24Chart (dagKnownCloses s24Goal s24Cuts) s ||
  dagRef 2445 s24States s24Moves s24Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24RootBlock0 : treeBlock 0 64 s24RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24RootBlock64 : treeBlock 64 64 s24RootAt = true := by decide +kernel
theorem s24RootVerified : treeBlock 0 128 s24RootAt = true := (@treeBlock_merge 0 64 64 s24RootAt s24RootBlock0 s24RootBlock64)
theorem s24Roots : dagCheckRoots s24Mask s24Goal s24Chart (dagKnownCloses s24Goal s24Cuts) s24Witnesses (dagRef 2445 s24States s24Moves s24Links 0) s24StockWords 11 = true := s24RootVerified
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Block0 : treeBlock 0 64 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Block64 : treeBlock 64 64 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Block128 : treeBlock 128 64 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Block192 : treeBlock 192 64 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Block256 : treeBlock 256 64 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Block320 : treeBlock 320 64 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Block384 : treeBlock 384 64 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Block448 : treeBlock 448 64 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Block512 : treeBlock 512 64 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Block576 : treeBlock 576 64 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Block640 : treeBlock 640 64 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Block704 : treeBlock 704 64 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Block768 : treeBlock 768 64 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Block832 : treeBlock 832 64 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Block896 : treeBlock 896 64 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Block960 : treeBlock 960 64 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Block1024 : treeBlock 1024 64 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Block1088 : treeBlock 1088 64 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Block1152 : treeBlock 1152 64 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Block1216 : treeBlock 1216 64 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Block1280 : treeBlock 1280 64 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Block1344 : treeBlock 1344 64 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Block1408 : treeBlock 1408 64 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Block1472 : treeBlock 1472 64 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Block1536 : treeBlock 1536 64 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Block1600 : treeBlock 1600 64 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Block1664 : treeBlock 1664 64 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Block1728 : treeBlock 1728 64 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Block1792 : treeBlock 1792 64 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Block1856 : treeBlock 1856 64 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Block1920 : treeBlock 1920 64 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Block1984 : treeBlock 1984 64 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Block2048 : treeBlock 2048 64 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Block2112 : treeBlock 2112 64 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Block2176 : treeBlock 2176 64 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Block2240 : treeBlock 2240 64 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Block2304 : treeBlock 2304 64 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Block2368 : treeBlock 2368 64 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Block2432 : treeBlock 2432 13 s24Check = true := by decide +kernel
theorem s24Verified : treeBlock 0 2445 s24Check = true := (@treeBlock_merge 0 1216 1229 s24Check (@treeBlock_merge 0 576 640 s24Check (@treeBlock_merge 0 256 320 s24Check (@treeBlock_merge 0 128 128 s24Check (@treeBlock_merge 0 64 64 s24Check s24Block0 s24Block64) (@treeBlock_merge 128 64 64 s24Check s24Block128 s24Block192)) (@treeBlock_merge 256 128 192 s24Check (@treeBlock_merge 256 64 64 s24Check s24Block256 s24Block320) (@treeBlock_merge 384 64 128 s24Check s24Block384 (@treeBlock_merge 448 64 64 s24Check s24Block448 s24Block512)))) (@treeBlock_merge 576 320 320 s24Check (@treeBlock_merge 576 128 192 s24Check (@treeBlock_merge 576 64 64 s24Check s24Block576 s24Block640) (@treeBlock_merge 704 64 128 s24Check s24Block704 (@treeBlock_merge 768 64 64 s24Check s24Block768 s24Block832))) (@treeBlock_merge 896 128 192 s24Check (@treeBlock_merge 896 64 64 s24Check s24Block896 s24Block960) (@treeBlock_merge 1024 64 128 s24Check s24Block1024 (@treeBlock_merge 1088 64 64 s24Check s24Block1088 s24Block1152))))) (@treeBlock_merge 1216 640 589 s24Check (@treeBlock_merge 1216 320 320 s24Check (@treeBlock_merge 1216 128 192 s24Check (@treeBlock_merge 1216 64 64 s24Check s24Block1216 s24Block1280) (@treeBlock_merge 1344 64 128 s24Check s24Block1344 (@treeBlock_merge 1408 64 64 s24Check s24Block1408 s24Block1472))) (@treeBlock_merge 1536 128 192 s24Check (@treeBlock_merge 1536 64 64 s24Check s24Block1536 s24Block1600) (@treeBlock_merge 1664 64 128 s24Check s24Block1664 (@treeBlock_merge 1728 64 64 s24Check s24Block1728 s24Block1792)))) (@treeBlock_merge 1856 320 269 s24Check (@treeBlock_merge 1856 128 192 s24Check (@treeBlock_merge 1856 64 64 s24Check s24Block1856 s24Block1920) (@treeBlock_merge 1984 64 128 s24Check s24Block1984 (@treeBlock_merge 2048 64 64 s24Check s24Block2048 s24Block2112))) (@treeBlock_merge 2176 128 141 s24Check (@treeBlock_merge 2176 64 64 s24Check s24Block2176 s24Block2240) (@treeBlock_merge 2304 64 77 s24Check s24Block2304 (@treeBlock_merge 2368 64 13 s24Check s24Block2368 s24Block2432))))))
theorem s24Blocks : treeBlock 0 2445 s24Check = true := s24Verified
theorem s24Known : Known s24Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s4Stock) s2Stock) s7Stock) s12Stock) s20Stock) s21Stock) s19Stock) s16Stock) s23Stock) s22Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Stock : Lower s24Mask s24StockWords s24Goal 12 := by
  apply lowerDag (choices := s24Choices) _ _ _ _ s24Autos _ _ _ s24Known _ s24Roots s24Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s24StockWords; decide +kernel
  · decide +kernel
  · simp only [s24Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel


theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (0xfffffffffffc0000fc00a000f0000000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t := by
  intro t h
  let raw : List (BitVec 128) := [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0xcccccccccccccccccccccccccccccccc, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00ff00ff00ff00ff00, 0xffff0000ffff0000ffff0000ffff0000, 0xffffffff00000000ffffffff00000000, 0xffffffffffffffff0000000000000000]
  let goal : BitVec 128 := 0xfffffffffffc0000fc00a000f0000000
  have root : Lower (fullMask 128) (raw.map BitVec.toNat) goal.toNat 12 :=
    hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) s24Stock
  exact hcsLower (n := 7) raw goal 12 _ (by decide +kernel) (by decide +kernel) root t h

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness : Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [3, 8]⟩, ⟨.and, [6, 9]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [2, 12]⟩, ⟨.or, [6, 13]⟩, ⟨.and, [4, 14]⟩, ⟨.or, [5, 16]⟩, ⟨.and, [15, 17]⟩], 18⟩
end PEqualNP.Outside.V_meta_111906__k12_aux

open PEqualNP.Outside.V_meta_111906__k12_aux in
theorem PEqualNP.Outside.V_meta_111906__k12 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920933627778254838538514202624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920933627778254838538514202624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t := by
  exact ⟨⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩, lower⟩
