import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3268_aux

open Classical

variable {N : Nat}

abbrev V (N : Nat) := Fin N
abbrev Ed (N : Nat) := V N × V N

def Tree (C : Finset (Finset (V N))) : Prop :=
  Finset.univ∈C ∧ (∀ S∈C, S.Nonempty) ∧
    (∀ S∈C, ∀ T∈C, Disjoint S T ∨ S⊆T ∨ T⊆S) ∧
    ∀ S∈C, 1 < S.card → ∃ A∈C, ∃ B∈C, Disjoint A B ∧ A∪B=S

def ends (e : Ed N) : Finset (V N) := {e.1,e.2}

noncomputable def inside (S : Finset (V N)) (F : Finset (Ed N)) : Finset (Ed N) :=
  F.filter (fun e => ends e ⊆ S)

noncomputable def holes (S : Finset (V N)) (F : Finset (Ed N)) : Finset (V N) :=
  S \ (inside S F).biUnion ends

def Ordered (S : Finset (V N)) (F : Finset (Ed N)) : Prop :=
  ∀ e∈F, e.1 < e.2 ∧ ends e⊆S

def Separated (F : Finset (Ed N)) : Prop := (↑F : Set (Ed N)).PairwiseDisjoint ends

def Valid (C : Finset (Finset (V N))) (S : Finset (V N)) (F : Finset (Ed N)) : Prop :=
  Ordered S F ∧ Separated F ∧ ∀ T∈C, T⊆S → (holes T F).card ≤ 2

abbrev Charts (C : Finset (Finset (V N))) (S : Finset (V N)) (k : Nat) :=
  {F : Finset (Ed N) // Valid C S F ∧ (holes S F).card=k}

noncomputable def cnt (C : Finset (Finset (V N))) (S : Finset (V N)) (k : Nat) : Nat :=
  Nat.card (Charts C S k)

theorem mem_inside {S : Finset (V N)} {F : Finset (Ed N)} {e : Ed N} :
    e∈inside S F ↔ e∈F ∧ ends e⊆S := by simp [inside]

theorem mem_holes {S : Finset (V N)} {F : Finset (Ed N)} {i : V N} :
    i∈holes S F ↔ i∈S ∧ ¬∃ e∈inside S F, i∈ends e := by
  simp only [holes,Finset.mem_sdiff,Finset.mem_biUnion]

theorem card_ends {e : Ed N} (h : e.1 < e.2) : (ends e).card=2 := by
  simp [ends,h.ne]

theorem ends_subset {e : Ed N} {S : Finset (V N)} :
    ends e⊆S ↔ e.1∈S ∧ e.2∈S := by simp [ends,Finset.insert_subset_iff]

theorem restricted_valid {C : Finset (Finset (V N))} {S A : Finset (V N)}
    {F : Finset (Ed N)} (hv : Valid C S F) (hA : A⊆S) : Valid C A (inside A F) := by
  refine ⟨fun e he => ⟨(hv.1 e (mem_inside.mp he).1).1,(mem_inside.mp he).2⟩,?_,?_⟩
  · intro x hx y hy h
    exact hv.2.1 (mem_inside.mp hx).1 (mem_inside.mp hy).1 h
  · intro T hT sub
    have eq : inside T (inside A F)=inside T F := by
      ext e
      simp only [mem_inside]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans sub⟩,h.2⟩⟩
    simpa only [holes,eq] using hv.2.2 T hT (sub.trans hA)

theorem inside_self {S : Finset (V N)} {F : Finset (Ed N)} (h : Ordered S F) :
    inside S F=F := by
  ext e
  exact mem_inside.trans ⟨And.left,fun he => ⟨he,(h e he).2⟩⟩

theorem hole_eq_card {S : Finset (V N)} {F : Finset (Ed N)}
    (h : Ordered S F) (sep : Separated F) :
    (holes S F).card + 2*F.card=S.card := by
  have sub : F.biUnion ends⊆S := by
    intro i hi
    obtain ⟨e,he,hi⟩ := Finset.mem_biUnion.mp hi
    exact (h e he).2 hi
  have e : (F.biUnion ends).card=2*F.card := by
    rw [Finset.card_biUnion sep]
    rw [Finset.sum_congr rfl (fun e he => card_ends (h e he).1)]
    simp [Nat.mul_comm]
  rw [holes,inside_self h,Finset.card_sdiff_of_subset sub,← e]
  exact Nat.sub_add_cancel (Finset.card_le_card sub)

theorem children_cuts {C : Finset (Finset (V N))} (h : Tree C)
    {S A B T : Finset (V N)} (hA : A∈C) (hB : B∈C) (hT : T∈C)
    (_dj : Disjoint A B) (eq : A∪B=S) (ht : T⊆S) :
    T=S ∨ T⊆A ∨ T⊆B := by
  rcases h.2.2.1 T hT A hA with d|s|s
  · right
    right
    intro x hx
    rcases Finset.mem_union.mp (eq ▸ ht hx) with a|b
    · exact (Finset.disjoint_left.mp d hx a).elim
    · exact b
  · exact Or.inr (Or.inl s)
  · rcases h.2.2.1 T hT B hB with d|r|r
    · right
      left
      intro x hx
      rcases Finset.mem_union.mp (eq ▸ ht hx) with a|b
      · exact a
      · exact (Finset.disjoint_left.mp d hx b).elim
    · exact Or.inr (Or.inr r)
    · exact Or.inl (Finset.Subset.antisymm ht (eq ▸ Finset.union_subset s r))

def canonical (e : Ed N) : Ed N := (min e.1 e.2,max e.1 e.2)

theorem ends_canon (e : Ed N) : ends (canonical e)=ends e := by
  rcases le_total e.1 e.2 with h|h
  · simp [canonical,min_eq_left h,max_eq_right h]
  · ext v
    simp [canonical,min_eq_right h,max_eq_left h,ends,or_comm]

theorem canon_lt {e : Ed N} (h : e.1 ≠ e.2) : (canonical e).1 < (canonical e).2 := by
  rcases lt_or_gt_of_ne h with h|h
  · simpa [canonical,min_eq_left h.le,max_eq_right h.le] using h
  · simpa [canonical,min_eq_right h.le,max_eq_left h.le] using h

theorem canon_recovers {e : Ed N} (h : e.1 < e.2) : canonical e=e := by
  exact Prod.ext (min_eq_left h.le) (max_eq_right h.le)

def CrossOn (U W : Finset (V N)) (F : Finset (Ed N)) : Prop :=
  (∀ e∈F,e.1∈U ∧ e.2∈W) ∧
    Set.InjOn Prod.fst (↑F : Set (Ed N)) ∧ Set.InjOn Prod.snd (↑F : Set (Ed N))

abbrev Bridges (U W : Finset (V N)) (j : Nat) :=
  {F : Finset (Ed N) // CrossOn U W F ∧ F.card=j}

theorem cross_separated {U W : Finset (V N)} {F : Finset (Ed N)} (dj : Disjoint U W)
    (h : CrossOn U W F) : Separated F := by
  intro e he f hf ne
  apply Finset.disjoint_left.mpr
  intro v he' hf'
  simp only [ends,Finset.mem_insert,Finset.mem_singleton] at he' hf'
  rcases he' with h₁|h₁ <;> rcases hf' with h₂|h₂
  · exact ne (h.2.1 he hf (h₁.symm.trans h₂))
  · exact Finset.disjoint_left.mp dj (h₁.symm ▸ (h.1 e he).1) (h₂.symm ▸ (h.1 f hf).2)
  · exact Finset.disjoint_left.mp dj (h₂.symm ▸ (h.1 f hf).1) (h₁.symm ▸ (h.1 e he).2)
  · exact ne (h.2.2 he hf (h₁.symm.trans h₂))

theorem separated_cross {U W : Finset (V N)} {F : Finset (Ed N)}
    (h : ∀ e∈F,e.1∈U ∧ e.2∈W) (s : Separated F) : CrossOn U W F := by
  refine ⟨h,?_,?_⟩
  · intro e he f hf eq
    by_contra ne
    exact Finset.disjoint_left.mp (s he hf ne)
      (by simp [ends] : e.1∈ends e) (by simp [ends,eq])
  · intro e he f hf eq
    by_contra ne
    exact Finset.disjoint_left.mp (s he hf ne)
      (by simp [ends] : e.2∈ends e) (by simp [ends,eq])

def orient (A : Finset (V N)) (e : Ed N) : Ed N :=
  if e.1∈A then e else (e.2,e.1)

theorem orient_ends (A : Finset (V N)) (e : Ed N) : ends (orient A e)=ends e := by
  by_cases h : e.1∈A <;> ext x <;> simp [orient,h,ends,or_comm]

theorem orient_canon {A B : Finset (V N)} {e : Ed N} (dj : Disjoint A B)
    (h : e.1∈A ∧ e.2∈B) : orient A (canonical e)=e := by
  rcases lt_or_gt_of_ne (show e.1 ≠ e.2 from fun h' => Finset.disjoint_left.mp dj (h' ▸ h.1) h.2) with a|a
  · simp [canonical,orient,min_eq_left a.le,max_eq_right a.le,h.1]
  · have hn : e.2∉A := fun he => Finset.disjoint_left.mp dj he h.2
    simp [canonical,orient,min_eq_right a.le,max_eq_left a.le,hn]

theorem canon_orient {A : Finset (V N)} {e : Ed N} (h : e.1 < e.2) :
    canonical (orient A e)=e := by
  by_cases ha : e.1∈A
  · simpa [orient,ha] using canon_recovers h
  · simp [orient,ha,canonical,min_eq_right h.le,max_eq_left h.le]

noncomputable def crossing (A B : Finset (V N)) (F : Finset (Ed N)) : Finset (Ed N) :=
  (F.filter (fun e => ¬ends e⊆A ∧ ¬ends e⊆B)).image (orient A)

noncomputable def join (F G X : Finset (Ed N)) : Finset (Ed N) :=
  F∪G∪X.image canonical

theorem cross_outside {A B : Finset (V N)} (dj : Disjoint A B) {e : Ed N}
    (h : e.1∈A ∧ e.2∈B) : ¬ends e⊆A ∧ ¬ends e⊆B := by
  exact ⟨fun h' => Finset.disjoint_left.mp dj (ends_subset.mp h').2 h.2,
    fun h' => Finset.disjoint_left.mp dj h.1 (ends_subset.mp h').1⟩

theorem holes_subset (A : Finset (V N)) (F : Finset (Ed N)) : holes A F⊆A :=
  fun _ h => (mem_holes.mp h).1

theorem crossing_on {S A B : Finset (V N)} {F : Finset (Ed N)}
    (o : Ordered S F) (sep : Separated F) (dj : Disjoint A B) (hS : A∪B=S) :
    CrossOn (holes A (inside A F)) (holes B (inside B F)) (crossing A B F) := by
  have valid_e (e : Ed N) (he : e∈crossing A B F) :
      ∃ g∈F, ¬ends g⊆A ∧ ¬ends g⊆B ∧ ends e=ends g ∧ e.1∈A ∧ e.2∈B := by
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨gf,nga,ngb⟩ := Finset.mem_filter.mp hg
    have ha := ends_subset.mp (o g gf).2
    refine ⟨g,gf,nga,ngb,orient_ends _ _,?_⟩
    rcases Finset.mem_union.mp (hS ▸ ha.1) with a|b
    · rcases Finset.mem_union.mp (hS ▸ ha.2) with a'|b'
      · exact (nga (ends_subset.mpr ⟨a,a'⟩)).elim
      · simpa only [orient,a,ite_true] using And.intro a b'
    · rcases Finset.mem_union.mp (hS ▸ ha.2) with a'|b'
      · have na : g.1∉A := fun na => Finset.disjoint_left.mp dj na b
        simpa only [orient,na,ite_false] using And.intro a' b
      · exact (ngb (ends_subset.mpr ⟨b,b'⟩)).elim
  apply separated_cross
  · intro e he
    obtain ⟨g,hg,hga,hgb,eq,ea,eb⟩ := valid_e _ he
    constructor
    · apply mem_holes.mpr
      refine ⟨ea,?_⟩
      rintro ⟨f,hf,h⟩
      have ff := mem_inside.mp (mem_inside.mp hf).1
      have ne : f ≠ g := fun ee => hga (ee ▸ ff.2)
      exact Finset.disjoint_left.mp (sep ff.1 hg ne) h (eq ▸ (by simp [ends] : e.1∈ends e))
    · apply mem_holes.mpr
      refine ⟨eb,?_⟩
      rintro ⟨f,hf,h⟩
      have ff := mem_inside.mp (mem_inside.mp hf).1
      have ne : f ≠ g := fun ee => hgb (ee ▸ ff.2)
      exact Finset.disjoint_left.mp (sep ff.1 hg ne) h (eq ▸ (by simp [ends] : e.2∈ends e))
  · intro e he f hf ne
    obtain ⟨e',he',ee⟩ := Finset.mem_image.mp he
    obtain ⟨f',hf',ff⟩ := Finset.mem_image.mp hf
    subst e
    subst f
    change Disjoint (ends (orient A e')) (ends (orient A f'))
    rw [orient_ends,orient_ends]
    exact sep (Finset.mem_filter.mp he').1 (Finset.mem_filter.mp hf').1
      (fun h => ne (congrArg (orient A) h))

theorem join_split {A B : Finset (V N)} {F : Finset (Ed N)} (o : Ordered (A∪B) F) :
    join (inside A F) (inside B F) (crossing A B F)=F := by
  ext e
  constructor
  · intro he
    rcases Finset.mem_union.mp he with ab|cx
    · rcases Finset.mem_union.mp ab with a|b
      · exact (mem_inside.mp a).1
      · exact (mem_inside.mp b).1
    · obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp cx
      obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hg
      have ff := (Finset.mem_filter.mp hf).1
      simpa only [canon_orient (o f ff).1] using ff
  · intro he
    by_cases ea : ends e⊆A
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (mem_inside.mpr ⟨he,ea⟩))
    by_cases eb : ends e⊆B
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (mem_inside.mpr ⟨he,eb⟩))
    exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨orient A e,Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨he,ea,eb⟩,rfl⟩,
      canon_orient (o e he).1⟩)

theorem join_props {A B : Finset (V N)} {F G X : Finset (Ed N)}
    (dj : Disjoint A B) (of : Ordered A F) (og : Ordered B G) (sf : Separated F)
    (sg : Separated G) (cx : CrossOn (holes A F) (holes B G) X) :
    Ordered (A∪B) (join F G X) ∧ Separated (join F G X) ∧
      (join F G X).card=F.card+G.card+X.card ∧
      inside A (join F G X)=F ∧ inside B (join F G X)=G ∧
      crossing A B (join F G X)=X := by
  let Y := X.image canonical
  have cross (e : Ed N) (he : e∈X) : e.1∈A ∧ e.2∈B :=
    ⟨holes_subset _ _ (cx.1 e he).1,holes_subset _ _ (cx.1 e he).2⟩
  have noA (e) (he : e∈Y) : ¬ends e⊆A := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp he
    rw [ends_canon]
    exact (cross_outside dj (cross x hx)).1
  have noB (e) (he : e∈Y) : ¬ends e⊆B := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp he
    rw [ends_canon]
    exact (cross_outside dj (cross x hx)).2
  have sepfg (e) (he : e∈F) (f) (hf : f∈G) : Disjoint (ends e) (ends f) :=
    dj.mono (of e he).2 (og f hf).2
  have wall (e) (he : e∈F∪G) (f) (hf : f∈Y) : Disjoint (ends e) (ends f) := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hf
    rw [ends_canon]
    apply Finset.disjoint_left.mpr
    intro v ve vx
    have ha := cx.1 x hx
    simp only [ends,Finset.mem_insert,Finset.mem_singleton] at vx
    rcases Finset.mem_union.mp he with h|h
    · rcases vx with rfl|rfl
      · exact (mem_holes.mp ha.1).2 ⟨e,mem_inside.mpr ⟨h,(of e h).2⟩,ve⟩
      · exact Finset.disjoint_left.mp dj ((of e h).2 ve) (cross x hx).2
    · rcases vx with rfl|rfl
      · exact Finset.disjoint_left.mp dj (cross x hx).1 ((og e h).2 ve)
      · exact (mem_holes.mp ha.2).2 ⟨e,mem_inside.mpr ⟨h,(og e h).2⟩,ve⟩
  have io : Set.InjOn canonical (↑X : Set (Ed N)) := by
    intro e he f hf h
    simpa only [orient_canon dj (cross e he),orient_canon dj (cross f hf)] using congrArg (orient A) h
  have sd : Separated Y := by
    have s := cross_separated (dj.mono (holes_subset A F) (holes_subset B G)) cx
    intro e he f hf ne
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hf
    change Disjoint (ends (canonical x)) (ends (canonical y))
    rw [ends_canon,ends_canon]
    exact s hx hy (fun h => ne (congrArg canonical h))
  have dfg : Disjoint F G := Finset.disjoint_left.mpr (fun e he hf =>
    Finset.disjoint_left.mp (sepfg e he e hf) (by simp [ends] : e.1∈ends e) (by simp [ends]))
  have dxy : Disjoint (F∪G) Y := Finset.disjoint_left.mpr (fun e he hf =>
    Finset.disjoint_left.mp (wall e he e hf) (by simp [ends] : e.1∈ends e) (by simp [ends]))
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro e he
    rcases Finset.mem_union.mp he with fg|xy
    · rcases Finset.mem_union.mp fg with ff|gg
      · exact ⟨(of e ff).1,(of e ff).2.trans Finset.subset_union_left⟩
      · exact ⟨(og e gg).1,(og e gg).2.trans Finset.subset_union_right⟩
    · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp xy
      have hx' := cross x hx
      refine ⟨canon_lt (fun eq => Finset.disjoint_left.mp dj hx'.1 (eq ▸ hx'.2)),?_⟩
      rw [ends_canon]
      exact ends_subset.mpr ⟨Finset.mem_union_left _ hx'.1,Finset.mem_union_right _ hx'.2⟩
  · unfold Separated at *
    change (↑(F∪G∪Y) : Set (Ed N)).PairwiseDisjoint ends
    simp only [Finset.coe_union]
    exact (sf.union sg (fun e he f hf _ => sepfg e he f hf)).union sd
      (fun e he f hf _ => wall e (Finset.mem_union.mpr he) f hf)
  · change (F∪G∪Y).card=_
    rw [Finset.card_union_of_disjoint dxy,Finset.card_union_of_disjoint dfg,Finset.card_image_of_injOn io]
  · ext e
    refine mem_inside.trans ⟨?_,fun h => ⟨Finset.mem_union_left _ (Finset.mem_union_left _ h),(of e h).2⟩⟩
    rintro ⟨he,ha⟩
    rcases Finset.mem_union.mp he with fg|xy
    · rcases Finset.mem_union.mp fg with ff|gg
      · exact ff
      · exact (Finset.disjoint_left.mp dj (ends_subset.mp ha).1 (ends_subset.mp (og e gg).2).1).elim
    · exact (noA e xy ha).elim
  · ext e
    refine mem_inside.trans ⟨?_,fun h => ⟨Finset.mem_union_left _ (Finset.mem_union_right _ h),(og e h).2⟩⟩
    rintro ⟨he,hb⟩
    rcases Finset.mem_union.mp he with fg|xy
    · rcases Finset.mem_union.mp fg with ff|gg
      · exact (Finset.disjoint_left.mp dj (ends_subset.mp (of e ff).2).1 (ends_subset.mp hb).1).elim
      · exact gg
    · exact (noB e xy hb).elim
  · have eq : (join F G X).filter (fun e => ¬ends e⊆A ∧ ¬ends e⊆B)=Y := by
      ext e
      constructor
      · intro he
        obtain ⟨mm,na,nb⟩ := Finset.mem_filter.mp he
        rcases Finset.mem_union.mp mm with fg|xy
        · rcases Finset.mem_union.mp fg with ff|gg
          · exact (na (of e ff).2).elim
          · exact (nb (og e gg).2).elim
        · exact xy
      · intro h
        exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ h,noA e h,noB e h⟩
    unfold crossing
    rw [eq]
    ext e
    constructor
    · intro he
      obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp he
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hf
      rwa [orient_canon dj (cross x hx)]
    · intro he
      exact Finset.mem_image.mpr ⟨canonical e,Finset.mem_image.mpr ⟨e,he,rfl⟩,orient_canon dj (cross e he)⟩

abbrev Matrix (A B : Type) (j : Nat) :=
  {F : Finset (A×B) // (∀ e∈F, ∀ f∈F, e.1=f.1 → e=f) ∧
    (∀ e∈F, ∀ f∈F, e.2=f.2 → e=f) ∧ F.card=j}

theorem matrix_congr {A B A' B' : Type} (e : A≃A') (f : B≃B') (j : Nat) :
    Nat.card (Matrix A B j)=Nat.card (Matrix A' B' j) := by
  let g := Equiv.prodCongr e f
  have good (s : Finset (A×B)) :
      ((∀ x∈s, ∀ y∈s, x.1=y.1 → x=y) ∧ (∀ x∈s, ∀ y∈s, x.2=y.2 → x=y) ∧ s.card=j) ↔
      ((∀ x∈s.map g.toEmbedding, ∀ y∈s.map g.toEmbedding, x.1=y.1 → x=y) ∧
       (∀ x∈s.map g.toEmbedding, ∀ y∈s.map g.toEmbedding, x.2=y.2 → x=y) ∧
        (s.map g.toEmbedding).card=j) := by
    constructor
    · rintro ⟨a,b,c⟩
      refine ⟨?_,?_,by simpa only [Finset.card_map] using c⟩
      · intro x hx y hy h
        obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hx
        obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hy
        exact congrArg g (a u hu v hv (e.injective h))
      · intro x hx y hy h
        obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hx
        obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hy
        exact congrArg g (b u hu v hv (f.injective h))
    · rintro ⟨a,b,c⟩
      refine ⟨?_,?_,by simpa only [Finset.card_map] using c⟩
      · intro x hx y hy h
        exact g.injective (a _ (Finset.mem_map.mpr ⟨x,hx,rfl⟩) _
          (Finset.mem_map.mpr ⟨y,hy,rfl⟩) (congrArg e h))
      · intro x hx y hy h
        exact g.injective (b _ (Finset.mem_map.mpr ⟨x,hx,rfl⟩) _
          (Finset.mem_map.mpr ⟨y,hy,rfl⟩) (congrArg f h))
  exact Nat.card_congr (Equiv.subtypeEquiv (Equiv.finsetCongr g) good)

theorem bridge_matrix (U W : Finset (V N)) (j : Nat) :
    Nat.card (Bridges U W j)=Nat.card (Matrix ↥U ↥W j) := by
  let g : (↥U×↥W) ↪ Ed N := (Function.Embedding.subtype _).prodMap (Function.Embedding.subtype _)
  have facts (F : Finset (↥U×↥W)) :
      CrossOn U W (F.map g) ↔
        (∀ e∈F, ∀ f∈F, e.1=f.1 → e=f) ∧ ∀ e∈F, ∀ f∈F, e.2=f.2 → e=f := by
    constructor
    · intro h
      constructor
      · intro a ha b hb eq
        exact g.injective (h.2.1 (Finset.mem_map.mpr ⟨a,ha,rfl⟩)
          (Finset.mem_map.mpr ⟨b,hb,rfl⟩) (congrArg Subtype.val eq))
      · intro a ha b hb eq
        exact g.injective (h.2.2 (Finset.mem_map.mpr ⟨a,ha,rfl⟩)
          (Finset.mem_map.mpr ⟨b,hb,rfl⟩) (congrArg Subtype.val eq))
    · rintro ⟨a,b⟩
      refine ⟨?_,?_,?_⟩
      · intro e he
        obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp he
        exact ⟨x.1.property,x.2.property⟩
      · intro e he f hf eq
        obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp he
        obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hf
        exact congrArg g (a x hx y hy (Subtype.ext eq))
      · intro e he f hf eq
        obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp he
        obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hf
        exact congrArg g (b x hx y hy (Subtype.ext eq))
  let lift : Matrix ↥U ↥W j → Bridges U W j := fun F =>
    ⟨F.val.map g,(facts F.val).mpr ⟨F.property.1,F.property.2.1⟩,
      (Finset.card_map _).trans F.property.2.2⟩
  have inj : Function.Injective lift := by
    intro a b h
    exact Subtype.ext (Finset.map_injective g (congrArg Subtype.val h))
  have surj : Function.Surjective lift := by
    intro F
    let back : ↥F.val → ↥U×↥W := fun e =>
      (⟨e.val.1,(F.property.1.1 _ e.property).1⟩,⟨e.val.2,(F.property.1.1 _ e.property).2⟩)
    let K := F.val.attach.image back
    have eq : K.map g = F.val := by
      ext e
      constructor
      · intro he
        obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp he
        obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ha
        exact x.property
      · intro he
        exact Finset.mem_map.mpr ⟨back ⟨e,he⟩,
          Finset.mem_image.mpr ⟨⟨e,he⟩,Finset.mem_attach _ _,rfl⟩,rfl⟩
    have f := (facts K).mp (eq.symm ▸ F.property.1)
    have c : K.card=j := by rw [← Finset.card_map (f:=g),eq]; exact F.property.2
    exact ⟨⟨K,f.1,f.2,c⟩,Subtype.ext eq⟩
  exact (Nat.card_congr (Equiv.ofBijective lift ⟨inj,surj⟩)).symm

def table (i j k : Nat) : Nat :=
  if k=0 then 1 else if k=1 then i*j else if i=2 ∧ j=2 ∧ k=2 then 2 else 0

def check {A B : Type} [Fintype A] [DecidableEq A] [DecidableEq B]
    (g : A→B) (F : Finset A) : Bool :=
  @decide (∀ e f : A, e∈F → f∈F → g e=g f → e=f)
    (letI (e : A) : Decidable (∀ f : A,e∈F → f∈F → g e=g f → e=f) :=
      Fintype.decidableForallFintype
     Fintype.decidableForallFintype)

def pool (i j k : Nat) : Finset (Finset (Fin i × Fin j)) :=
  ((Finset.univ : Finset (Fin i × Fin j)).powerset).filter
    (fun F => check Prod.fst F = true ∧ check Prod.snd F = true ∧ F.card=k)

theorem counts_small : ∀ i j k : Fin 3,
    (pool i.val j.val k.val).card = table i.val j.val k.val := by
  decide +kernel

theorem matrix_pool (i j k : Nat) : Nat.card (Matrix (Fin i) (Fin j) k)=(pool i j k).card := by
  have h (F) : F∈pool i j k ↔
      (∀ e∈F, ∀ f∈F, e.1=f.1 → e=f) ∧
      (∀ e∈F, ∀ f∈F, e.2=f.2 → e=f) ∧ F.card=k := by
    simp only [pool,Finset.mem_filter,Finset.mem_powerset,Finset.subset_univ,true_and,check,decide_eq_true_eq]
    tauto
  exact (Nat.card_congr (Equiv.subtypeEquivRight fun F => (h F).symm)).trans
    (Nat.card_eq_fintype_card.trans (Fintype.card_coe _))

theorem bridge_table (U W : Finset (V N)) {i j k : Fin 3} (hu : U.card=i.val) (hw : W.card=j.val) :
    Nat.card (Bridges U W k.val)=table i.val j.val k.val := by
  rw [bridge_matrix]
  have e : ↥U ≃ Fin i.val := Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans hu)
  have f : ↥W ≃ Fin j.val := Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans hw)
  exact (matrix_congr e f _).trans ((matrix_pool _ _ _).trans (counts_small i j k))

theorem inside_inside {A B : Finset (V N)} (h : A⊆B) (F : Finset (Ed N)) :
    inside A (inside B F)=inside A F := by
  ext e
  simp only [mem_inside]
  exact ⟨fun p => ⟨p.1.1,p.2⟩,fun p => ⟨⟨p.1,p.2.trans h⟩,p.2⟩⟩

theorem join_valid {C : Finset (Finset (V N))} (h : Tree C)
    {S A B : Finset (V N)} (hA : A∈C) (hB : B∈C) (dj : Disjoint A B) (eq : A∪B=S)
    {F G X : Finset (Ed N)} (vf : Valid C A F) (vg : Valid C B G)
    (cx : CrossOn (holes A F) (holes B G) X)
    {k : Nat} (hk : k ≤ 2) (hc : k+2*X.card=(holes A F).card+(holes B G).card) :
    Valid C S (join F G X) ∧ (holes S (join F G X)).card=k := by
  subst S
  obtain ⟨ord,sep,cs,ia,ib,_⟩ := join_props dj vf.1 vg.1 vf.2.1 vg.2.1 cx
  have an := hole_eq_card vf.1 vf.2.1
  have bn := hole_eq_card vg.1 vg.2.1
  have sn := hole_eq_card ord sep
  have eS := Finset.card_union_of_disjoint dj
  have zz : (holes (A∪B) (join F G X)).card=k := by omega
  refine ⟨⟨ord,sep,?_⟩,zz⟩
  intro T hT hsub
  rcases children_cuts h hA hB hT dj rfl hsub with e|sub|sub
  · simpa only [e,zz] using hk
  · have c : inside T (join F G X)=inside T F := by rw [← inside_inside sub,ia]
    simpa only [holes,c] using vf.2.2 T hT sub
  · have c : inside T (join F G X)=inside T G := by rw [← inside_inside sub,ib]
    simpa only [holes,c] using vg.2.2 T hT sub

abbrev JoinData (C : Finset (Finset (V N))) (A B : Finset (V N)) (k : Nat) :=
  Σ i : Fin 3, Σ j : Fin 3, Σ t : Fin 3, Σ x : Charts C A i.val, Σ y : Charts C B j.val,
    {_z : Bridges (holes A x.val) (holes B y.val) t.val // k+2*t.val=i.val+j.val}

theorem chart_join {C : Finset (Finset (V N))} (h : Tree C)
    {S A B : Finset (V N)} (hA : A∈C) (hB : B∈C) (dj : Disjoint A B) (eq : A∪B=S)
    (k : Nat) (hk : k ≤ 2) : Nonempty (JoinData C A B k ≃ Charts C S k) := by
  classical
  let f (p : JoinData C A B k) : Charts C S k :=
    let x := p.2.2.2.1
    let y := p.2.2.2.2.1
    let z := p.2.2.2.2.2
    ⟨join x.val y.val z.val.val,join_valid h hA hB dj eq x.property.1 y.property.1 z.val.property.1 hk
      (by rw [x.property.2,y.property.2,z.val.property.2]; exact z.property)⟩
  have inj : Function.Injective f := by
    rintro ⟨i,j,t,x,y,z⟩ ⟨i',j',t',x',y',z'⟩ hf
    have ee := congrArg Subtype.val hf
    change join x.val y.val z.val.val=join x'.val y'.val z'.val.val at ee
    have a := join_props dj x.property.1.1 y.property.1.1 x.property.1.2.1 y.property.1.2.1 z.val.property.1
    have b := join_props dj x'.property.1.1 y'.property.1.1 x'.property.1.2.1 y'.property.1.2.1 z'.val.property.1
    have xe : x.val=x'.val := a.2.2.2.1.symm.trans ((congrArg (inside A) ee).trans b.2.2.2.1)
    have ye : y.val=y'.val := a.2.2.2.2.1.symm.trans ((congrArg (inside B) ee).trans b.2.2.2.2.1)
    have ze : z.val.val=z'.val.val := a.2.2.2.2.2.symm.trans ((congrArg (crossing A B) ee).trans b.2.2.2.2.2)
    have ei : i=i' := Fin.ext (x.property.2.symm.trans ((congrArg (fun F => (holes A F).card) xe).trans x'.property.2))
    have ej : j=j' := Fin.ext (y.property.2.symm.trans ((congrArg (fun F => (holes B F).card) ye).trans y'.property.2))
    have et : t=t' := Fin.ext (z.val.property.2.symm.trans ((congrArg Finset.card ze).trans z'.val.property.2))
    subst i'
    subst j'
    subst t'
    have ex : x=x' := Subtype.ext xe
    have ey : y=y' := Subtype.ext ye
    subst x'
    subst y'
    have ez : z=z' := Subtype.ext (Subtype.ext ze)
    subst z'
    rfl
  have surj : Function.Surjective f := by
    intro w
    let x := inside A w.val
    let y := inside B w.val
    let z := crossing A B w.val
    have sA : A⊆S := eq ▸ Finset.subset_union_left
    have sB : B⊆S := eq ▸ Finset.subset_union_right
    have vx := restricted_valid w.property.1 sA
    have vy := restricted_valid w.property.1 sB
    have cx := crossing_on w.property.1.1 w.property.1.2.1 dj eq
    have join_eq : join x y z=w.val := join_split (eq.symm ▸ w.property.1.1)
    have hch := join_props dj vx.1 vy.1 vx.2.1 vy.2.1 cx
    have ca : (holes A x).card ≤ 2 := vx.2.2 A hA Finset.Subset.rfl
    have cb : (holes B y).card ≤ 2 := vy.2.2 B hB Finset.Subset.rfl
    have cz : z.card ≤ 2 := by
      have sub : z.image Prod.fst⊆holes A x := by
        intro v hv
        obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hv
        exact (cx.1 e he).1
      have cc := Finset.card_le_card sub
      rw [Finset.card_image_of_injOn cx.2.1] at cc
      exact cc.trans ca
    let i : Fin 3 := ⟨(holes A x).card,by omega⟩
    let j : Fin 3 := ⟨(holes B y).card,by omega⟩
    let t : Fin 3 := ⟨z.card,by omega⟩
    have hcard := hch.2.2.1
    change (join x y z).card = x.card+y.card+z.card at hcard
    rw [join_eq] at hcard
    have a := hole_eq_card vx.1 vx.2.1
    have b := hole_eq_card vy.1 vy.2.1
    change (holes A x).card + 2*x.card = A.card at a
    change (holes B y).card + 2*y.card = B.card at b
    have ss := hole_eq_card w.property.1.1 w.property.1.2.1
    have hs := (congrArg Finset.card eq.symm).trans (Finset.card_union_of_disjoint dj)
    have hh : k+2*t.val=i.val+j.val := by
      dsimp only [i,j,t]
      rw [w.property.2] at ss
      omega
    exact ⟨⟨i,j,t,⟨x,vx,rfl⟩,⟨y,vy,rfl⟩,⟨⟨z,cx,rfl⟩,hh⟩⟩,Subtype.ext join_eq⟩
  exact ⟨Equiv.ofBijective f ⟨inj,surj⟩⟩

theorem card_prop {X : Type} [Finite X] (p : Prop) [Decidable p] :
    Nat.card {_x : X // p} = if p then Nat.card X else 0 := by
  by_cases h : p
  · simp only [h, ite_true]
    exact Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ => trivial))
  · simp only [h,ite_false]
    exact Nat.card_eq_zero.mpr (Or.inl ⟨fun x => x.property⟩)

theorem chart_sum {C : Finset (Finset (V N))} (h : Tree C)
    {S A B : Finset (V N)} (hA : A∈C) (hB : B∈C) (dj : Disjoint A B) (eq : A∪B=S)
    (k : Nat) (hk : k ≤ 2) :
    cnt C S k = ∑ i : Fin 3, ∑ j : Fin 3, ∑ t : Fin 3,
      if k+2*t.val=i.val+j.val then cnt C A i.val*cnt C B j.val*table i.val j.val t.val else 0 := by
  classical
  obtain ⟨e⟩ := chart_join h hA hB dj eq k hk
  unfold cnt
  rw [← Nat.card_congr e]
  simp only [Nat.card_sigma,card_prop]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro t _
  split
  · calc
      _ = ∑ _x : Charts C A i.val, ∑ _y : Charts C B j.val, table i.val j.val t.val := by
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro y _
        exact bridge_table _ _ x.property.2 y.property.2
      _ = _ := by simp [Nat.card_eq_fintype_card,Nat.mul_assoc]
  · simp_all

theorem recurrence {C : Finset (Finset (V N))} (h : Tree C)
    {S A B : Finset (V N)} (hA : A∈C) (hB : B∈C) (dj : Disjoint A B) (eq : A∪B=S) :
    cnt C S 0 = cnt C A 0*cnt C B 0+cnt C A 1*cnt C B 1+2*(cnt C A 2*cnt C B 2) ∧
    cnt C S 1 = cnt C A 0*cnt C B 1+cnt C A 1*cnt C B 0+
      2*(cnt C A 1*cnt C B 2+cnt C A 2*cnt C B 1) ∧
    cnt C S 2 = cnt C A 0*cnt C B 2+cnt C A 2*cnt C B 0+cnt C A 1*cnt C B 1+4*(cnt C A 2*cnt C B 2) := by
  have a := chart_sum h hA hB dj eq 0 (by decide)
  have b := chart_sum h hA hB dj eq 1 (by decide)
  have c := chart_sum h hA hB dj eq 2 (by decide)
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_zero,Fin.val_succ,table] at a b c
  norm_num at a b c
  exact ⟨a.trans (by ring),b.trans (by ring),c.trans (by ring)⟩

theorem count_wrong {C : Finset (Finset (V N))} (S : Finset (V N)) (k : Nat)
    (h : S.card % 2 ≠ k % 2) : cnt C S k=0 := by
  unfold cnt
  apply Nat.card_eq_zero.mpr
  refine Or.inl ⟨fun e => h ?_⟩
  have a := hole_eq_card e.property.1.1 e.property.1.2.1
  rw [e.property.2] at a
  omega

theorem count_leaf {C : Finset (Finset (V N))} (S : Finset (V N)) (h : S.card=1) :
    cnt C S 1=1 := by
  classical
  have empty : Valid C S ∅ := by
    refine ⟨by simp [Ordered],by simp [Separated],?_⟩
    intro T _ sub
    exact (Finset.card_le_card (holes_subset _ _)).trans ((Finset.card_le_card sub).trans (by omega))
  have hc : (holes S ∅).card=1 := by simpa [h] using hole_eq_card empty.1 empty.2.1
  let f : Fin 1→Charts C S 1 := fun _ => ⟨∅,empty,hc⟩
  have surj : Function.Surjective f := by
    intro x
    refine ⟨0,Subtype.ext ?_⟩
    symm
    apply Finset.card_eq_zero.mp
    have a := hole_eq_card x.property.1.1 x.property.1.2.1
    rw [x.property.2,h] at a
    omega
  exact (Nat.card_congr (Equiv.ofBijective f ⟨fun _ _ _ => Subsingleton.elim _ _,surj⟩)).symm.trans
    (by simp)

def step (v : Nat×Nat) : Nat×Nat := (v.1+2*v.2,v.1+5*v.2)
def power (k : Nat) : Nat×Nat := (step^[k]) (1,0)
def mulP (u v : Nat×Nat) : Nat×Nat :=
  (u.1*v.1+2*(u.2*v.2),u.1*v.2+u.2*v.1+4*(u.2*v.2))
def evalP (u : Nat×Nat) : Nat := u.1+2*u.2

theorem power_succ (k : Nat) : power (k+1)=step (power k) := by
  simp only [power,Function.iterate_succ_apply']

theorem power_add (k l : Nat) : power (k+l)=mulP (power k) (power l) := by
  induction l with
  | zero =>
    apply Prod.ext <;> simp [power,mulP]
  | succ l ih =>
    rw [Nat.add_succ,power_succ,power_succ,ih]
    apply Prod.ext <;> simp only [step,mulP] <;> ring

theorem power_eval_add (k l : Nat) :
    evalP (power (k+l))=evalP (power k)*evalP (power l)+6*(power k).2*(power l).2 := by
  rw [power_add]
  simp only [evalP,mulP]
  ring

theorem power_pos (k : Nat) : 0 < (power k).1 ∧ (0 < (power k).2 ↔ 0 < k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [power_succ]
    simp only [step]
    omega

theorem eval_pos (k : Nat) : 0 < evalP (power k) := by
  have := (power_pos k).1
  simp only [evalP]
  omega

theorem even_mul_bounds {a b c d k l : Nat} (hk : 0 < k) (hl : 0 < l)
    (ha : a ≤ (power k).1) (hb : b ≤ (power k).2)
    (hc : c ≤ (power l).1) (hd : d ≤ (power l).2) :
    a*c+2*(b*d) ≤ (power (k+l)).1 ∧ a*d+b*c+4*(b*d) ≤ (power (k+l)).2 ∧
    (a*c+2*(b*d)=(power (k+l)).1 ↔
      a=(power k).1 ∧ b=(power k).2 ∧ c=(power l).1 ∧ d=(power l).2) := by
  rw [power_add]
  simp only [mulP]
  have p0 := (power_pos k).1
  have p1 := (power_pos l).1
  have p2 := (power_pos k).2.mpr hk
  have p3 := (power_pos l).2.mpr hl
  have x := Nat.mul_le_mul ha hc
  have y := Nat.mul_le_mul hb hd
  have z := Nat.mul_le_mul ha hd
  have w := Nat.mul_le_mul hb hc
  refine ⟨by omega,by omega,?_⟩
  constructor
  · intro eq
    have e₁ : a*c=(power k).1*(power l).1 := by omega
    have e₂ : b*d=(power k).2*(power l).2 := by omega
    have factor (a b x y : Nat) (hx : 0 < x) (hy : 0 < y) (ha : a ≤ x) (hb : b ≤ y)
        (h : a*b=x*y) : a=x ∧ b=y := by
      constructor
      · by_contra ne
        have h' := Nat.mul_lt_mul_of_pos_right (lt_of_le_of_ne ha ne) hy
        have hh := Nat.mul_le_mul_left a hb
        omega
      · by_contra ne
        have h' := Nat.mul_lt_mul_of_pos_left (lt_of_le_of_ne hb ne) hx
        have hh := Nat.mul_le_mul_right b ha
        omega
    exact ⟨(factor _ _ _ _ p0 p1 ha hc e₁).1,(factor _ _ _ _ p2 p3 hb hd e₂).1,
      (factor _ _ _ _ p0 p1 ha hc e₁).2,(factor _ _ _ _ p2 p3 hb hd e₂).2⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    rfl

theorem tight_factors {a b x y : Nat} (hx : 0 < x) (hy : 0 < y) (ha : a ≤ x) (hb : b ≤ y) :
    a*b=x*y ↔ a=x ∧ b=y := by
  constructor
  · intro h
    constructor
    · by_contra ne
      have h' := Nat.mul_lt_mul_of_pos_right (lt_of_le_of_ne ha ne) hy
      have hh := Nat.mul_le_mul_left a hb
      omega
    · by_contra ne
      have h' := Nat.mul_lt_mul_of_pos_left (lt_of_le_of_ne hb ne) hx
      have hh := Nat.mul_le_mul_right b ha
      omega
  · rintro ⟨rfl,rfl⟩
    rfl

theorem odd_mul_bounds {x y k l : Nat} (hx : x ≤ evalP (power k)) (hy : y ≤ evalP (power l)) :
    x*y ≤ (power (k+l+1)).1 ∧ x*y ≤ (power (k+l+1)).2 ∧
    (x*y=(power (k+l+1)).1 ↔
      (k=0 ∨ l=0) ∧ x=evalP (power k) ∧ y=evalP (power l)) ∧
    (x*y=(power (k+l+1)).2 ↔
      k=0 ∧ l=0 ∧ x=evalP (power k) ∧ y=evalP (power l)) := by
  have p := Nat.mul_le_mul hx hy
  have ht := tight_factors (eval_pos k) (eval_pos l) hx hy
  have zero (a : Nat) : (power a).2=0 ↔ a=0 := by have h := (power_pos a).2; omega
  have ab : (power (k+l+1)).1=evalP (power k)*evalP (power l)+6*(power k).2*(power l).2 := by
    rw [power_succ]
    exact power_eval_add k l
  have bb : (power (k+l+1)).2=(power (k+l+1)).1+3*(power (k+l)).2 := by
    rw [power_succ]
    simp [step]
    omega
  have q : (x*y=(power (k+l+1)).1 ↔
      (k=0 ∨ l=0) ∧ x=evalP (power k) ∧ y=evalP (power l)) := by
    rw [ab]
    constructor
    · intro h
      have eq : x*y=evalP (power k)*evalP (power l) := by omega
      have m : 6*(power k).2*(power l).2=0 := by omega
      have zz : (power k).2=0 ∨ (power l).2=0 := by simpa [mul_eq_zero] using m
      exact ⟨zz.imp (zero k).mp (zero l).mp,(ht.mp eq).1,(ht.mp eq).2⟩
    · rintro ⟨h,he,hf⟩
      rw [he,hf]
      rcases h with h|h
      · simp [(zero k).mpr h]
      · simp [(zero l).mpr h]
  refine ⟨by omega,by omega,q,?_⟩
  constructor
  · intro h
    have z : (power (k+l)).2=0 := by omega
    have kk := (zero _).mp z
    exact ⟨by omega,by omega,(q.mp (by omega)).2⟩
  · rintro ⟨hk,hl,he,hf⟩
    have z := (zero (k+l)).mpr (by omega)
    have e := q.mpr ⟨Or.inl hk,he,hf⟩
    omega

theorem mixed_bounds {a b x k l : Nat} (hk : 0 < k)
    (ha : a ≤ (power k).1) (hb : b ≤ (power k).2) (hx : x ≤ evalP (power l)) :
    (a+2*b)*x ≤ evalP (power (k+l)) ∧
    ((a+2*b)*x=evalP (power (k+l)) ↔
      l=0 ∧ a=(power k).1 ∧ b=(power k).2 ∧ x=evalP (power l)) := by
  rw [power_eval_add]
  have u : a+2*b ≤ evalP (power k) := by simp only [evalP]; omega
  have h := Nat.mul_le_mul u hx
  have ht := tight_factors (eval_pos k) (eval_pos l) u hx
  refine ⟨by omega,?_⟩
  constructor
  · intro eq
    have z : 6*(power k).2*(power l).2=0 := by omega
    have q : (power l).2=0 := by simpa [mul_eq_zero,ne_of_gt ((power_pos k).2.mpr hk)] using z
    have ll : l=0 := by have := (power_pos l).2; omega
    have r := ht.mp (by omega)
    simp only [evalP] at r
    exact ⟨ll,by omega,by omega,r.2⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    norm_num [power,evalP]

def Safe (d : Nat) (C : Finset (Finset (V N))) (S : Finset (V N)) : Prop :=
  ∀ T∈C,T⊆S → T.card % 2=1 → T.card ≤ 1 ∨ S.card ≤ T.card+d

def Small (C : Finset (Finset (V N))) (S : Finset (V N)) : Prop :=
  ∀ T∈C,T⊆S → T.card % 2=1 → T.card ≤ 1

def Side (d : Nat) (C : Finset (Finset (V N))) (S : Finset (V N)) (b : Nat) : Prop :=
  ∀ T∈C,T⊆S → T.card % 2=1 → T.card ≤ 1 ∨ S.card+b ≤ T.card+d

theorem safe_split {C : Finset (Finset (V N))} (h : Tree C)
    {S A B : Finset (V N)} (hA : A∈C) (hB : B∈C) (dj : Disjoint A B) (eq : A∪B=S) (d : Nat) :
    Safe d C S ↔ Side d C A B.card ∧ Side d C B A.card := by
  subst S
  have e := Finset.card_union_of_disjoint dj
  constructor
  · intro g
    refine ⟨fun T hT sub ht => ?_,fun T hT sub ht => ?_⟩
    · simpa only [e] using g T hT (sub.trans Finset.subset_union_left) ht
    · simpa only [e,Nat.add_comm A.card] using g T hT (sub.trans Finset.subset_union_right) ht
  · rintro ⟨a,b⟩ T hT sub ht
    rcases children_cuts h hA hB hT dj rfl sub with eq|s|s
    · exact Or.inr (eq ▸ Nat.le_add_right _ _)
    · simpa only [e] using a T hT s ht
    · simpa only [e,Nat.add_comm A.card] using b T hT s ht

theorem side_big {C : Finset (Finset (V N))} {S : Finset (V N)} {d b : Nat} (hb : d < b) :
    Side d C S b ↔ Small C S := by
  constructor
  · intro g T hT sub ht
    have le := Finset.card_le_card sub
    exact (g T hT sub ht).resolve_right (by omega)
  · intro g T hT sub ht
    exact Or.inl (g T hT sub ht)

theorem side_same (C : Finset (Finset (V N))) (S : Finset (V N)) (d : Nat) :
    Side d C S d ↔ Safe 0 C S := by simp [Side,Safe]

theorem small_even {C : Finset (Finset (V N))} {S : Finset (V N)} {k : Nat} (h : S.card=2*k) :
    Small C S ↔ Safe 0 C S := by
  constructor
  · intro g T hT sub ht
    exact Or.inl (g T hT sub ht)
  · intro g T hT sub ht
    have le := Finset.card_le_card sub
    exact (g T hT sub ht).resolve_right (by omega)

theorem small_odd {C : Finset (Finset (V N))} {S : Finset (V N)} (hs : S∈C)
    {k : Nat} (h : S.card=2*k+1) : Small C S ↔ k=0 := by
  constructor
  · intro g
    have le := g S hs Finset.Subset.rfl (by omega)
    omega
  · intro g T _ sub _
    have le := Finset.card_le_card sub
    omega

theorem leaf_safe {C : Finset (Finset (V N))} {S : Finset (V N)} (h : S.card=1) (d : Nat) :
    Safe d C S := fun _ _ s _ => Or.inl ((Finset.card_le_card s).trans h.le)

def EvenResult (C : Finset (Finset (V N))) (S : Finset (V N)) (k : Nat) : Prop :=
  cnt C S 0 ≤ (power k).1 ∧ cnt C S 2 ≤ (power k).2 ∧
    (cnt C S 0=(power k).1 ↔ Safe 1 C S) ∧
    (cnt C S 0=(power k).1 ∧ cnt C S 2=(power k).2 ↔ Safe 0 C S)

def OddResult (C : Finset (Finset (V N))) (S : Finset (V N)) (k : Nat) : Prop :=
  cnt C S 1 ≤ evalP (power k) ∧ (cnt C S 1=evalP (power k) ↔ Safe 0 C S)

theorem even_even {C : Finset (Finset (V N))} (tree : Tree C)
    {S A B : Finset (V N)} (hA : A∈C) (hB : B∈C) (dj : Disjoint A B) (eq : A∪B=S)
    {k l : Nat} (ak : A.card=2*k) (bl : B.card=2*l)
    (x : EvenResult C A k) (y : EvenResult C B l) : EvenResult C S (k+l) := by
  have pa := (Finset.card_pos.mpr (tree.2.1 A hA))
  have pb := (Finset.card_pos.mpr (tree.2.1 B hB))
  have r := recurrence tree hA hB dj eq
  have ha := count_wrong (C:=C) A 1 (by omega)
  have hb := count_wrong (C:=C) B 1 (by omega)
  have e₁ : cnt C S 0=cnt C A 0*cnt C B 0+2*(cnt C A 2*cnt C B 2) := by simpa [ha,hb] using r.1
  have e₂ : cnt C S 2=cnt C A 0*cnt C B 2+cnt C A 2*cnt C B 0+4*(cnt C A 2*cnt C B 2) := by
    simpa [ha,hb] using r.2.2
  have v := even_mul_bounds (by omega : 0 < k) (by omega : 0 < l) x.1 x.2.1 y.1 y.2.1
  have s (d : Nat) (hd : d ≤ 1) : Safe d C S ↔ Safe 0 C A ∧ Safe 0 C B := by
    rw [safe_split tree hA hB dj eq,side_big (by omega : d < B.card),side_big (by omega : d < A.card),
      small_even ak,small_even bl]
  have iff0 : cnt C S 0=(power (k+l)).1 ↔ Safe 0 C A ∧ Safe 0 C B := by
    rw [e₁,v.2.2,← x.2.2.2,← y.2.2.2]
    tauto
  refine ⟨e₁ ▸ v.1,e₂ ▸ v.2.1,iff0.trans (s 1 le_rfl).symm,?_⟩
  rw [s 0 (by decide)]
  constructor
  · exact fun h => iff0.mp h.1
  · intro h
    refine ⟨iff0.mpr h,?_⟩
    obtain ⟨a₁,a₂⟩ := x.2.2.2.mpr h.1
    obtain ⟨b₁,b₂⟩ := y.2.2.2.mpr h.2
    rw [e₂,a₁,a₂,b₁,b₂,power_add]
    rfl

theorem odd_odd {C : Finset (Finset (V N))} (tree : Tree C)
    {S A B : Finset (V N)} (hA : A∈C) (hB : B∈C) (dj : Disjoint A B) (eq : A∪B=S)
    {k l : Nat} (ak : A.card=2*k+1) (bl : B.card=2*l+1)
    (x : OddResult C A k) (y : OddResult C B l) : EvenResult C S (k+l+1) := by
  have ha (i : Nat) (h : i % 2=0) := count_wrong (C:=C) A i (by omega)
  have hb (i : Nat) (h : i % 2=0) := count_wrong (C:=C) B i (by omega)
  have r := recurrence tree hA hB dj eq
  have e₁ : cnt C S 0=cnt C A 1*cnt C B 1 := by simpa [ha 0 rfl,ha 2 rfl] using r.1
  have e₂ : cnt C S 2=cnt C A 1*cnt C B 1 := by simpa [ha 0 rfl,ha 2 rfl,hb 0 rfl,hb 2 rfl] using r.2.2
  have v := odd_mul_bounds x.1 y.1
  have s0 : Safe 0 C S ↔ k=0 ∧ l=0 := by
    rw [safe_split tree hA hB dj eq,side_big (by omega : 0 < B.card),side_big (by omega : 0 < A.card),
      small_odd hA ak,small_odd hB bl]
  have s1 : Safe 1 C S ↔ (k=0 ∨ l=0) ∧ Safe 0 C A ∧ Safe 0 C B := by
    rw [safe_split tree hA hB dj eq]
    by_cases hk : k=0 <;> by_cases hl : l=0
    · have a : A.card=1 := by omega
      have b : B.card=1 := by omega
      rw [a,b,side_same,side_same]
      simp [hk,hl]
    · have a : A.card=1 := by omega
      rw [a,side_same,side_big (by omega : 1 < B.card),small_odd hA ak]
      simp [hk,leaf_safe a]
    · have b : B.card=1 := by omega
      rw [b,side_same,side_big (by omega : 1 < A.card),small_odd hB bl]
      simp [hl,leaf_safe b]
    · rw [side_big (by omega : 1 < B.card),side_big (by omega : 1 < A.card),small_odd hA ak,small_odd hB bl]
      simp [hk,hl]
  refine ⟨e₁ ▸ v.1,e₂ ▸ v.2.1,?_,?_⟩
  · rw [e₁,v.2.2.1,x.2,y.2,s1]
  · rw [s0,e₁,e₂,v.2.2.1,v.2.2.2,x.2,y.2]
    constructor
    · tauto
    · rintro ⟨hk,hl⟩
      have a := leaf_safe (C:=C) (S:=A) (by omega) 0
      have b := leaf_safe (C:=C) (S:=B) (by omega) 0
      exact ⟨⟨Or.inl hk,a,b⟩,hk,hl,a,b⟩

theorem even_odd {C : Finset (Finset (V N))} (tree : Tree C)
    {S A B : Finset (V N)} (hA : A∈C) (hB : B∈C) (dj : Disjoint A B) (eq : A∪B=S)
    {k l : Nat} (ak : A.card=2*k) (bl : B.card=2*l+1)
    (x : EvenResult C A k) (y : OddResult C B l) : OddResult C S (k+l) := by
  have pa := (Finset.card_pos.mpr (tree.2.1 A hA))
  have r := recurrence tree hA hB dj eq
  have ha := count_wrong (C:=C) A 1 (by omega)
  have e : cnt C S 1=(cnt C A 0+2*cnt C A 2)*cnt C B 1 := by
    rw [r.2.1,ha]
    ring
  have v := mixed_bounds (by omega : 0 < k) x.1 x.2.1 y.1
  have s : Safe 0 C S ↔ Safe 0 C A ∧ l=0 := by
    rw [safe_split tree hA hB dj eq,side_big (by omega : 0 < B.card),side_big pa,
      small_even ak,small_odd hB bl]
  refine ⟨e ▸ v.1,?_⟩
  rw [e,v.2,s]
  constructor
  · rintro ⟨hl,ha,hb,_⟩
    exact ⟨x.2.2.2.mp ⟨ha,hb⟩,hl⟩
  · rintro ⟨a,hl⟩
    obtain ⟨ha,hb⟩ := x.2.2.2.mpr a
    exact ⟨hl,ha,hb,y.2.mpr (leaf_safe (by omega : B.card=1) 0)⟩

theorem profile {C : Finset (Finset (V N))} (tree : Tree C) :
    ∀ t, ∀ S∈C, S.card=t →
      (∀ k,t=2*k → EvenResult C S k) ∧ (∀ k,t=2*k+1 → OddResult C S k) := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro S hS st
    have pos := Finset.card_pos.mpr (tree.2.1 S hS)
    by_cases lt : 1 < S.card
    · obtain ⟨A,hA,B,hB,dj,eq⟩ := tree.2.2.2 S hS lt
      have ca := (congrArg Finset.card eq.symm).trans (Finset.card_union_of_disjoint dj)
      have pa := Finset.card_pos.mpr (tree.2.1 A hA)
      have pb := Finset.card_pos.mpr (tree.2.1 B hB)
      obtain ⟨ae,ao⟩ := ih A.card (by omega) A hA rfl
      obtain ⟨be,bo⟩ := ih B.card (by omega) B hB rfl
      let a := A.card/2
      let b := B.card/2
      have ha : A.card=2*a ∨ A.card=2*a+1 := by dsimp [a]; omega
      have hb : B.card=2*b ∨ B.card=2*b+1 := by dsimp [b]; omega
      rcases ha with ha|ha <;> rcases hb with hb|hb
      · constructor
        · intro k hk
          have e : k=a+b := by omega
          subst k
          exact even_even tree hA hB dj eq ha hb (ae _ ha) (be _ hb)
        · intro k hk
          omega
      · constructor
        · intro k hk
          omega
        · intro k hk
          have e : k=a+b := by omega
          subst k
          exact even_odd tree hA hB dj eq ha hb (ae _ ha) (bo _ hb)
      · constructor
        · intro k hk
          omega
        · intro k hk
          have e : k=b+a := by omega
          subst k
          exact even_odd tree hB hA dj.symm (Finset.union_comm B A ▸ eq) hb ha (be _ hb) (ao _ ha)
      · constructor
        · intro k hk
          have e : k=a+b+1 := by omega
          subst k
          exact odd_odd tree hA hB dj eq ha hb (ao _ ha) (bo _ hb)
        · intro k hk
          omega
    · have e : S.card=1 := by omega
      constructor
      · intro k hk
        omega
      · intro k hk
        have z : k=0 := by omega
        subst k
        have v : cnt C S 1=evalP (power 0) := count_leaf S e
        exact ⟨v.le,⟨fun _ => leaf_safe e _,fun _ => v⟩⟩

def Fits (C : Finset (Finset (V N))) (p : Equiv.Perm (V N)) : Prop :=
  (∀ i,p (p i)=i ∧ p i ≠ i) ∧
    ∀ S∈C, (@Finset.filter _ (fun i => p i∉S) (fun i => Classical.propDecidable (p i∉S)) S).card ≤ 2

noncomputable def graph (p : Equiv.Perm (V N)) : Finset (Ed N) :=
  Finset.univ.filter (fun e => e.1 < e.2 ∧ p e.1=e.2)

theorem graph_mem {p : Equiv.Perm (V N)} {e : Ed N} :
    e∈graph p ↔ e.1 < e.2 ∧ p e.1=e.2 := by simp [graph]

theorem graph_step {p : Equiv.Perm (V N)} (hp : Function.Involutive p)
    {e : Ed N} (he : e∈graph p) {z : V N} (hz : z∈ends e) : p z∈ends e := by
  have eq := (graph_mem.mp he).2
  simp only [ends,Finset.mem_insert,Finset.mem_singleton] at hz ⊢
  rcases hz with rfl|rfl
  · exact Or.inr eq
  · exact Or.inl (eq ▸ hp e.1)

theorem graph_edge (p : Equiv.Perm (V N)) (hp : Function.Involutive p)
    (z : V N) (hz : p z ≠ z) : canonical (z,p z)∈graph p := by
  rcases lt_or_gt_of_ne hz.symm with h|h
  · exact graph_mem.mpr (by simpa [canonical,min_eq_left h.le,max_eq_right h.le] using And.intro h (show p z=p z from rfl))
  · exact graph_mem.mpr (by simpa [canonical,min_eq_right h.le,max_eq_left h.le] using And.intro h (hp z))

theorem graph_cut (p : Equiv.Perm (V N)) (hp : ∀ i,p (p i)=i ∧ p i ≠ i) (S : Finset (V N)) :
    holes S (graph p) =
      @Finset.filter _ (fun i => p i∉S) (fun i => Classical.propDecidable (p i∉S)) S := by
  ext x
  simp only [mem_holes,Finset.mem_filter]
  refine and_congr_right (fun hx => ?_)
  constructor
  · intro h hh
    have ed := graph_edge p (fun v => (hp v).1) x (hp x).2
    apply h
    refine ⟨canonical (x,p x),mem_inside.mpr ⟨ed,?_⟩,?_⟩
    · rw [ends_canon]
      exact ends_subset.mpr ⟨hx,hh⟩
    · rw [ends_canon]
      simp [ends]
  · rintro h ⟨e,he,hm⟩
    exact h ((mem_inside.mp he).2 (graph_step (fun v => (hp v).1) (mem_inside.mp he).1 hm))

theorem graph_sep {p : Equiv.Perm (V N)} (hp : Function.Involutive p) : Separated (graph p) := by
  intro e he f hf h
  apply Finset.disjoint_left.mpr
  intro v ve vf
  have a := graph_mem.mp he
  have b := graph_mem.mp hf
  simp only [ends,Finset.mem_insert,Finset.mem_singleton] at ve vf
  have a' : p e.2=e.1 := a.2 ▸ hp e.1
  have b' : p f.2=f.1 := b.2 ▸ hp f.1
  rcases ve with ve|ve <;> rcases vf with vf|vf
  · have t := ve.symm.trans vf
    exact h (Prod.ext t (a.2.symm.trans ((congrArg p t).trans b.2)))
  · have t := ve.symm.trans vf
    have s := a.2.symm.trans ((congrArg p t).trans b')
    exact (lt_asymm (s ▸ t ▸ a.1)) b.1
  · have t := ve.symm.trans vf
    have s := a'.symm.trans ((congrArg p t).trans b.2)
    exact (lt_asymm (t ▸ s ▸ a.1)) b.1
  · have t := ve.symm.trans vf
    exact h (Prod.ext (a'.symm.trans ((congrArg p t).trans b')) t)

theorem charts_perm (C : Finset (Finset (V N))) :
    Nonempty ({p : Equiv.Perm (V N) // Fits C p} ≃ Charts C (Finset.univ : Finset (V N)) 0) := by
  classical
  let f : {p : Equiv.Perm (V N) // Fits C p} → Charts C Finset.univ 0 := fun p =>
    ⟨graph p.val,⟨fun e he => ⟨(graph_mem.mp he).1,Finset.subset_univ _⟩,
      graph_sep (fun i => (p.property.1 i).1),fun S hS _ => by
        rw [graph_cut _ p.property.1]
        exact p.property.2 S hS⟩,by simp [graph_cut _ p.property.1]⟩
  have inj : Function.Injective f := by
    intro p q eq
    have eg : graph p.val=graph q.val := congrArg Subtype.val eq
    apply Subtype.ext
    apply Equiv.ext
    intro z
    have he := graph_edge p.val (fun i => (p.property.1 i).1) z (p.property.1 z).2
    rw [eg] at he
    have h := graph_mem.mp he
    change p.val z=q.val z
    rcases lt_or_gt_of_ne (p.property.1 z).2.symm with hh|hh
    · exact (by simpa [canonical,min_eq_left hh.le,max_eq_right hh.le] using h.2.symm)
    · have t : q.val (p.val z)=z := by simpa [canonical,min_eq_right hh.le,max_eq_left hh.le] using h.2
      exact q.val.injective (t.trans ((q.property.1 z).1).symm)
  have surj : Function.Surjective f := by
    intro F
    have cover (i : V N) : ∃ e∈F.val,i∈ends e := by
      by_contra h
      have h' : i∈holes Finset.univ F.val := by
        rw [mem_holes,inside_self F.property.1.1]
        exact ⟨Finset.mem_univ _,h⟩
      rw [Finset.card_eq_zero.mp F.property.2] at h'
      exact Finset.notMem_empty i h'
    let e (i : V N) := Classical.choose (cover i)
    have ea (i : V N) : e i∈F.val := (Classical.choose_spec (cover i)).1
    have eb (i : V N) : i∈ends (e i) := (Classical.choose_spec (cover i)).2
    have uniq (i : V N) (j : Ed N) (hj : j∈F.val) (hi : i∈ends j) : e i=j := by
      by_contra ne
      exact Finset.disjoint_left.mp (F.property.1.2.1 (ea i) hj ne) (eb i) hi
    let p (i : V N) : V N := if (e i).1=i then (e i).2 else (e i).1
    have on1 (j : Ed N) (hj : j∈F.val) : p j.1=j.2 := by
      have q := uniq j.1 j hj (by simp [ends])
      simp [p,q]
    have on2 (j : Ed N) (hj : j∈F.val) : p j.2=j.1 := by
      have q := uniq j.2 j hj (by simp [ends])
      simp [p,q,(F.property.1.1 j hj).1.ne]
    have inv : ∀ i,p (p i)=i ∧ p i ≠ i := by
      intro i
      have h := eb i
      simp only [ends,Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with a|a
      · have pp : p i=(e i).2 := (congrArg p a).trans (on1 _ (ea i))
        rw [pp,on2 _ (ea i)]
        exact ⟨a.symm,fun h => (F.property.1.1 _ (ea i)).1.ne (a.symm.trans h.symm)⟩
      · have pp : p i=(e i).1 := (congrArg p a).trans (on2 _ (ea i))
        rw [pp,on1 _ (ea i)]
        exact ⟨a.symm,fun h => (F.property.1.1 _ (ea i)).1.ne (h.trans a)⟩
    let s : Equiv.Perm (V N) := Function.Involutive.toPerm p (fun i => (inv i).1)
    have same : graph s=F.val := by
      ext j
      constructor
      · intro hj
        obtain ⟨hlt,he⟩ := graph_mem.mp hj
        change p j.1=j.2 at he
        have h := eb j.1
        have dr := (F.property.1.1 _ (ea j.1)).1
        simp only [ends,Finset.mem_insert,Finset.mem_singleton] at h
        rcases h with a|a
        · have b : p j.1=(e j.1).2 := (congrArg p a).trans (on1 _ (ea j.1))
          exact (Prod.ext a (he.symm.trans b)) ▸ ea j.1
        · have b : p j.1=(e j.1).1 := (congrArg p a).trans (on2 _ (ea j.1))
          have eq : j.2=(e j.1).1 := he.symm.trans b
          exact (lt_asymm (eq ▸ a ▸ hlt) dr).elim
      · intro hj
        exact graph_mem.mpr ⟨(F.property.1.1 _ hj).1,on1 _ hj⟩
    have ok : Fits C s := by
      refine ⟨inv,fun S hS => ?_⟩
      rw [← graph_cut s inv,same]
      exact F.property.1.2.2 S hS (Finset.subset_univ _)
    exact ⟨⟨s,ok⟩,Subtype.ext same⟩
  exact ⟨Equiv.ofBijective f ⟨inj,surj⟩⟩

theorem count_eq (C : Finset (Finset (V N))) :
    (@Finset.filter _ (Fits C) (fun p => Classical.propDecidable (Fits C p)) Finset.univ).card =
      cnt C Finset.univ 0 := by
  obtain ⟨e⟩ := charts_perm C
  let F := @Finset.filter _ (Fits C) (fun p => Classical.propDecidable (Fits C p)) Finset.univ
  have h (p : Equiv.Perm (V N)) : p∈F ↔ Fits C p := by simp [F]
  exact (Nat.card_eq_fintype_card.trans (Fintype.card_coe F)).symm.trans
    (Nat.card_congr ((Equiv.subtypeEquivRight h).trans e))

def prefixSet (n j : Nat) : Finset (V (2*n)) :=
  Finset.univ.filter (fun i => i.val < 2*j)

def pairSet {n : Nat} (j : Fin n) : Finset (V (2*n)) :=
  {⟨2*j.val,by have := j.isLt; omega⟩,⟨2*j.val+1,by have := j.isLt; omega⟩}

theorem mem_prefix {n j : Nat} {x : V (2*n)} : x∈prefixSet n j ↔ x.val < 2*j := by
  simp [prefixSet]

theorem mem_pair {n : Nat} {j : Fin n} {x : V (2*n)} : x∈pairSet j ↔ 2*j.val ≤ x.val ∧ x.val < 2*j.val+2 := by
  simp only [pairSet,Finset.mem_insert,Finset.mem_singleton,Fin.ext_iff]
  omega

theorem card_prefix {n j : Nat} (hj : j ≤ n) : (prefixSet n j).card=2*j := by
  rw [prefixSet,Fin.card_filter_val_lt,min_eq_right (by omega)]

theorem card_pair {n : Nat} (j : Fin n) : (pairSet j).card=2 := by
  simp [pairSet,Fin.ext_iff]

noncomputable def exampleTree (n : Nat) : Finset (Finset (V (2*n))) :=
  ((Finset.univ : Finset (V (2*n))).image (fun x => {x})) ∪
    (Finset.univ.image pairSet) ∪
    (((Finset.univ : Finset (Fin (n+1))).erase 0).image (fun j => prefixSet n j.val))

theorem example_mem {n : Nat} {S : Finset (V (2*n))} :
    S∈exampleTree n ↔ (∃ x,S={x}) ∨ (∃ j : Fin n,S=pairSet j) ∨
      (∃ j,0 < j ∧ j ≤ n ∧ S=prefixSet n j) := by
  unfold exampleTree
  simp only [Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_erase]
  constructor
  · rintro ((⟨x,rfl⟩|⟨j,rfl⟩)|⟨j,hj,eq⟩)
    · exact Or.inl ⟨x,rfl⟩
    · exact Or.inr (Or.inl ⟨j,rfl⟩)
    · have lt := j.isLt
      have ne : j.val ≠ 0 := fun h => hj.1 (Fin.ext h)
      exact Or.inr (Or.inr ⟨j.val,by omega,by omega,eq.symm⟩)
  · rintro (⟨x,rfl⟩|⟨j,rfl⟩|⟨j,jp,jn,rfl⟩)
    · exact Or.inl (Or.inl ⟨x,rfl⟩)
    · exact Or.inl (Or.inr ⟨j,rfl⟩)
    · let a : Fin (n+1) := ⟨j,by omega⟩
      have ne : a ≠ 0 := by
        intro e
        exact (Nat.ne_of_gt jp) (congrArg (fun k : Fin (n+1) => k.val) e)
      exact Or.inr ⟨a,⟨ne,trivial⟩,rfl⟩

theorem singleton_lam {α : Type*} [DecidableEq α] (x : α) (S : Finset α) :
    Disjoint {x} S ∨ ({x} : Finset α)⊆S := by
  by_cases h : x∈S
  · exact Or.inr (Finset.singleton_subset_iff.mpr h)
  · exact Or.inl (Finset.disjoint_singleton_left.mpr h)

theorem pair_prefix_lam {n : Nat} (j : Fin n) (k : Nat) :
    Disjoint (pairSet j) (prefixSet n k) ∨ pairSet j⊆prefixSet n k := by
  by_cases h : j.val < k
  · right
    intro v hv
    have a := mem_pair.mp hv
    exact mem_prefix.mpr (by omega)
  · left
    apply Finset.disjoint_left.mpr
    intro _ ha hb
    have a := mem_pair.mp ha
    have b := mem_prefix.mp hb
    omega

theorem pairs_lam {n : Nat} (j k : Fin n) :
    Disjoint (pairSet j) (pairSet k) ∨ pairSet j⊆pairSet k := by
  by_cases h : j=k
  · subst k
    exact Or.inr Finset.Subset.rfl
  · left
    apply Finset.disjoint_left.mpr
    intro _ a b
    have aa := mem_pair.mp a
    have bb := mem_pair.mp b
    have ne : j.val ≠ k.val := fun he => h (Fin.ext he)
    omega

theorem example_valid {n : Nat} (hn : 0 < n) : Tree (exampleTree n) := by
  refine ⟨?_,?_,?_,?_⟩
  · exact example_mem.mpr (Or.inr (Or.inr ⟨n,hn,le_rfl,by
      ext x
      exact ⟨fun _ => mem_prefix.mpr x.isLt,fun _ => Finset.mem_univ x⟩⟩))
  · intro S hS
    rcases example_mem.mp hS with ⟨x,rfl⟩|⟨j,rfl⟩|⟨j,jp,jn,rfl⟩
    · exact ⟨x,Finset.mem_singleton_self _⟩
    · apply Finset.card_pos.mp
      simp [card_pair]
    · apply Finset.card_pos.mp
      rw [card_prefix jn]
      omega
  · intro S hS T hT
    have s := example_mem.mp hS
    have t := example_mem.mp hT
    rcases s with ⟨x,rfl⟩|s
    · exact (singleton_lam x T).imp id Or.inl
    rcases t with ⟨x,rfl⟩|t
    · exact (singleton_lam x S).imp (fun d => d.symm) Or.inr
    rcases s with ⟨j,rfl⟩|⟨j,_,_,rfl⟩ <;> rcases t with ⟨k,rfl⟩|⟨k,_,_,rfl⟩
    · exact (pairs_lam j k).imp id Or.inl
    · exact (pair_prefix_lam j k).imp id Or.inl
    · exact (pair_prefix_lam k j).imp (fun d => d.symm) Or.inr
    · right
      rcases le_total j k with a|a
      · exact Or.inl (fun _ hx => mem_prefix.mpr (by have e := mem_prefix.mp hx; omega))
      · exact Or.inr (fun _ hx => mem_prefix.mpr (by have e := mem_prefix.mp hx; omega))
  · have splitPair (j : Fin n) : ∃ A∈exampleTree n, ∃ B∈exampleTree n, Disjoint A B ∧ A∪B=pairSet j := by
      let x : V (2*n) := ⟨2*j.val,by have := j.isLt; omega⟩
      let y : V (2*n) := ⟨2*j.val+1,by have := j.isLt; omega⟩
      have ne : x ≠ y := by intro e; have he := congrArg Fin.val e; dsimp [x,y] at he; omega
      exact ⟨{x},example_mem.mpr (Or.inl ⟨x,rfl⟩),{y},example_mem.mpr (Or.inl ⟨y,rfl⟩),
        by simpa only [Finset.disjoint_singleton_left,Finset.mem_singleton] using ne,by simp [pairSet,x,y]⟩
    intro S hS lt
    rcases example_mem.mp hS with ⟨x,rfl⟩|⟨j,rfl⟩|⟨j,jp,jn,rfl⟩
    · simp at lt
    · exact splitPair j
    · let k : Fin n := ⟨j-1,by omega⟩
      by_cases e : j=1
      · have eq : prefixSet n j=pairSet k := by
          ext v
          rw [mem_prefix,mem_pair]
          dsimp [k]
          omega
        rw [eq]
        exact splitPair k
      · have b : 0 < j-1 := by omega
        refine ⟨prefixSet n (j-1),example_mem.mpr (Or.inr (Or.inr ⟨j-1,b,by omega,rfl⟩)),
          pairSet k,example_mem.mpr (Or.inr (Or.inl ⟨k,rfl⟩)),?_,?_⟩
        · apply Finset.disjoint_left.mpr
          intro v va vb
          have a := mem_prefix.mp va
          have b := mem_pair.mp vb
          dsimp [k] at b
          omega
        · ext v
          rw [Finset.mem_union,mem_prefix,mem_prefix,mem_pair]
          dsimp [k]
          omega

theorem example_safe {n : Nat} : Safe 1 (exampleTree n) Finset.univ := by
  intro S hS _ hOdd
  left
  rcases example_mem.mp hS with ⟨x,rfl⟩|⟨j,rfl⟩|⟨j,_,jn,rfl⟩
  · simp
  · rw [card_pair] at hOdd
    omega
  · rw [card_prefix jn] at hOdd
    omega

theorem safe_record (n : Nat) (C : Finset (Finset (V (2*n)))) :
    Safe 1 C Finset.univ ↔ ∀ S∈C,1 < S.card → 1 < 2*n-S.card → Even S.card := by
  have hU : (Finset.univ : Finset (V (2*n))).card=2*n := by simp
  constructor
  · intro h S hS a b
    rw [even_iff_two_dvd]
    by_contra hn
    have od : S.card % 2=1 := by omega
    have bad := h S hS (Finset.subset_univ _) od
    omega
  · intro h S hS _ od
    by_contra! b
    have e := h S hS (by omega) (by omega)
    rw [even_iff_two_dvd] at e
    omega

noncomputable def unionClassical {A : Type} (s t : Finset A) : Finset A :=
  letI : DecidableEq A := fun x y => Classical.propDecidable (x=y)
  s∪t

theorem union_eq {A : Type} [DecidableEq A] (s t : Finset A) : unionClassical s t=s∪t := by
  have e : (fun x y : A => Classical.propDecidable (x=y)) = (inferInstance : DecidableEq A) := by
    funext x y
    exact Subsingleton.elim _ _
  exact congrArg (fun d : DecidableEq A => letI : DecidableEq A := d; s∪t) e

def RecordedTree (C : Finset (Finset (V N))) : Prop :=
  Finset.univ∈C ∧ (∀ S∈C,S.Nonempty) ∧
    (∀ S∈C,∀ T∈C,Disjoint S T ∨ S⊆T ∨ T⊆S) ∧
    ∀ S∈C,1 < S.card → ∃ A∈C,∃ B∈C,Disjoint A B ∧ unionClassical A B=S

theorem tree_record (C : Finset (Finset (V N))) : RecordedTree C ↔ Tree C := by
  simp only [RecordedTree,Tree,union_eq]

theorem limits (n : Nat) (C : Finset (Finset (V (2*n)))) (h : Tree C) :
    cnt C Finset.univ 0 ≤ (power n).1 ∧
    (cnt C Finset.univ 0=(power n).1 ↔ ∀ S∈C,1 < S.card → 1 < 2*n-S.card → Even S.card) := by
  have r := (profile h (2*n) Finset.univ h.1 (by simp)).1 n rfl
  exact ⟨r.1,r.2.2.1.trans (safe_record n C)⟩

noncomputable def RecordedCount (C : Finset (Finset (V N))) : Nat :=
  (@Finset.filter _ (Fits C) (fun p => Classical.propDecidable (Fits C p)) Finset.univ).card

theorem answer (n : Nat) (hn : 0 < n) :
    (∃ C : Finset (Finset (V (2*n))), RecordedTree C ∧ RecordedCount C=(power n).1) ∧
    ∀ C : Finset (Finset (V (2*n))), RecordedTree C → RecordedCount C ≤ (power n).1 ∧
      (RecordedCount C=(power n).1 ↔ ∀ S∈C,1 < S.card → 1 < 2*n-S.card → Even S.card) := by
  have ce (C : Finset (Finset (V (2*n)))) : RecordedCount C=cnt C Finset.univ 0 := count_eq C
  constructor
  · let C := exampleTree n
    have h : Tree C := example_valid hn
    have r := (profile h (2*n) Finset.univ h.1 (by simp)).1 n rfl
    exact ⟨C,(tree_record C).mpr h,(ce C).trans (r.2.2.1.mpr example_safe)⟩
  · intro C h
    rw [ce C]
    exact limits n C ((tree_record C).mp h)


def Perfect (p : Equiv.Perm (V N)) : Prop := ∀ i,p (p i)=i ∧ p i ≠ i
abbrev Pairing (N : Nat) := {p : Equiv.Perm (V N) // Perfect p}

abbrev Bits (N : Nat) := V N → Bool
def adjusted (g x : Bits N) : Bits N := fun i => Bool.xor (x i) (g i)
def Accepts (g : Bits N) (p : Equiv.Perm (V N)) (x : Bits N) : Prop :=
  ∃ f : Bool→Bool,f false ≠ f true ∧
    ∀ i,Bool.xor (x i) (f (g i)) ≠ Bool.xor (x (p i)) (f (g (p i)))

theorem bool_flip :
    ∀ (f : Bool→Bool), f false ≠ f true →
      ∀ a b c d : Bool, (Bool.xor a (f b) ≠ Bool.xor c (f d)) ↔
        Bool.xor a b ≠ Bool.xor c d := by decide +kernel

theorem accept_eq (g : Bits N) (p : Equiv.Perm (V N)) (x : Bits N) :
    Accepts g p x ↔ ∀ i, adjusted g x i ≠ adjusted g x (p i) := by
  constructor
  · rintro ⟨f,hf,h⟩ i
    exact (bool_flip f hf _ _ _ _).mp (h i)
  · exact fun h => ⟨id,by decide,h⟩

theorem xor_twice (a b : Bool) : Bool.xor (Bool.xor a b) b=a := by cases a <;> cases b <;> rfl

noncomputable def cut (p : Equiv.Perm (V N)) (S : Finset (V N)) : Finset (V N) :=
  @Finset.filter _ (fun i => p i∉S) (fun i => Classical.propDecidable (p i∉S)) S

theorem mem_cut {p : Equiv.Perm (V N)} {S : Finset (V N)} {i : V N} :
    i∈cut p S ↔ i∈S ∧ p i∉S := by simp [cut]

noncomputable def paste (S : Finset (V N)) (x y : Bits N) : Bits N :=
  fun i => @ite Bool (i∈S) (Classical.propDecidable _) (x i) (y i)

noncomputable def row (g : Bits N) (p : Equiv.Perm (V N)) (S : Finset (V N)) (x y : Bits N) : Bool :=
  @decide (Accepts g p (paste S x y)) (Classical.propDecidable _)

noncomputable def width (g : Bits N) (p : Equiv.Perm (V N)) (S : Finset (V N)) : Nat :=
  (Set.range (row g p S)).ncard

theorem row_live {g : Bits N} {p : Equiv.Perm (V N)} {S : Finset (V N)} {x y : Bits N} :
    row g p S x y=true ↔ ∀ i, adjusted g (paste S x y) i ≠ adjusted g (paste S x y) (p i) := by
  unfold row
  rw [decide_eq_true_eq,accept_eq]

def LeftGood (g : Bits N) (p : Equiv.Perm (V N)) (S : Finset (V N)) (x : Bits N) : Prop :=
  ∀ i∈S,p i∈S → adjusted g x i ≠ adjusted g x (p i)

theorem row_dead {g : Bits N} {p : Equiv.Perm (V N)} {S : Finset (V N)} {x : Bits N}
    (h : ¬LeftGood g p S x) : row g p S x=(fun _ => false) := by
  funext y
  apply Bool.eq_false_iff.mpr
  intro hx
  apply h
  intro i hi hp
  simpa [paste,adjusted,hi,hp] using row_live.mp hx i

theorem row_agree {g : Bits N} {p : Equiv.Perm (V N)} (hp : Perfect p)
    {S : Finset (V N)} {x x' : Bits N}
    (hx : LeftGood g p S x) (hx' : LeftGood g p S x')
    (ag : ∀ i∈cut p S, adjusted g x i=adjusted g x' i) :
    row g p S x=row g p S x' := by
  have one {u v : Bits N} (hv : LeftGood g p S v)
      (h : ∀ i∈cut p S, adjusted g u i=adjusted g v i) (y : Bits N)
      (ok : row g p S u y=true) : row g p S v y=true := by
    apply row_live.mpr
    intro i
    have he := row_live.mp ok i
    by_cases a : i∈S <;> by_cases b : p i∈S
    · simpa [paste,adjusted,a,b] using hv i a b
    · have eq := h i (mem_cut.mpr ⟨a,b⟩)
      have h0 : adjusted g u i ≠ adjusted g y (p i) := by simpa [paste,adjusted,a,b] using he
      rw [eq] at h0
      simpa [paste,adjusted,a,b] using h0
    · have eq := h (p i) (mem_cut.mpr ⟨b,by simpa only [(hp i).1] using a⟩)
      have h0 : adjusted g y i ≠ adjusted g u (p i) := by simpa [paste,adjusted,a,b] using he
      rw [eq] at h0
      simpa [paste,adjusted,a,b] using h0
    · simpa [paste,adjusted,a,b] using he
  funext y
  exact Bool.eq_iff_iff.mpr ⟨one hx' ag y,one hx (fun i hi => (ag i hi).symm) y⟩

noncomputable def filling (p : Equiv.Perm (V N)) (S : Finset (V N))
    (a : ↥(cut p S)→Bool) (i : V N) : Bool :=
  if hi : i∈cut p S then a ⟨i,hi⟩
  else if hj : p i∈cut p S then !(a ⟨p i,hj⟩)
  else decide (i < p i)

theorem filling_good {p : Equiv.Perm (V N)} (hp : Perfect p) (S : Finset (V N))
    (a : ↥(cut p S)→Bool) (i : V N) : filling p S a i ≠ filling p S a (p i) := by
  by_cases hi : i∈cut p S
  · have hni : p i∉cut p S := fun h => (mem_cut.mp hi).2 (mem_cut.mp h).1
    simp [filling,hi,hni,(hp i).1]
  · by_cases hj : p i∈cut p S
    · simp [filling,hi,hj]
    · rcases lt_or_gt_of_ne (hp i).2.symm with lt|lt
      · simp [filling,hi,hj,(hp i).1,lt,not_lt_of_ge lt.le]
      · simp [filling,hi,hj,(hp i).1,lt,not_lt_of_ge lt.le]

noncomputable def input (g : Bits N) (p : Equiv.Perm (V N)) (S : Finset (V N))
    (a : ↥(cut p S)→Bool) : Bits N := adjusted g (filling p S a)

theorem adjusted_input (g : Bits N) (p : Equiv.Perm (V N)) (S : Finset (V N))
    (a : ↥(cut p S)→Bool) (i : V N) : adjusted g (input g p S a) i=filling p S a i :=
  xor_twice _ _

theorem width_bounds (g : Bits N) {p : Equiv.Perm (V N)} (hp : Perfect p) (S : Finset (V N)) :
    2^(cut p S).card ≤ width g p S ∧ width g p S ≤ 2^(cut p S).card+1 := by
  classical
  let U := ↥(cut p S)→Bool
  let F : U → (Bits N→Bool) := fun a => row g p S (input g p S a)
  have cardU : Nat.card U=2^(cut p S).card := by
    rw [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_coe,Fintype.card_bool]
  have good (a : U) (i : V N) : adjusted g (input g p S a) i ≠ adjusted g (input g p S a) (p i) := by
    simp only [adjusted_input]
    exact filling_good hp S a i
  have inj : Function.Injective F := by
    intro a b eq
    funext i
    have atB : (F b) (input g p S a)=true := by
      rw [← eq]
      apply row_live.mpr
      intro v
      by_cases h : v∈S <;> by_cases j : p v∈S <;> simpa [F,paste,adjusted,h,j] using good a v
    have iS := (mem_cut.mp i.property).1
    have jS := (mem_cut.mp i.property).2
    have d : adjusted g (input g p S b) i.val ≠ adjusted g (input g p S a) (p i.val) := by
      simpa [F,paste,adjusted,iS,jS] using row_live.mp atB i.val
    have e : adjusted g (input g p S a) i.val=adjusted g (input g p S b) i.val := by
      have h := good a i.val
      generalize adjusted g (input g p S a) i.val = r at *
      generalize adjusted g (input g p S b) i.val = s at *
      generalize adjusted g (input g p S a) (p i.val) = t at *
      cases r <;> cases s <;> cases t <;> simp_all
    simpa [adjusted_input,filling,i.property] using e
  constructor
  · rw [← cardU,← Set.ncard_range_of_injective inj]
    exact Set.ncard_le_ncard (fun _ ⟨a,h⟩ => ⟨input g p S a,h⟩)
  · have sub : Set.range (row g p S) ⊆ insert (fun _ => false) (Set.range F) := by
      rintro _ ⟨x,rfl⟩
      by_cases h : LeftGood g p S x
      · right
        let a : U := fun i => adjusted g x i.val
        refine ⟨a,?_⟩
        apply row_agree hp (fun i _ _ => good a i) h
        intro i iB
        simp [adjusted_input,filling,iB,a]
      · left
        exact row_dead h
    have b := Set.ncard_insert_le (fun _ : Bits N => false) (Set.range F)
    rw [Set.ncard_range_of_injective inj,cardU] at b
    exact (Set.ncard_le_ncard sub).trans b

theorem width_fit (g : Bits N) {p : Equiv.Perm (V N)} (hp : Perfect p) (S : Finset (V N)) :
    width g p S ≤ 5 ↔ (cut p S).card ≤ 2 := by
  have h := width_bounds g hp S
  constructor
  · intro le
    by_contra! bad
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2) bad
    norm_num at hh
    omega
  · intro le
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2) le
    norm_num at hh
    omega

noncomputable def initial (pos : Equiv.Perm (V N)) (t : Nat) : Finset (V N) :=
  @Finset.filter _ (fun i => (pos i).val < t) (fun _i => Classical.propDecidable _) Finset.univ

theorem mem_pre {pos : Equiv.Perm (V N)} {t : Nat} {i : V N} :
    i∈initial pos t ↔ (pos i).val < t := by simp [initial]

def OrderCuts (C : Finset (Finset (V N))) : Prop :=
  ∃ pos : Equiv.Perm (V N), ∀ S, S∈C ↔ ∃ t : Nat,S=initial pos t

noncomputable def order (pos : Equiv.Perm (V N)) : Finset (Finset (V N)) :=
  (Finset.range (N+1)).image (initial pos)

theorem order_cuts (pos : Equiv.Perm (V N)) : OrderCuts (order pos) := by
  refine ⟨pos,fun S => ⟨?_,?_⟩⟩
  · intro h
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp h
    exact ⟨t,rfl⟩
  · rintro ⟨t,rfl⟩
    have eq : initial pos (min N t)=initial pos t := by
      ext i
      rw [mem_pre,mem_pre]
      have h := (pos i).isLt
      omega
    exact Finset.mem_image.mpr ⟨min N t,Finset.mem_range.mpr (by omega),eq⟩

theorem pre_card (pos : Equiv.Perm (V N)) (t : Nat) :
    (initial pos t).card=min N t := by
  classical
  rw [← Fin.card_filter_val_lt (n:=N) (m:=t)]
  apply Finset.card_equiv pos
  intro i
  simp [mem_pre]

theorem pre_univ (pos : Equiv.Perm (V N)) : initial pos N=Finset.univ := by
  ext i
  simp [mem_pre]

noncomputable def comb (pos : Equiv.Perm (V N)) : Finset (Finset (V N)) :=
  (((Finset.range (N+1)).erase 0).image (initial pos)) ∪
    (Finset.univ.image (fun i : V N => {i}))

theorem mem_comb {pos : Equiv.Perm (V N)} {S : Finset (V N)} :
    S∈comb pos ↔ (∃ t,0 < t ∧ t ≤ N ∧ S=initial pos t) ∨ ∃ i,S={i} := by
  unfold comb
  simp only [Finset.mem_union,Finset.mem_image,Finset.mem_erase,Finset.mem_range,
    Finset.mem_univ,true_and]
  constructor
  · rintro (⟨t,⟨ne,le⟩,rfl⟩|⟨i,rfl⟩)
    · exact Or.inl ⟨t,by omega,by omega,rfl⟩
    · exact Or.inr ⟨i,rfl⟩
  · rintro (⟨t,p,l,rfl⟩|⟨i,rfl⟩)
    · exact Or.inl ⟨t,⟨by omega,by omega⟩,rfl⟩
    · exact Or.inr ⟨i,rfl⟩

theorem pre_successor (pos : Equiv.Perm (V N)) {t : Nat} (h : t < N) :
    let v := pos.symm ⟨t,h⟩
    Disjoint (initial pos t) {v} ∧ initial pos t∪{v}=initial pos (t+1) := by
  intro v
  have a : (pos v).val=t := by simp [v]
  constructor
  · exact Finset.disjoint_singleton_right.mpr (fun he => by have e := mem_pre.mp he; omega)
  · ext x
    have eq : x=v ↔ (pos x).val=t := by
      constructor
      · rintro rfl
        exact a
      · intro e
        exact pos.injective (Fin.ext (e.trans a.symm))
    simp only [Finset.mem_union,Finset.mem_singleton,mem_pre,eq]
    omega

theorem comb_tree (pos : Equiv.Perm (V N)) (hn : 0 < N) : Tree (comb pos) := by
  refine ⟨mem_comb.mpr (Or.inl ⟨N,hn,le_rfl,(pre_univ pos).symm⟩),?_,?_,?_⟩
  · intro S hS
    rcases mem_comb.mp hS with ⟨t,h,le,rfl⟩|⟨i,rfl⟩
    · apply Finset.card_pos.mp
      rw [pre_card,min_eq_right le]
      exact h
    · exact ⟨i,Finset.mem_singleton_self _⟩
  · intro S hS T hT
    rcases mem_comb.mp hS with ⟨t,_,_,rfl⟩|⟨i,rfl⟩
    · rcases mem_comb.mp hT with ⟨u,_,_,rfl⟩|⟨i,rfl⟩
      · right
        rcases le_total t u with h|h
        · exact Or.inl (fun _ hi => mem_pre.mpr ((mem_pre.mp hi).trans_le h))
        · exact Or.inr (fun _ hi => mem_pre.mpr ((mem_pre.mp hi).trans_le h))
      · exact (singleton_lam i _).imp (fun d => d.symm) Or.inr
    · exact (singleton_lam i _).imp id Or.inl
  · intro S hS big
    rcases mem_comb.mp hS with ⟨t,tp,le,rfl⟩|⟨i,rfl⟩
    · rw [pre_card,min_eq_right le] at big
      have tt : t-1 < N := by omega
      have e : t-1+1=t := by omega
      obtain ⟨dj,eq⟩ := pre_successor pos tt
      exact ⟨initial pos (t-1),mem_comb.mpr (Or.inl ⟨_,by omega,by omega,rfl⟩),
        {pos.symm ⟨t-1,tt⟩},mem_comb.mpr (Or.inr ⟨_,rfl⟩),dj,eq.trans (congrArg _ e)⟩
    · simp at big

theorem fits_comb {p : Equiv.Perm (V N)} {pos : Equiv.Perm (V N)} {C : Finset (Finset (V N))}
    (h : ∀ S,S∈C ↔ ∃ t,S=initial pos t) : Fits C p ↔ Fits (comb pos) p := by
  constructor
  · rintro ⟨hp,fit⟩
    refine ⟨hp,fun S hS => ?_⟩
    rcases mem_comb.mp hS with ⟨t,_,_,rfl⟩|⟨i,rfl⟩
    · exact fit _ ((h _).mpr ⟨t,rfl⟩)
    · exact (Finset.card_le_card (s := cut p {i}) (t := {i}) (fun _ he => (mem_cut.mp he).1)).trans (by simp)
  · rintro ⟨hp,fit⟩
    refine ⟨hp,fun S hS => ?_⟩
    obtain ⟨t,rfl⟩ := (h S).mp hS
    by_cases z : min N t=0
    · have e : initial pos t=∅ := Finset.card_eq_zero.mp ((pre_card _ _).trans z)
      rw [e]
      simp
    · have e : initial pos (min N t)=initial pos t := by
        ext i
        rw [mem_pre,mem_pre]
        have hz := (pos i).isLt
        omega
      apply fit
      exact mem_comb.mpr (Or.inl ⟨min N t,by omega,min_le_left _ _,e.symm⟩)

theorem comb_step (pos : Equiv.Perm (V N)) {t : Nat} (hp : 0 < t) (hn : t < N) :
    cnt (comb pos) (initial pos (t+1)) 0=cnt (comb pos) (initial pos t) 1 ∧
    cnt (comb pos) (initial pos (t+1)) 1=
      cnt (comb pos) (initial pos t) 0+2*cnt (comb pos) (initial pos t) 2 ∧
    cnt (comb pos) (initial pos (t+1)) 2=cnt (comb pos) (initial pos t) 1 := by
  let A := initial pos t
  let B : Finset (V N) := {pos.symm ⟨t,hn⟩}
  have h : B.card=1 := by simp [B]
  have a : A∈comb pos := mem_comb.mpr (Or.inl ⟨t,hp,hn.le,rfl⟩)
  have b : B∈comb pos := mem_comb.mpr (Or.inr ⟨_,rfl⟩)
  obtain ⟨dj,eq⟩ := pre_successor pos hn
  have r := recurrence (comb_tree pos (by omega)) a b dj eq
  have x := count_wrong (C:=comb pos) B 0 (by rw [h]; decide)
  have y := count_wrong (C:=comb pos) B 2 (by rw [h]; decide)
  have z := count_leaf (C:=comb pos) B h
  simp [x,y,z] at r
  exact r

theorem comb_counts (pos : Equiv.Perm (V N)) :
    ∀ k, 0 < k → 2*k ≤ N →
      cnt (comb pos) (initial pos (2*k)) 0=3^(k-1) ∧
      cnt (comb pos) (initial pos (2*k)) 2=3^(k-1) := by
  intro k
  induction k with
  | zero => omega
  | succ k ih =>
    intro _ hk
    by_cases z : k=0
    · subst k
      have s := comb_step pos (t:=1) (by omega) (by omega)
      have b := count_leaf (C:=comb pos) (initial pos 1) (by rw [pre_card]; omega)
      simpa [b] using And.intro s.1 s.2.2
    · have kp : 0 < k := Nat.pos_of_ne_zero z
      have d := ih kp (by omega)
      have s := comb_step pos (t:=2*k) (by omega) (by omega)
      have r := comb_step pos (t:=2*k+1) (by omega) (by omega)
      have eq : 2*(k+1)=2*k+1+1 := by omega
      have exp : k=k-1+1 := by omega
      change cnt _ (initial pos (2*(k+1))) 0=3^k ∧ cnt _ (initial pos (2*(k+1))) 2=3^k
      rw [eq,r.1,r.2.2,s.2.1,d.1,d.2]
      have e : 3^k=3^(k-1)*3 := by conv_lhs => rw [exp,pow_succ]
      omega

theorem order_capacity {n : Nat} (hn : 0 < n) {C : Finset (Finset (V (2*n)))}
    (h : OrderCuts C) : RecordedCount C=3^(n-1) := by
  obtain ⟨pos,h⟩ := h
  have e : RecordedCount C=RecordedCount (comb pos) := by
    apply congrArg Finset.card
    ext p
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact fits_comb h
  rw [e]
  exact (count_eq _).trans (by
    have a := (comb_counts pos n hn le_rfl).1
    rwa [pre_univ] at a)

noncomputable def move (g : Equiv.Perm (V N)) (C : Finset (Finset (V N))) :
    Finset (Finset (V N)) := C.image (fun S => S.map g.toEmbedding)

theorem mem_move {g : Equiv.Perm (V N)} {C : Finset (Finset (V N))} {S : Finset (V N)} :
    S∈move g C ↔ ∃ T∈C,T.map g.toEmbedding=S := Finset.mem_image

theorem map_pre (g pos : Equiv.Perm (V N)) (t : Nat) :
    (initial pos t).map g.toEmbedding=initial (g.symm.trans pos) t := by
  ext i
  simp only [Finset.mem_map_equiv,mem_pre,Equiv.trans_apply]

theorem move_order {C : Finset (Finset (V N))} (h : OrderCuts C) (g : Equiv.Perm (V N)) :
    OrderCuts (move g C) := by
  obtain ⟨p,hp⟩ := h
  refine ⟨g.symm.trans p,fun S => ⟨?_,?_⟩⟩
  · intro hs
    obtain ⟨T,ht,rfl⟩ := mem_move.mp hs
    obtain ⟨t,rfl⟩ := (hp T).mp ht
    exact ⟨t,map_pre _ _ _⟩
  · rintro ⟨t,rfl⟩
    exact mem_move.mpr ⟨initial p t,(hp _).mpr ⟨t,rfl⟩,map_pre _ _ _⟩

theorem move_tree {C : Finset (Finset (V N))} (h : Tree C) (g : Equiv.Perm (V N)) :
    Tree (move g C) := by
  refine ⟨mem_move.mpr ⟨Finset.univ,h.1,by ext i; simp⟩,?_,?_,?_⟩
  · intro S hs
    obtain ⟨T,ht,rfl⟩ := mem_move.mp hs
    exact (h.2.1 _ ht).map
  · intro S hs T ht
    obtain ⟨A,ha,rfl⟩ := mem_move.mp hs
    obtain ⟨B,hb,rfl⟩ := mem_move.mp ht
    rcases h.2.2.1 A ha B hb with j|a|a
    · exact Or.inl ((Finset.disjoint_map g.toEmbedding).mpr j)
    · exact Or.inr (Or.inl (Finset.map_subset_map.mpr a))
    · exact Or.inr (Or.inr (Finset.map_subset_map.mpr a))
  · intro S hs hb
    obtain ⟨T,ht,rfl⟩ := mem_move.mp hs
    rw [Finset.card_map] at hb
    obtain ⟨A,ha,B,hb,d,e⟩ := h.2.2.2 T ht hb
    exact ⟨A.map g.toEmbedding,mem_move.mpr ⟨A,ha,rfl⟩,B.map g.toEmbedding,
      mem_move.mpr ⟨B,hb,rfl⟩,(Finset.disjoint_map g.toEmbedding).mpr d,
      (Finset.map_union _ _).symm.trans (congrArg _ e)⟩

theorem conj_apply (g p : Equiv.Perm (V N)) (i : V N) :
    (g*p*g⁻¹) (g i)=g (p i) := by
  simp [Equiv.Perm.mul_apply]

theorem conj_perfect (g : Equiv.Perm (V N)) {p : Equiv.Perm (V N)} (hp : Perfect p) :
    Perfect (g*p*g⁻¹) := by
  intro i
  obtain ⟨j,rfl⟩ := g.surjective i
  exact ⟨by rw [conj_apply,conj_apply,(hp j).1],by rw [conj_apply]; exact g.injective.ne (hp j).2⟩

theorem cycle_lengths {p : Equiv.Perm (V N)} (hp : Perfect p) :
    p.cycleType=Multiset.replicate (N/2) 2 := by
  have sq : p^2=1 := by
    apply Equiv.ext
    intro i
    exact (hp i).1
  have only_two (i : Nat) (hi : i∈p.cycleType) : i=2 := by
    have d := (Equiv.Perm.dvd_of_mem_cycleType hi).trans (orderOf_dvd_of_pow_eq_one sq)
    exact (Nat.le_of_dvd (by decide : 0 < 2) d).antisymm (Equiv.Perm.two_le_of_mem_cycleType hi)
  have e : p.cycleType=Multiset.replicate p.cycleType.card 2 :=
    Multiset.eq_replicate.mpr ⟨rfl,only_two⟩
  have hu : p.support=Finset.univ := by
    ext i
    simp [Equiv.Perm.mem_support,(hp i).2]
  have f := p.sum_cycleType
  rw [hu,Finset.card_univ,Fintype.card_fin] at f
  have card : p.cycleType.card=N/2 := by
    rw [e,Multiset.sum_replicate] at f
    simp only [smul_eq_mul] at f
    omega
  rw [← card]
  exact e

theorem transitive_conj (p q : Pairing N) :
    ∃ g : Equiv.Perm (V N), g*p.val*g⁻¹=q.val := by
  have h := Equiv.Perm.isConj_iff_cycleType_eq.mpr
    ((cycle_lengths p.property).trans (cycle_lengths q.property).symm)
  exact isConj_iff.mp h

theorem cut_conj (g p : Equiv.Perm (V N)) (S : Finset (V N)) :
    cut (g*p*g⁻¹) (S.map g.toEmbedding)=(cut p S).map g.toEmbedding := by
  ext i
  obtain ⟨j,rfl⟩ := g.surjective i
  simp only [mem_cut,Finset.mem_map_equiv,conj_apply,Equiv.symm_apply_apply]

def Supported (C : Finset (Finset (V N))) (p : Pairing N) : Prop :=
  ∀ S∈C,(cut p.val S).card ≤ 2

noncomputable def supported (C : Finset (Finset (V N))) : Finset (Pairing N) :=
  Finset.univ.filter (Supported C)

theorem mem_supported {C : Finset (Finset (V N))} {p : Pairing N} :
    p∈supported C ↔ Supported C p := by simp [supported]

theorem supported_card (C : Finset (Finset (V N))) :
    (supported C).card=RecordedCount C := by
  let F := @Finset.filter _ (Fits C) (fun p => Classical.propDecidable (Fits C p)) Finset.univ
  let f : ↥(supported C)→↥F := fun p => ⟨p.val.val,by
    have h : Fits C p.val.val := ⟨p.val.property,mem_supported.mp p.property⟩
    simp [F,h]⟩
  have inj : Function.Injective f := by
    intro p q eq
    have ee := congrArg (fun z : ↥F => z.val) eq
    exact Subtype.ext (Subtype.ext ee)
  have sur : Function.Surjective f := by
    intro p
    have h : Fits C p.val := (Finset.mem_filter.mp p.property).2
    exact ⟨⟨⟨p.val,h.1⟩,mem_supported.mpr h.2⟩,Subtype.ext rfl⟩
  have e := Nat.card_congr (Equiv.ofBijective f ⟨inj,sur⟩)
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe,F,RecordedCount] using e

theorem support_move (g : Equiv.Perm (V N)) (C : Finset (Finset (V N))) (p : Pairing N) :
    Supported (move g C) ⟨g*p.val*g⁻¹,conj_perfect g p.property⟩ ↔ Supported C p := by
  constructor
  · intro h S hs
    have a := h (S.map g.toEmbedding) (mem_move.mpr ⟨S,hs,rfl⟩)
    simpa only [cut_conj,Finset.card_map] using a
  · intro h S hs
    obtain ⟨T,ht,rfl⟩ := mem_move.mp hs
    simpa only [cut_conj,Finset.card_map] using h T ht

theorem move_card (g : Equiv.Perm (V N)) (C : Finset (Finset (V N))) :
    (supported (move g C)).card=(supported C).card := by
  let f : Equiv.Perm (V N) → Equiv.Perm (V N) := fun p => g*p*g⁻¹
  have inj : Function.Injective f := by
    intro p q e
    apply mul_left_cancel (a:=g)
    exact mul_right_cancel e
  let F : ↥(supported C)→↥(supported (move g C)) := fun p =>
    ⟨⟨f p.val.val,conj_perfect g p.val.property⟩,mem_supported.mpr
      ((support_move g C p.val).mpr (mem_supported.mp p.property))⟩
  have iF : Function.Injective F := by
    intro a b e
    exact Subtype.ext (Subtype.ext (inj (congrArg (fun x : ↥(supported (move g C)) => x.val.val) e)))
  have sF : Function.Surjective F := by
    intro a
    let p : Pairing N := ⟨g⁻¹*a.val.val*g,by
      simpa using conj_perfect g⁻¹ a.val.property⟩
    have le : f p.val=a.val.val := by simp [f,p,mul_assoc]
    have pe : (⟨f p.val,conj_perfect g p.property⟩ : Pairing N)=a.val := Subtype.ext le
    have ps : p∈supported C := mem_supported.mpr ((support_move g C p).mp (pe.symm ▸ mem_supported.mp a.property))
    exact ⟨⟨p,ps⟩,Subtype.ext pe⟩
  have e := Nat.card_congr (Equiv.ofBijective F ⟨iF,sF⟩)
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using e.symm

noncomputable def goodMoves (C : Finset (Finset (V N))) (p : Pairing N) :
    Finset (Equiv.Perm (V N)) := Finset.univ.filter (fun g => Supported (move g C) p)

theorem mem_goodMoves {C : Finset (Finset (V N))} {p : Pairing N} {g : Equiv.Perm (V N)} :
    g∈goodMoves C p ↔ Supported (move g C) p := by simp [goodMoves]

theorem move_mul (g h : Equiv.Perm (V N)) (C : Finset (Finset (V N))) :
    move (g*h) C=move g (move h C) := by
  unfold move
  rw [Finset.image_image]
  congr 1
  funext S
  ext i
  simp only [Function.comp_apply,Finset.mem_map_equiv]
  rfl

theorem good_regular (C : Finset (Finset (V N))) (p q : Pairing N) :
    (goodMoves C p).card=(goodMoves C q).card := by
  obtain ⟨g,hg⟩ := transitive_conj p q
  let e : Equiv.Perm (V N) ≃ Equiv.Perm (V N) := Equiv.mulLeft g
  apply Finset.card_equiv e
  intro t
  rw [mem_goodMoves,mem_goodMoves]
  change Supported (move t C) p ↔ Supported (move (g*t) C) q
  rw [move_mul]
  have h := support_move g (move t C) p
  have eq : (⟨g*p.val*g⁻¹,conj_perfect g p.property⟩ : Pairing N)=q := Subtype.ext hg
  rw [eq] at h
  exact h.symm

theorem incidence (C : Finset (Finset (V N))) (p : Pairing N) :
    Fintype.card (Pairing N)*(goodMoves C p).card =
      Fintype.card (Equiv.Perm (V N))*(supported C).card := by
  classical
  have swap : (∑ q : Pairing N,(goodMoves C q).card) =
      ∑ g : Equiv.Perm (V N),(supported (move g C)).card := by
    simp only [goodMoves,supported,Finset.card_filter]
    exact Finset.sum_comm
  simpa only [good_regular C _ p,move_card,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id] using swap

theorem half_failure (a d m : Nat) (ha : 0 < a) (hd : d ≤ a) (hm : a ≤ m*d) :
    2*(a-d)^m ≤ a^m := by
  let b := a-d
  have eq : b+d=a := Nat.sub_add_cancel hd
  have bb : b ≤ a := Nat.sub_le _ _
  have h : ∀ j : Nat,(a+j*d)*b^j ≤ a^j*a := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have c : (a+(j+1)*d)*b ≤ (a+j*d)*a := calc
        _ = (a+j*d)*b+d*b := by ring
        _ ≤ (a+j*d)*b+d*(a+j*d) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left d (bb.trans (Nat.le_add_right _ _))) _
        _ = _ := by rw [← eq]; ring
      rw [pow_succ b,pow_succ a,← Nat.mul_assoc, Nat.mul_comm (a+(j+1)*d) (b^j), Nat.mul_assoc]
      calc
        _ ≤ b^j*((a+j*d)*a) := Nat.mul_le_mul_left _ c
        _ = ((a+j*d)*b^j)*a := by ring
        _ ≤ (a^j*a)*a := Nat.mul_le_mul_right _ ih
  have h' : a*(2*b^m) ≤ a^m*a := calc
    _ = (a+a)*b^m := by ring
    _ ≤ (a+m*d)*b^m := Nat.mul_le_mul_right _ (Nat.add_le_add_left hm _)
    _ ≤ _ := h m
  rw [Nat.mul_comm a] at h'
  exact Nat.le_of_mul_le_mul_right h' ha

def spread (N : Nat) : Nat := N*N+1

theorem pairing_bound (N : Nat) : Fintype.card (Pairing N) < 2^(spread N) := by
  have e : Fintype.card (Pairing N) ≤ N^N := by
    have inj : Function.Injective (fun p : Pairing N => (p.val : V N→V N)) := by
      intro p q h
      exact Subtype.ext (Equiv.ext (congrFun h))
    simpa using Fintype.card_le_of_injective _ inj
  have f : N^N ≤ 2^(N*N) := by
    rw [pow_mul]
    have h (k : Nat) : k ≤ 2^k := by
      induction k with
      | zero => decide
      | succ k ih =>
        rw [pow_succ]
        have pp : 0 < (2:Nat)^k := pow_pos (by decide) _
        omega
    exact Nat.pow_le_pow_left (h N) _
  apply (e.trans f).trans_lt
  unfold spread
  rw [pow_succ]
  have pp : 0 < (2:Nat)^(N*N) := pow_pos (by decide) _
  omega

theorem cover_moves (C : Finset (Finset (V N))) (hc : 0 < (supported C).card) :
    ∃ (k : Nat) (g : Fin k→Equiv.Perm (V N)),
      k*(supported C).card ≤ 2*spread N*Fintype.card (Pairing N) ∧
        ∀ p : Pairing N, ∃ i, Supported (move (g i) C) p := by
  classical
  let c := (supported C).card
  let M := Fintype.card (Pairing N)
  let a := Fintype.card (Equiv.Perm (V N))
  have ha : 0 < a := Fintype.card_pos_iff.mpr ⟨1⟩
  have le : c ≤ M := Finset.card_le_univ _
  obtain ⟨p,hp⟩ := Finset.card_pos.mp hc
  let d := (goodMoves C p).card
  have hd : d ≤ a := Finset.card_le_univ _
  have e : M*d=a*c := incidence C p
  let m := M/c+1
  let l := spread N
  let k := m*l
  have kbound : m*c ≤ M+c := by
    dsimp [m]
    rw [Nat.add_mul,one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  have mlarge : M ≤ m*c := calc
    M = M % c+c*(M/c) := (Nat.mod_add_div M c).symm
    _ ≤ c+c*(M/c) := Nat.add_le_add_right (Nat.mod_lt M (show 0 < c from hc)).le _
    _ = m*c := by dsimp [m]; ring
  have alarge : a ≤ m*d := by
    apply Nat.le_of_mul_le_mul_right _ hc
    calc
      a*c = M*d := e.symm
      _ ≤ (m*c)*d := Nat.mul_le_mul_right _ mlarge
      _ = (m*d)*c := by ring
  have mid := half_failure a d m ha hd alarge
  have small := Nat.pow_le_pow_left mid l
  have large : M*(a-d)^k < a^k := by
    have e := pairing_bound N
    have ha' : 0 < a^k := pow_pos ha _
    by_cases h : (a-d)^k=0
    · simpa [h] using ha'
    · calc
        _ < 2^l*(a-d)^k := Nat.mul_lt_mul_of_pos_right e (Nat.pos_of_ne_zero h)
        _ ≤ a^k := by simpa only [mul_pow,k,pow_mul] using small
  let Bad (q : Pairing N) : Finset (Fin k → Equiv.Perm (V N)) :=
    Fintype.piFinset (fun _ => Finset.univ \ goodMoves C q)
  have bad_size (q : Pairing N) : (Bad q).card ≤ (a-d)^k := by
    unfold Bad
    rw [Fintype.card_piFinset_const,Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ,good_regular C q p]
  let U := (Finset.univ : Finset (Pairing N)).biUnion Bad
  have tooSmall : U.card < (Finset.univ : Finset (Fin k→Equiv.Perm (V N))).card := by
    have h := Finset.card_biUnion_le_card_mul (Finset.univ : Finset (Pairing N)) Bad
      ((a-d)^k) (fun q _ => bad_size q)
    simpa only [Finset.card_univ,Fintype.card_fun,Fintype.card_fin] using h.trans_lt large
  obtain ⟨sample,_,hs⟩ := Finset.exists_mem_notMem_of_card_lt_card tooSmall
  refine ⟨k,sample,?_,?_⟩
  · change k*c ≤ 2*l*M
    calc
      _ = l*(m*c) := by dsimp [k]; ring
      _ ≤ l*(M+M) := Nat.mul_le_mul_left _ (kbound.trans (Nat.add_le_add_left le _))
      _ = _ := by ring
  · intro q
    by_contra! h
    apply hs
    apply Finset.mem_biUnion.mpr
    refine ⟨q,Finset.mem_univ _,Fintype.mem_piFinset.mpr (fun i => ?_)⟩
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun h' => h i (mem_goodMoves.mp h')⟩

def Allowed (linear : Bool) (C : Finset (Finset (V N))) : Prop :=
  if linear then OrderCuts C else RecordedTree C

theorem move_allowed {linear : Bool} {C : Finset (Finset (V N))} (h : Allowed linear C)
    (g : Equiv.Perm (V N)) : Allowed linear (move g C) := by
  cases linear
  · exact (tree_record _).mpr (move_tree ((tree_record _).mp h) g)
  · exact move_order h g

def HasMenu (N : Nat) (linear : Bool) (k : Nat) : Prop :=
  ∃ layouts : Fin k→Finset (Finset (V N)),
    (∀ i,Allowed linear (layouts i)) ∧ ∀ p : Pairing N,∃ i,Supported (layouts i) p

noncomputable def menuSize (N : Nat) (linear : Bool) : Nat :=
  sInf {k | HasMenu N linear k}

theorem menu_bounds {linear : Bool} (C : Finset (Finset (V N))) (h : Allowed linear C)
    (hc : 0 < (supported C).card)
    (lim : ∀ S : Finset (Finset (V N)), Allowed linear S → (supported S).card ≤ (supported C).card) :
    Fintype.card (Pairing N) ≤ menuSize N linear*(supported C).card ∧
    menuSize N linear*(supported C).card ≤ 2*spread N*Fintype.card (Pairing N) := by
  obtain ⟨k,g,kg,cov⟩ := cover_moves C hc
  have feasible : HasMenu N linear k := ⟨fun i => move (g i) C,fun i => move_allowed h _,cov⟩
  obtain ⟨lz,ok,sat⟩ := Nat.sInf_mem (s:={j | HasMenu N linear j}) ⟨k,feasible⟩
  constructor
  · have e : (Finset.univ : Finset (Pairing N)) ⊆ Finset.univ.biUnion (fun i => supported (lz i)) := by
      intro p _
      obtain ⟨i,h⟩ := sat p
      exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,mem_supported.mpr h⟩
    have m := (Finset.card_le_card e).trans
      (Finset.card_biUnion_le_card_mul _ _ _ (fun i _ => lim (lz i) (ok i)))
    simpa only [Finset.card_univ,Fintype.card_fin,menuSize] using m
  · exact (Nat.mul_le_mul_right _ (Nat.sInf_le (s:={j | HasMenu N linear j}) feasible)).trans kg

def capacity (n : Nat) (linear : Bool) : Nat := if linear then 3^(n-1) else (power n).1

theorem cap_pos (n : Nat) (linear : Bool) : 0 < capacity n linear := by
  cases linear
  · exact (power_pos n).1
  · simp [capacity]

theorem capacity_max {n : Nat} (hn : 0 < n) (linear : Bool) :
    (∃ C : Finset (Finset (V (2*n))), Allowed linear C ∧ (supported C).card=capacity n linear) ∧
    ∀ C : Finset (Finset (V (2*n))), Allowed linear C → (supported C).card ≤ capacity n linear := by
  cases linear
  · obtain ⟨⟨C,h,e⟩,r⟩ := answer n hn
    exact ⟨⟨C,h,(supported_card _).trans e⟩,fun S hs =>
      (supported_card _).trans_le (r _ hs).1⟩
  · have h := order_cuts (Equiv.refl (V (2*n)))
    exact ⟨⟨_,h,(supported_card _).trans (order_capacity hn h)⟩,fun S hs =>
      ((supported_card _).trans (order_capacity hn hs)).le⟩

theorem min_bounds {n : Nat} (hn : 0 < n) (linear : Bool) :
    Fintype.card (Pairing (2*n)) ≤ menuSize (2*n) linear*capacity n linear ∧
    menuSize (2*n) linear*capacity n linear ≤ 2*spread (2*n)*Fintype.card (Pairing (2*n)) := by
  obtain ⟨⟨C,h,e⟩,r⟩ := capacity_max hn linear
  have hc : 0 < (supported C).card := e.symm ▸ cap_pos n linear
  simpa only [e] using menu_bounds C h hc (fun S hs => (r S hs).trans e.ge)

theorem pairing_pos {n : Nat} (hn : 0 < n) : 0 < Fintype.card (Pairing (2*n)) := by
  obtain ⟨⟨C,_,h⟩,_⟩ := capacity_max hn false
  exact (cap_pos n false).trans_le (h ▸ Finset.card_le_univ (supported C))

noncomputable def rate : ℝ := 3+Real.sqrt 6

theorem rate_pos : 0 < rate := by unfold rate; positivity

theorem eigen (n : Nat) :
    ((power n).1 : ℝ)+(2+Real.sqrt 6)*((power n).2 : ℝ)=rate^n := by
  induction n with
  | zero => simp [power]
  | succ n ih =>
    rw [power_succ,pow_succ,← ih]
    simp only [step,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,rate]
    have q := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)
    nlinarith

theorem power_bounds (n : Nat) :
    ((power n).1 : ℝ) ≤ rate^n ∧ rate^n ≤ 16*((power n).1 : ℝ) := by
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)
  have ss : Real.sqrt 6 ≤3 := by nlinarith [Real.sqrt_nonneg (6:ℝ)]
  have b : (power n).2 ≤ 3*(power n).1 := by
    cases n with
    | zero => decide
    | succ n =>
      rw [power_succ]
      simp only [step]
      omega
  have b' : ((power n).2 : ℝ) ≤ 3*((power n).1 : ℝ) := by exact_mod_cast b
  rw [← eigen]
  constructor
  · have p : 0 ≤ (2+Real.sqrt 6)*((power n).2 : ℝ) := by positivity
    linarith
  · have mul : (2+Real.sqrt 6)*((power n).2 : ℝ) ≤ 5*((power n).2 : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith

def slack (n : Nat) : ℝ := 400*((n:ℝ)+1)^2

theorem slack_pos (n : Nat) : 0 < slack n := by unfold slack; positivity

theorem ratio_leaves {n : Nat} (hn : 0 < n) :
    (rate/3)^n/slack n ≤ (menuSize (2*n) true:ℝ)/(menuSize (2*n) false:ℝ) ∧
    (menuSize (2*n) true:ℝ)/(menuSize (2*n) false:ℝ) ≤ (rate/3)^n*slack n := by
  let L : ℝ := menuSize (2*n) true
  let T : ℝ := menuSize (2*n) false
  let M : ℝ := Fintype.card (Pairing (2*n))
  let C : ℝ := (3:Nat)^(n-1)
  let B : ℝ := (power n).1
  let s : ℝ := spread (2*n)
  have Mpos : 0 < M := by dsimp [M]; exact_mod_cast pairing_pos hn
  obtain ⟨al,au⟩ := min_bounds hn true
  obtain ⟨bl,bu⟩ := min_bounds hn false
  simp only [capacity,ite_true,ite_false,Bool.false_eq_true] at al au bl bu
  have al' : M ≤ L*C := by dsimp [M,L,C]; exact_mod_cast al
  have au' : L*C ≤ 2*s*M := by dsimp [L,C,s,M]; exact_mod_cast au
  have bl' : M ≤ T*B := by dsimp [M,T,B]; exact_mod_cast bl
  have bu' : T*B ≤ 2*s*M := by dsimp [T,B,s,M]; exact_mod_cast bu
  have Tpos : 0 < T := by
    by_contra! h
    have e : T=0 := le_antisymm h (by dsimp [T]; positivity)
    rw [e,zero_mul] at bl'
    linarith
  have Lnon : 0 ≤ L := by dsimp [L]; positivity
  have Tnon : 0 ≤ T := Tpos.le
  have sNon : 0 ≤ s := by dsimp [s]; positivity
  have pow : 0 < (3:ℝ)^n := by positivity
  have f : 3*C=(3:ℝ)^n := by
    dsimp [C]
    have e : n=n-1+1 := by omega
    conv_rhs => rw [e,pow_succ,mul_comm]
  have g : 32*s ≤ slack n := by
    dsimp [s,spread,slack]
    push_cast
    nlinarith
  have h : 6*s ≤ slack n := by linarith
  have pb := power_bounds n
  have lower : T*rate^n ≤ L*((3:ℝ)^n*slack n) := calc
    _ ≤ T*(16*B) := mul_le_mul_of_nonneg_left pb.2 Tnon
    _ = 16*(T*B) := by ring
    _ ≤ 16*(2*s*M) := by gcongr
    _ ≤ 16*(2*s*(L*C)) := by gcongr
    _ = (L*C)*(32*s) := by ring
    _ ≤ (L*C)*slack n := mul_le_mul_of_nonneg_left g
      (mul_nonneg Lnon (by dsimp [C]; positivity))
    _ ≤ L*(3^n*slack n) := by
      have cnon : 0 ≤ C := by dsimp [C]; positivity
      have c3 : C ≤ (3:ℝ)^n := by rw [← f]; linarith
      calc
        _ ≤ (L*3^n)*slack n := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left c3 Lnon) (slack_pos n).le
        _ = _ := by ring
  have upper : L*(3:ℝ)^n ≤ T*(rate^n*slack n) := calc
    _ = 3*(L*C) := by rw [← f]; ring
    _ ≤ 3*(2*s*M) := by gcongr
    _ ≤ 3*(2*s*(T*B)) := by gcongr
    _ = T*(B*(6*s)) := by ring
    _ ≤ T*(rate^n*slack n) := by
      apply mul_le_mul_of_nonneg_left _ Tnon
      exact mul_le_mul pb.1 h (by positivity) (pow_nonneg rate_pos.le _)
  change (rate/3)^n/slack n ≤ L/T ∧ L/T ≤ (rate/3)^n*slack n
  rw [div_pow]
  constructor
  · apply (le_div_iff₀ Tpos).mpr
    have p : 0 < (3:ℝ)^n*slack n := mul_pos pow (slack_pos n)
    have h' : (rate^n*T)/((3:ℝ)^n*slack n) ≤ L :=
      (div_le_iff₀ p).mpr (by simpa only [mul_comm] using lower)
    convert h' using 1
    ring
  · apply (div_le_iff₀ Tpos).mpr
    have h' : L ≤ (T*(rate^n*slack n))/3^n := (le_div_iff₀ pow).mpr upper
    convert h' using 1
    ring

open Filter Topology

theorem slack_root : Tendsto (fun n : Nat => (slack n).rpow (1/(n:ℝ))) atTop (nhds 1) := by
  have cast : Tendsto (fun n : Nat => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have shift : Tendsto (fun n : Nat => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => by simp) cast
  have logDiv : Tendsto (fun n : Nat => Real.log ((n:ℝ)+1)/(n:ℝ)) atTop (nhds 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp shift
    convert h using 1
    funext n
    simp
  have inv : Tendsto (fun n : Nat => (n:ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp cast
  have h : Tendsto (fun n : Nat => Real.log (slack n)*(1/(n:ℝ))) atTop (nhds 0) := by
    have t := (inv.const_mul (Real.log 400)).add (logDiv.const_mul 2)
    convert t using 1
    · funext n
      unfold slack
      rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]
      simp only [Nat.cast_ofNat,div_eq_mul_inv]
      ring
    · simp
  have t := Real.continuous_exp.continuousAt.tendsto.comp h
  have e : (fun n : Nat => (slack n).rpow (1/(n:ℝ))) =
      (fun n : Nat => Real.exp (Real.log (slack n)*(1/(n:ℝ)))) := by
    funext n
    exact Real.rpow_def_of_pos (slack_pos n) _
  rw [e]
  simpa only [Function.comp_def,Real.exp_zero] using t

theorem ratio_limit :
    Tendsto (fun n : Nat => ((menuSize (2*n) true:ℝ)/(menuSize (2*n) false:ℝ)).rpow (1/(n:ℝ)))
      atTop (nhds (rate/3)) := by
  have R : 0 < rate/3 := div_pos rate_pos (by norm_num)
  have tt : Tendsto (fun _ : Nat => rate/3) atTop (nhds (rate/3)) := tendsto_const_nhds
  have lower : Tendsto (fun n : Nat => (rate/3)/(slack n).rpow (1/(n:ℝ))) atTop
      (nhds (rate/3)) := by
    have t : Tendsto (fun n : Nat => (rate/3)/(slack n).rpow (1/(n:ℝ))) atTop
      (nhds ((rate/3)/1)) := tt.div slack_root one_ne_zero
    simpa only [div_one] using t
  have upper : Tendsto (fun n : Nat => (rate/3)*(slack n).rpow (1/(n:ℝ))) atTop
      (nhds (rate/3)) := by
    have t : Tendsto (fun n : Nat => (rate/3)*(slack n).rpow (1/(n:ℝ))) atTop
      (nhds ((rate/3)*1)) := tt.mul slack_root
    simpa only [mul_one] using t
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower upper
  · filter_upwards [eventually_gt_atTop (0:Nat)] with n hn
    have a := ratio_leaves hn
    have p := Real.rpow_le_rpow (div_nonneg (pow_nonneg R.le _) (slack_pos n).le) a.1
      (by positivity : 0 ≤ 1/(n:ℝ))
    rw [Real.div_rpow (pow_nonneg R.le _) (slack_pos n).le,one_div,
      Real.pow_rpow_inv_natCast R.le hn.ne'] at p
    rw [one_div]
    exact p
  · filter_upwards [eventually_gt_atTop (0:Nat)] with n hn
    have a := ratio_leaves hn
    have p := Real.rpow_le_rpow (by positivity : 0 ≤ (menuSize (2*n) true:ℝ)/(menuSize (2*n) false:ℝ))
      a.2 (by positivity : 0 ≤ 1/(n:ℝ))
    rw [Real.mul_rpow (pow_nonneg R.le _) (slack_pos n).le,one_div,
      Real.pow_rpow_inv_natCast R.le hn.ne'] at p
    rw [one_div]
    exact p

def AllowedRecorded (linear : Bool) (C : Finset (Finset (V N))) : Prop :=
  @ite Prop (linear=true) (Classical.propDecidable _) (OrderCuts C) (RecordedTree C)

theorem allowed_recorded (linear : Bool) (C : Finset (Finset (V N))) :
    AllowedRecorded linear C ↔ Allowed linear C := by
  cases linear <;> simp [AllowedRecorded,Allowed]

noncomputable def RawMenu (N : Nat) (g : Bits N) (linear : Bool) : Nat :=
  sInf {k : Nat | ∃ layouts : Fin k→Finset (Finset (V N)),
    (∀ j,AllowedRecorded linear (layouts j)) ∧
    ∀ p : Equiv.Perm (V N),Perfect p → ∃ j,∀ S∈layouts j,width g p S ≤ 5}

theorem raw_menu (N : Nat) (g : Bits N) (linear : Bool) :
    RawMenu N g linear=menuSize N linear := by
  unfold RawMenu menuSize
  apply congrArg (sInf : Set Nat→Nat)
  ext k
  constructor
  · rintro ⟨ls,h,hp⟩
    refine ⟨ls,fun i => (allowed_recorded _ _).mp (h i),fun p => ?_⟩
    obtain ⟨j,hj⟩ := hp p.val p.property
    exact ⟨j,fun S hs => (width_fit g p.property S).mp (hj S hs)⟩
  · rintro ⟨ls,h,hp⟩
    refine ⟨ls,fun i => (allowed_recorded _ _).mpr (h i),fun p pp => ?_⟩
    obtain ⟨j,hj⟩ := hp ⟨p,pp⟩
    exact ⟨j,fun S hs => (width_fit g pp S).mpr (hj S hs)⟩

end PEqualNP.Outside.L_lib_3268_aux

open PEqualNP.Outside.L_lib_3268_aux in
theorem PEqualNP.Outside.L_lib_3268 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
let menu := fun (n : Nat) (g : Fin (2*n) → Bool) (linear : Bool) =>
  let V := Fin (2*n)
  let tree := fun (C : Finset (Finset V)) =>
    Finset.univ ∈ C ∧ (∀ S ∈ C, S.Nonempty) ∧
    (∀ S ∈ C, ∀ T ∈ C, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S) ∧
    ∀ S ∈ C, 1 < S.card → ∃ A ∈ C, ∃ B ∈ C, Disjoint A B ∧ A ∪ B = S
  let orderCuts := fun (C : Finset (Finset V)) =>
    ∃ pos : Equiv.Perm V, ∀ S : Finset V, S ∈ C ↔
      ∃ t : Nat, S = Finset.univ.filter (fun v : V => (pos v).val < t)
  let accepts := fun (p : Equiv.Perm V) (x : V → Bool) =>
    ∃ f : Bool → Bool, f false ≠ f true ∧
      ∀ i, Bool.xor (x i) (f (g i)) ≠ Bool.xor (x (p i)) (f (g (p i)))
  let width := fun (p : Equiv.Perm V) (S : Finset V) =>
    (Set.range (fun x : V → Bool => fun y : V → Bool =>
      decide (accepts p (fun i => if i ∈ S then x i else y i)))).ncard
  sInf {k : Nat | ∃ layouts : Fin k → Finset (Finset V),
    (∀ j, if linear then orderCuts (layouts j) else tree (layouts j)) ∧
    ∀ p : Equiv.Perm V, (∀ i, p (p i) = i ∧ p i ≠ i) →
      ∃ j, ∀ S ∈ layouts j, width p S ≤ 5}
∀ g : (n : Nat) → Fin (2*n) → Bool,
  Filter.Tendsto (fun n : Nat =>
    Real.rpow ((menu n (g n) true : ℝ) / (menu n (g n) false : ℝ)) (1/(n : ℝ)))
    Filter.atTop (nhds ((3 + Real.sqrt 6)/3)) := by
  intro menu g
  have h (n : Nat) (x : Bits (2*n)) (linear : Bool) : menu n x linear=RawMenu (2*n) x linear := rfl
  change Filter.Tendsto _ Filter.atTop (nhds (rate/3))
  convert ratio_limit using 1
  funext n
  rw [h,h,raw_menu,raw_menu]
