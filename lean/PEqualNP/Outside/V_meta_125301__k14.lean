import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
/-
SPDX-License-Identifier: Apache-2.0
Adapted from PEqualNP PRs #141645 (Demi Plessas),#142044 (Junko Tambo),and #142075 (Uwe Schwarz),Apache-2.0.
-/
namespace PEqualNP.Outside.V_meta_125301__k14_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α:Type} [DecidableEq α] (bop:α->α->Finset α) (uop:α->Finset α) (goal:α)
def e3:ℕ->Finset α->Prop
 | 0,av=>goal ∈ av
 | k+1,av=>e3 k av \/
   (∃ a ∈ av,∃ b ∈ av,a≠b/\∃ z ∈ bop a b,e3 k (insert z av)) \/
   (∃ a ∈ av,∃ z ∈ uop a,e3 k (insert z av))
def e6:ℕ->Finset α->Finset α->Prop
 | 0,av0,av=>av ⊆ av0
 | u+1,av0,av=>e6 u av0 av \/
   (∃ a ∈ av0,∃ b ∈ av0,a≠b/\∃ z ∈ bop a b,e6 u (insert z av0) av) \/
   (∃ a ∈ av0,∃ z ∈ uop a,e6 u (insert z av0) av)
def S6 (A:Finset α) (z:α):Prop :=
 (∃ a b,a≠b/\A={a,b}/\z ∈ bop a b)\/(∃ a,A={a}/\z ∈ uop a)
def i7 (s:Finset α) (z:α) (s':Finset α):Prop :=
 ∃ A rest:Finset α,S6 bop uop A z/\z ∉ s/\s=A ∪ rest/\s'=insert z rest
def e1:List α->Finset α->Prop
 | [],s=>s={goal}
 | z::zs,s=>∃ s',i7 bop uop s z s'/\e1 zs s'
variable {bop uop goal}
theorem y9 {k n:ℕ} {av:Finset α} (h:e3 bop uop goal k av) (hle:k ≤ n) :
  e3 bop uop goal n av:=by
 induction hle with
 | refl=>exact h
 | step _ ih=>exact Or.inl ih
theorem w6 {k:ℕ} {av1 av2:Finset α} (h:e3 bop uop goal k av1) (hsub:av1 ⊆ av2) :
  e3 bop uop goal k av2:=by
 induction k generalizing av1 av2 with
 | zero=>exact hsub h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip hsub)
  . exact Or.inr (Or.inl ⟨a,hsub ha,b,hsub hb,hab,z,hz,ih tail (Finset.insert_subset_insert z hsub)⟩)
  . exact Or.inr (Or.inr ⟨a,hsub ha,z,hz,ih tail (Finset.insert_subset_insert z hsub)⟩)
theorem C7 {u:ℕ} {av0 av1 av2:Finset α}
  (h:e6 bop uop u av0 av1) (hsub:av2 ⊆ av1):e6 bop uop u av0 av2:=by
 induction u generalizing av0 with
 | zero=>exact hsub.trans h
 | succ u ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,ih tail⟩)
  . exact Or.inr (Or.inr ⟨a,ha,z,hz,ih tail⟩)
theorem J7 {u m:ℕ} {av0 av:Finset α}
  (hr:e6 bop uop u av0 av) (hb:e3 bop uop goal m av) :
  e3 bop uop goal (u+m) av0:=by
 induction u generalizing av0 with
 | zero=>simpa using w6 hb hr
 | succ u ih =>
  rw [Nat.succ_add]
  rcases hr with skip | ⟨a,ha,b,hb',hab,z,hz,tail⟩ | ⟨a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb',hab,z,hz,ih tail⟩)
  . exact Or.inr (Or.inr ⟨a,ha,z,hz,ih tail⟩)
theorem I8 {u:ℕ} {av0 av:Finset α} (h:e6 bop uop u av0 av) :
  e6 bop uop (u+1) av0 av:=Or.inl h
theorem J2 {u:ℕ} {av0 av:Finset α} (h:e6 bop uop u av0 av)
  {a b z:α} (ha:a ∈ av) (hb:b ∈ av) (hab:a≠b) (hz:z ∈ bop a b) :
  e6 bop uop (u+1) av0 (insert z av):=by
 induction u generalizing av0 with
 | zero =>
  exact Or.inr (Or.inl ⟨a,h ha,b,h hb,hab,z,hz,Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,hxy,w,hw,tail⟩ | ⟨x,hx,w,hw,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨x,hx,y,hy,hxy,w,hw,ih tail⟩)
  . exact Or.inr (Or.inr ⟨x,hx,w,hw,ih tail⟩)
theorem J3 {u:ℕ} {av0 av:Finset α} (h:e6 bop uop u av0 av)
  {a z:α} (ha:a ∈ av) (hz:z ∈ uop a) :
  e6 bop uop (u+1) av0 (insert z av):=by
 induction u generalizing av0 with
 | zero =>
  exact Or.inr (Or.inr ⟨a,h ha,z,hz,Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,hxy,w,hw,tail⟩ | ⟨x,hx,w,hw,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨x,hx,y,hy,hxy,w,hw,ih tail⟩)
  . exact Or.inr (Or.inr ⟨x,hx,w,hw,ih tail⟩)
theorem Ek {u:ℕ} {av0 s s':Finset α} {z:α}
  (hr:e6 bop uop u av0 s) (hs:i7 bop uop s z s') :
  e6 bop uop (u+1) av0 s':=by
 rcases hs with ⟨A,rest,hok,_,hseq,rfl⟩
 have hsub:rest ⊆ s:=hseq ▸ Finset.subset_union_right
 rcases hok with ⟨a,b,hab,rfl,hz⟩ | ⟨a,rfl,hz⟩
 . have ha:a ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
   have hb:b ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
   exact C7 (J2 hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
 . have ha:a ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
   exact C7 (J3 hr ha hz) (Finset.insert_subset_insert z hsub)
theorem J4 {k:ℕ} {av:Finset α} (h:e3 bop uop goal k av) :
  ∃ zs:List α,zs.length ≤ k/\∃ s ⊆ av,e1 bop uop goal zs s:=by
 induction k generalizing av with
 | zero=>exact ⟨[],Nat.le_refl 0,{goal},Finset.singleton_subset_iff.mpr h,rfl⟩
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨a,ha,z,hz,tail⟩
  . obtain ⟨zs,hlen,s,hs,htr⟩:=ih skip
    exact ⟨zs,Nat.le_succ_of_le hlen,s,hs,htr⟩
  . obtain ⟨zs,hlen,t,ht,htr⟩:=ih tail
    by_cases sub:t ⊆ av
    . exact ⟨zs,Nat.le_succ_of_le hlen,t,sub,htr⟩
    . have hzmem:z ∈ t:=by
       by_contra hn;apply sub;intro u hu
       rcases Finset.mem_insert.mp (ht hu) with rfl | ok
       . exact False.elim (hn hu)
       . exact ok
      have hzout:z ∉ av:=fun hh=>sub ((Finset.insert_eq_of_mem hh) ▸ ht)
      let rest:=t.erase z
      have hrest:rest ⊆ av:=by
       intro u hu;have hu':=Finset.mem_erase.mp hu
       exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
      let s:Finset α:=({a,b}:Finset α) ∪ rest
      have hs:s ⊆ av:=Finset.union_subset (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)) hrest
      refine ⟨z::zs,Nat.succ_le_succ hlen,s,hs,insert z rest,
       ⟨{a,b},rest,Or.inl ⟨a,b,hab,rfl,hz⟩,fun hm=>hzout (hs hm),rfl,rfl⟩,?_⟩
      simpa [rest,Finset.insert_erase hzmem] using htr
  . obtain ⟨zs,hlen,t,ht,htr⟩:=ih tail
    by_cases sub:t ⊆ av
    . exact ⟨zs,Nat.le_succ_of_le hlen,t,sub,htr⟩
    . have hzmem:z ∈ t:=by
       by_contra hn;apply sub;intro u hu
       rcases Finset.mem_insert.mp (ht hu) with rfl | ok
       . exact False.elim (hn hu)
       . exact ok
      have hzout:z ∉ av:=fun hh=>sub ((Finset.insert_eq_of_mem hh) ▸ ht)
      let rest:=t.erase z
      have hrest:rest ⊆ av:=by
       intro u hu;have hu':=Finset.mem_erase.mp hu
       exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
      let s:Finset α:={a} ∪ rest
      have hs:s ⊆ av:=Finset.union_subset (Finset.singleton_subset_iff.mpr ha) hrest
      refine ⟨z::zs,Nat.succ_le_succ hlen,s,hs,insert z rest,
       ⟨{a},rest,Or.inr ⟨a,rfl,hz⟩,fun hm=>hzout (hs hm),rfl,rfl⟩,?_⟩
      simpa [rest,Finset.insert_erase hzmem] using htr
theorem Dx {zs:List α} {s:Finset α} (h:e1 bop uop goal zs s) :
  e3 bop uop goal zs.length s:=by
 induction zs generalizing s with
 | nil=>change s={goal} at h;rw [h];exact Finset.mem_singleton_self goal
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,hok,_,hseq,rfl⟩,htl⟩
  have hb:=ih htl
  have hsub:insert z rest ⊆ insert z s:=Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
  rcases hok with ⟨a,b,hab,rfl,hz⟩ | ⟨a,rfl,hz⟩
  . exact Or.inr (Or.inl ⟨a,hseq ▸ Finset.mem_union_left _ (by simp),
     b,hseq ▸ Finset.mem_union_left _ (by simp),hab,z,hz,w6 hb hsub⟩)
  . exact Or.inr (Or.inr ⟨a,hseq ▸ Finset.mem_union_left _ (by simp),z,hz,w6 hb hsub⟩)
theorem l8 {zs:List α} {s:Finset α} (h:e1 bop uop goal zs s) :
  s.card ≤ zs.length+1:=by
 induction zs generalizing s with
 | nil=>change s={goal} at h;simp [h]
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,hok,hout,rfl,rfl⟩,htl⟩
  have hzr:z ∉ rest:=fun hm=>hout (Finset.mem_union_right _ hm)
  have ht:=ih htl;rw [Finset.card_insert_of_notMem hzr] at ht
  have hu:=Finset.card_union_le A rest
  rcases hok with ⟨a,b,_,rfl,_⟩ | ⟨a,rfl,_⟩
  . have h1:=Finset.card_insert_le a {b};simp only [Finset.card_singleton] at h1
    simp only [List.length_cons];omega
  . simp only [Finset.card_singleton,List.length_cons] at hu ⊢;omega
theorem Ds (D:α->Prop) (hd:D goal)
  (hbop:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  (huop:∀ a,∀ z ∈ uop a,D z->D a)
  {zs:List α} {s:Finset α} (h:e1 bop uop goal zs s):∃ w ∈ s,D w:=by
 induction zs generalizing s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp [h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,hok,_,rfl,rfl⟩,htl⟩
  obtain ⟨w,hw,hD⟩:=ih htl
  rcases Finset.mem_insert.mp hw with rfl | hw
  . rcases hok with ⟨a,b,_,rfl,hz⟩ | ⟨a,rfl,hz⟩
    . rcases hbop a b w hz hD with ha | hb
      . exact ⟨a,Finset.mem_union_left _ (by simp),ha⟩
      . exact ⟨b,Finset.mem_union_left _ (by simp),hb⟩
    . exact ⟨a,Finset.mem_union_left _ (by simp),huop a w hz hD⟩
  . exact ⟨w,Finset.mem_union_right _ hw,hD⟩
theorem C9 (D:α->Prop) (hd:D goal)
  (hbop:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {zs:List α} {s:Finset α} (h:e1 bop uop goal zs s) (hc:s.card=zs.length+1) :
  ∃ w ∈ s,D w:=by
 induction zs generalizing s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp [h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,hok,hout,rfl,rfl⟩,htl⟩
  have hzr:z ∉ rest:=fun hm=>hout (Finset.mem_union_right _ hm)
  have ht:=l8 htl;rw [Finset.card_insert_of_notMem hzr] at ht
  have hu:=Finset.card_union_le A rest
  rcases hok with ⟨a,b,_,rfl,hz⟩ | ⟨a,rfl,_⟩
  . have h1:=Finset.card_insert_le a {b};simp only [Finset.card_singleton] at h1
    have hcard':(insert z rest).card=zs.length+1:=by
     rw [Finset.card_insert_of_notMem hzr];simp only [List.length_cons] at hc;omega
    obtain ⟨w,hw,hD⟩:=ih htl hcard'
    rcases Finset.mem_insert.mp hw with rfl | hw
    . rcases hbop a b w hz hD with ha | hb
      . exact ⟨a,Finset.mem_union_left _ (by simp),ha⟩
      . exact ⟨b,Finset.mem_union_left _ (by simp),hb⟩
    . exact ⟨w,Finset.mem_union_right _ hw,hD⟩
  . simp only [Finset.card_singleton,List.length_cons] at hu hc;omega
end Live
section Por
variable (bop:ℕ->ℕ->Finset ℕ) (uop:ℕ->Finset ℕ) (goal:ℕ)
def D6 (ls:ℕ) (s:Finset ℕ) (z:ℕ) (s':Finset ℕ):Prop :=
 ∃ A rest:Finset ℕ,S6 bop uop A z/\(ls=0\/ls ∈ A\/ls < z) /\
  z ∉ s/\s=A ∪ rest/\s'=insert z rest
def i1:ℕ->List ℕ->Finset ℕ->Prop
 | _,[],s=>s={goal}
 | ls,z::zs,s=>∃ s',D6 bop uop ls s z s'/\i1 z zs s'
variable {bop uop goal}
theorem q9 {ls:ℕ} {zs:List ℕ} {s:Finset ℕ} (h:i1 bop uop goal ls zs s) :
  e1 bop uop goal zs s:=by
 induction zs generalizing ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,hok,_,hz,hs,hs'⟩,htl⟩
  exact ⟨s',⟨A,rest,hok,hz,hs,hs'⟩,ih htl⟩
lemma Et {s0 s1 e7:Finset ℕ} {z1 z2:ℕ}
  (h1:i7 bop uop s0 z1 s1) (h2:i7 bop uop s1 z2 e7)
  (hnot:¬ D6 bop uop z1 s1 z2 e7) :
  (∃ s' ⊆ s0,i7 bop uop s' z1 e7) \/
  (z2 < z1/\∃ sm,i7 bop uop s0 z2 sm/\i7 bop uop sm z1 e7):=by
 rcases h1 with ⟨A1,f8,hok1,hz1_0,hs0,hs1⟩
 rcases h2 with ⟨A2,r2,hok2,hz2_1,hs1',hs2⟩
 have hne:z1≠z2:=fun he=>hz2_1 (hs1 ▸ he ▸ Finset.mem_insert_self _ _)
 have hcond:¬ (z1=0\/z1 ∈ A2\/z1 < z2):=fun hc =>
  hnot ⟨A2,r2,hok2,hc,hz2_1,hs1',hs2⟩
 have hz1_nA2:z1 ∉ A2:=fun hm=>hcond (Or.inr (Or.inl hm))
 have hlt:z2 < z1:=by
  have hle:z2 ≤ z1:=Nat.le_of_not_lt (fun h=>hcond (Or.inr (Or.inr h)))
  omega
 have hz1_r2:z1 ∈ r2:=by
  have hm:z1 ∈ A2 ∪ r2:=hs1' ▸ hs1 ▸ Finset.mem_insert_self _ _
  exact (Finset.mem_union.mp hm).resolve_left hz1_nA2
 let Q:=r2.erase z1
 have hz1_nQ:z1 ∉ Q:=Finset.notMem_erase z1 r2
 have hr2_eq:r2=insert z1 Q:=(Finset.insert_erase hz1_r2).symm
 have hz1_nr1:z1 ∉ f8:=fun hm=>hz1_0 (hs0 ▸ Finset.mem_union_right _ hm)
 have hr1_eq:f8=A2 ∪ Q:=by
  ext x
  have hmem:x ∈ insert z1 f8<->x ∈ insert z1 (A2 ∪ Q):=by
   have:insert z1 f8=A2 ∪ insert z1 Q:=by rw [← hs1,hs1',← hr2_eq]
   rw [this,Finset.union_insert]
  by_cases hx:x=z1
  . subst hx;simp [hz1_nr1,hz1_nA2,hz1_nQ]
  . simpa [Finset.mem_insert,hx] using hmem
 by_cases hz2_0:z2 ∈ s0
 . left
   have hz2_nr1:z2 ∉ f8:=fun hm=>hz2_1 (hs1 ▸ Finset.mem_insert_of_mem hm)
   have hz2_A1:z2 ∈ A1:=(Finset.mem_union.mp (hs0 ▸ hz2_0)).resolve_right hz2_nr1
   refine ⟨A1 ∪ Q,?_,A1,insert z2 Q,hok1,?_,?_,?_⟩
   . rw [hs0,hr1_eq];exact Finset.union_subset_union_right Finset.subset_union_right
   . intro hm;exact hz1_0 (hs0 ▸ (Finset.union_subset_union_right (hr1_eq ▸ Finset.subset_union_right)) hm)
   . ext x;simp only [Finset.mem_union,Finset.mem_insert]
     constructor
     . rintro (h | h)
       . exact Or.inl h
       . exact Or.inr (Or.inr h)
     . rintro (h | rfl | h)
       . exact Or.inl h
       . exact Or.inl hz2_A1
       . exact Or.inr h
   . rw [hs2,hr2_eq,Finset.insert_comm]
 . right
   refine ⟨hlt,insert z2 (A1 ∪ Q),
    ⟨A2,A1 ∪ Q,hok2,hz2_0,?_,rfl⟩,
    ⟨A1,insert z2 Q,hok1,?_,?_,?_⟩⟩
   . rw [hs0,hr1_eq];ext x;simp only [Finset.mem_union];tauto
   . intro hm;rcases Finset.mem_insert.mp hm with he | hm'
     . exact hne he
     . exact hz1_0 (hs0 ▸ (Finset.union_subset_union_right (hr1_eq ▸ Finset.subset_union_right)) hm')
   . rw [Finset.union_insert]
   . rw [hs2,hr2_eq,Finset.insert_comm]
def u9:List ℕ->List ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\u9 xs ys)
 | _,_=>False
lemma Dr (pfx:List ℕ) {xs ys:List ℕ} (h:u9 xs ys) :
  u9 (pfx++xs) (pfx++ys):=by
 induction pfx with
 | nil=>exact h
 | cons a pfx ih=>exact Or.inr ⟨rfl,ih⟩
lemma Ez:∀ (t:ℕ) (P:List ℕ->Prop),
  (∃ xs,xs.length=t/\P xs) ->
  ∃ xs,xs.length=t/\P xs/\∀ ys,ys.length=t->P ys->¬ u9 ys xs:=by
 intro t;induction t with
 | zero =>
  intro P ⟨xs,hlen,hP⟩
  have hx:xs=[]:=List.eq_nil_of_length_eq_zero hlen
  subst hx
  exact ⟨[],rfl,hP,fun ys hly _=>by rw [List.eq_nil_of_length_eq_zero hly];exact id⟩
 | succ t ih =>
  intro P hex
  classical
  have hex_hd:∃ a:ℕ,∃ tl:List ℕ,tl.length=t/\P (a::tl):=by
   rcases hex with ⟨xs,hlen,hP⟩
   cases xs with
   | nil=>simp at hlen
   | cons a tl=>exact ⟨a,tl,Nat.succ.inj hlen,hP⟩
  let a0:=Nat.find hex_hd
  have ha0:∃ tl:List ℕ,tl.length=t/\P (a0::tl):=Nat.find_spec hex_hd
  obtain ⟨tl0,htl_len,htl_P,htl_min⟩:=ih (fun tl=>P (a0::tl)) ha0
  refine ⟨a0::tl0,by simp [htl_len],htl_P,fun ys hly hPy hlex=>?_⟩
  cases ys with
  | nil=>simp at hly
  | cons b yt =>
   rcases hlex with hlt | ⟨rfl,hlex'⟩
   . exact Nat.find_min hex_hd hlt ⟨yt,Nat.succ.inj hly,hPy⟩
   . exact htl_min yt (Nat.succ.inj hly) hPy hlex'
def g1 (bop:ℕ->ℕ->Finset ℕ) (uop:ℕ->Finset ℕ):List ℕ->Finset ℕ->Finset ℕ->Prop
 | [],s0,s=>s=s0
 | z::zs,s0,s=>∃ sm,i7 bop uop s0 z sm/\g1 bop uop zs sm s
lemma Eh {p q:List ℕ} {s0 s1 e7:Finset ℕ}
  (h1:g1 bop uop p s0 s1) (h2:g1 bop uop q s1 e7) :
  g1 bop uop (p++q) s0 e7:=by
 induction p generalizing s0 with
 | nil=>subst h1;exact h2
 | cons z p ih =>
  rcases h1 with ⟨sm,hs,htr⟩
  exact ⟨sm,hs,ih htr⟩
lemma Eu {p:List ℕ} {s0 s1 e7:Finset ℕ} {z:ℕ}
  (h1:g1 bop uop p s0 s1) (h2:i7 bop uop s1 z e7) :
  g1 bop uop (p++[z]) s0 e7 :=
 Eh h1 ⟨e7,h2,rfl⟩
lemma Dm {p q:List ℕ} {s0 s1:Finset ℕ}
  (h1:g1 bop uop p s0 s1) (h2:e1 bop uop goal q s1) :
  e1 bop uop goal (p++q) s0:=by
 induction p generalizing s0 with
 | nil=>subst h1;exact h2
 | cons z p ih =>
  rcases h1 with ⟨sm,hs,htr⟩
  exact ⟨sm,hs,ih htr⟩
lemma Ec {p:List ℕ} {av0 s0 s:Finset ℕ}
  (hsub:s0 ⊆ av0) (h:g1 bop uop p s0 s) :
  e6 bop uop p.length av0 s:=by
 have h0:e6 bop uop 0 av0 s0:=hsub
 have go:∀ (p:List ℕ) (u:ℕ) (s1 e7:Finset ℕ),
   e6 bop uop u av0 s1->g1 bop uop p s1 e7->e6 bop uop (u+p.length) av0 e7:=by
  intro p;induction p with
  | nil=>intro u s1 e7 hr heq;subst heq;simpa using hr
  | cons z p ih =>
   intro u s1 e7 hr ⟨sm,hst,htr⟩
   have hr':=Ek hr hst
   have res:=ih (u+1) sm e7 hr' htr
   simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
 simpa using go p 0 s0 s h0 h
lemma Eg {t:ℕ} {av0 s0:Finset ℕ} {full_zs:List ℕ} (hs0:s0 ⊆ av0)
  (hmin_len:∀ zs,zs.length < t->∀ s ⊆ av0,¬ e1 bop uop goal zs s)
  (hmin_lex:∀ ys,ys.length=t->(∃ s' ⊆ av0,e1 bop uop goal ys s')->¬ u9 ys full_zs) :
  ∀ (sfx:List ℕ) (pfx:List ℕ) (s:Finset ℕ),
   pfx++sfx=full_zs ->
   full_zs.length=t ->
   g1 bop uop pfx s0 s ->
   e1 bop uop goal sfx s ->
   i1 bop uop goal (pfx.getLastD 0) sfx s:=by
 intro sfx;induction sfx with
 | nil=>intro pfx s _ _ _ htr;exact htr
 | cons z2 sfx ih =>
  intro pfx s heq_full hlen hreach htr
  rcases htr with ⟨s_next,hst2,htr_tl⟩
  have hpor2:D6 bop uop (pfx.getLastD 0) s z2 s_next:=by
   cases hpeq:pfx.reverse with
   | nil =>
    have hp:pfx=[]:=List.reverse_eq_nil_iff.mp hpeq
    subst hp
    rcases hst2 with ⟨A,rest,hok,hz,hs,hs'⟩
    exact ⟨A,rest,hok,Or.inl rfl,hz,hs,hs'⟩
   | cons z1 prev_rev =>
    have hp:pfx=prev_rev.reverse++[z1]:=by
     have:=congrArg List.reverse hpeq;simpa using this
    have hlast:pfx.getLastD 0=z1:=by rw [hp];simp
    rw [hlast]
    by_contra hnot
    have hsplit:∃ s_prev,g1 bop uop prev_rev.reverse s0 s_prev/\i7 bop uop s_prev z1 s:=by
     rw [hp] at hreach
     have go:∀ L s_cur,g1 bop uop (L++[z1]) s_cur s ->
       ∃ s_prev,g1 bop uop L s_cur s_prev/\i7 bop uop s_prev z1 s:=by
      intro L;induction L with
      | nil =>
       intro s_cur hr
       simp only [List.nil_append] at hr
       unfold g1 at hr
       rcases hr with ⟨sm,hs1,hsm⟩
       unfold g1 at hsm;subst hsm
       exact ⟨s_cur,rfl,hs1⟩
      | cons u us ihp =>
       intro s_cur hr
       change ∃ sm,i7 bop uop s_cur u sm/\g1 bop uop (us++[z1]) sm s at hr
       rcases hr with ⟨sm,hsu,htr_u⟩
       obtain ⟨s_prev,htr_p,hst1⟩:=ihp sm htr_u
       exact ⟨s_prev,⟨sm,hsu,htr_p⟩,hst1⟩
     exact go prev_rev.reverse s0 hreach
    obtain ⟨s_prev,hr_prev,hst1⟩:=hsplit
    rcases Et hst1 hst2 hnot with ⟨s',hs'sub,hst_short⟩ | ⟨hlt,sm,hst_a,hst_b⟩
    . have hr_av:e6 bop uop prev_rev.reverse.length av0 s' :=
       C7 (Ec hs0 hr_prev) hs'sub
      have htr_short:e1 bop uop goal (z1::sfx) s':=⟨s_next,hst_short,htr_tl⟩
      have hb_tl:e3 bop uop goal (1+sfx.length) s':=by
       simpa [Nat.add_comm] using Dx htr_short
      have hb_all:e3 bop uop goal (prev_rev.reverse.length+(1+sfx.length)) av0 :=
       J7 hr_av hb_tl
      obtain ⟨zs',hzs'_le,s_w,hs_w,htr_w⟩:=J4 hb_all
      have hlt_t:zs'.length < t:=by
       rw [← heq_full,hp] at hlen;simp only [List.length_append,List.length_cons,List.length_nil] at hlen;omega
      exact hmin_len zs' hlt_t s_w hs_w htr_w
    . let ys:=prev_rev.reverse++(z2::z1::sfx)
      have htr_ys:e1 bop uop goal ys s0 :=
       Dm hr_prev ⟨sm,hst_a,⟨s_next,hst_b,htr_tl⟩⟩
      have hlen_ys:ys.length=t:=by
       rw [← heq_full,hp] at hlen;simp only [ys,List.length_append,List.length_cons,List.length_nil] at hlen ⊢;omega
      have hlex:u9 ys full_zs:=by
       have heq:full_zs=prev_rev.reverse++(z1::z2::sfx):=by rw [← heq_full,hp];simp
       rw [heq];exact Dr prev_rev.reverse (Or.inl hlt)
      exact hmin_lex ys hlen_ys ⟨s0,hs0,htr_ys⟩ hlex
  have hreach':g1 bop uop (pfx++[z2]) s0 s_next:=Eu hreach hst2
  have heq':(pfx++[z2])++sfx=full_zs:=by simpa [List.append_assoc] using heq_full
  have hlast':(pfx++[z2]).getLastD 0=z2:=by simp
  have htl_por:=ih (pfx++[z2]) s_next heq' hlen hreach' htr_tl
  rw [hlast'] at htl_por
  exact ⟨s_next,hpor2,htl_por⟩
theorem Fa {k:ℕ} {av0:Finset ℕ} (h:e3 bop uop goal k av0) :
  ∃ zs:List ℕ,zs.length ≤ k/\∃ s ⊆ av0,i1 bop uop goal 0 zs s:=by
 classical
 obtain ⟨zs0,hle0,s0,hs0,htr0⟩:=J4 h
 have hex:∃ t:ℕ,∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,e1 bop uop goal zs s :=
  ⟨zs0.length,zs0,rfl,s0,hs0,htr0⟩
 let t:=Nat.find hex
 have ht_le:t ≤ k:=le_trans (Nat.find_min' hex ⟨zs0,rfl,s0,hs0,htr0⟩) hle0
 have ht_spec:∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,e1 bop uop goal zs s:=Nat.find_spec hex
 have hmin_len:∀ zs,zs.length < t->∀ s ⊆ av0,¬ e1 bop uop goal zs s:=by
  intro zs hlt s hs htr
  exact Nat.find_min hex hlt ⟨zs,rfl,s,hs,htr⟩
 obtain ⟨zs,hzs_len,⟨s,hs,htr⟩,hlex_min⟩ :=
  Ez t (fun xs=>∃ s ⊆ av0,e1 bop uop goal xs s) ht_spec
 refine ⟨zs,hzs_len ▸ ht_le,s,hs,?_⟩
 have hpor:=Eg hs hmin_len hlex_min zs [] s rfl hzs_len rfl htr
 simpa using hpor
end Por
section Lists
theorem z6 {β:Type} (L:List β) (f:β->Bool) (c:ℕ)
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true:=by
 rw [← List.take_append_drop c L,List.all_append,h1,h2];rfl
theorem E1 {β:Type} (L:List β) (f:β->Bool) (s c:ℕ)
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true:=by
 have h2':((L.drop s).drop c).all f=true:=by rwa [List.drop_drop]
 rw [← List.take_append_drop c (L.drop s),List.all_append,h1,h2'];rfl
theorem T {α:Type} {P:α->Prop}:∀ x ∈ ([]:List α),P x:=fun _ h=>nomatch h
theorem Oz {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
  ∀ x ∈ a::l,P x:=fun _ h=>(List.mem_cons.mp h).elim (fun e=>e ▸ ha) (hl _)
theorem y5 {α:Type} {f:α->ℕ} {goal:ℕ} {ws:List α}
  (hn:(ws.map f).Nodup) (hs:(ws.map f).toFinset={goal}) :
  ∃ a,ws=[a]/\f a=goal:=by
 have hc:=List.toFinset_card_of_nodup hn;rw [hs] at hc
 cases ws with
 | nil=>simp at hc
 | cons w ws =>
  cases ws with
  | nil=>exact ⟨w,rfl,by simpa using hs⟩
  | cons=>simp at hc
lemma M8 {α:Type} {a b:α} {ws:List α} (ha:a ∈ ws) (hb:b ∈ ws) (hab:a≠b) :
  ∃ l0 l1 post,ws=l0++(a::(l1++(b::post)))\/ws=l0++(b::(l1++(a::post))):=by
 induction ws with
 | nil=>simp at ha
 | cons x xs ih =>
  simp only [List.mem_cons] at ha hb
  rcases ha with rfl | ha'
  . rcases hb with rfl | hb'
    . exact absurd rfl hab
    . obtain ⟨l1,post,rfl⟩:=List.append_of_mem hb'
      exact ⟨[],l1,post,Or.inl rfl⟩
  . rcases hb with rfl | hb'
    . obtain ⟨l1,post,rfl⟩:=List.append_of_mem ha'
      exact ⟨[],l1,post,Or.inr rfl⟩
    . obtain ⟨l0,l1,post,h | h⟩:=ih ha' hb'
      . exact ⟨x::l0,l1,post,Or.inl (by simp [h])⟩
      . exact ⟨x::l0,l1,post,Or.inr (by simp [h])⟩
end Lists
section BitPacked
lemma e2 (a b:ℕ):Nat.land a b=a&&&b:=rfl
lemma d5 (a b:ℕ):Nat.lor a b=a|||b:=rfl
lemma t4 (a b:ℕ):Nat.xor a b=a^^^b:=rfl
theorem g0 {α:Type} (f t:α) (c:Bool) :
  (Bool.rec (motive:=fun _=>α) f t c)=if c=true then t else f:=by
 cases c <;> rfl
def a7 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma z3 (x l:ℕ):a7 x l=(x/64^l) % 64:=by
 unfold a7
 have h63:(63:ℕ)=2^6 - 1:=by decide
 have h64:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,← Nat.pow_mul]
 rw [Nat.shiftRight_eq_div_pow,h63,Nat.and_two_pow_sub_one_eq_mod,h64]
lemma g9 (x:ℕ):a7 x 0=x % 64:=by rw [z3];simp
lemma g8 (x l:ℕ):a7 x (l+1)=a7 (x/64) l:=by
 rw [z3,z3,Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm]
lemma l9 (x y l:ℕ):a7 (x&&&y) l=a7 x l&&&a7 y l:=by
 unfold a7
 apply Nat.eq_of_testBit_eq;intro r
 simp only [Nat.testBit_land,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma w8 (x y l:ℕ):a7 (x|||y) l=a7 x l|||a7 y l:=by
 unfold a7
 apply Nat.eq_of_testBit_eq;intro r
 simp only [Nat.testBit_land,Nat.testBit_lor,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma I4:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,a7 x l+a7 y l < 64) ->
  x+y < 64^L/\∀ l < L,a7 (x+y) l=a7 x l+a7 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _
  have hx0:x=0:=by simp at hx;omega
  have hy0:y=0:=by simp at hy;omega
  subst hx0 hy0;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy hsum
  have hx':x/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx)
  have hy':y/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hy)
  have h0:x % 64+y % 64 < 64:=by simpa [g9] using hsum 0 (Nat.zero_lt_succ L)
  have htail:∀ l < L,a7 (x/64) l+a7 (y/64) l < 64:=fun l hl=>by
   simpa [g8] using hsum (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',hl_eq⟩:=ih (x/64) (y/64) hx' hy' htail
  have hdiv:(x+y)/64=x/64+y/64:=by omega
  have hmod:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l hl=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw [Nat.pow_succ,Nat.mul_comm]
    omega
  . cases l with
    | zero=>rw [g9,g9,g9,hmod]
    | succ l=>rw [g8,g8,g8,hdiv];exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma g7:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,a7 y l ≤ a7 x l) ->
  x - y < 64^L/\∀ l < L,a7 (x - y) l=a7 x l - a7 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _
  have hx0:x=0:=by simp at hx;omega
  have hy0:y=0:=by simp at hy;omega
  subst hx0 hy0;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy hle
  have hx':x/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx)
  have hy':y/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hy)
  have h0:y % 64 ≤ x % 64:=by simpa [g9] using hle 0 (Nat.zero_lt_succ L)
  have htail:∀ l < L,a7 (y/64) l ≤ a7 (x/64) l:=fun l hl=>by
   simpa [g8] using hle (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',hl_eq⟩:=ih (x/64) (y/64) hx' hy' htail
  have hge_div:y/64 ≤ x/64:=by
   by_contra hlt
   have hgt:x/64 < y/64:=Nat.lt_of_not_le hlt
   have:∀ (k a b:ℕ),a < 64^k->b < 64^k->(∀ l < k,a7 b l ≤ a7 a l)->b ≤ a:=by
    intro k;induction k with
    | zero=>intro a b ha hb _;simp at ha hb;omega
    | succ k ihk =>
     intro a b ha hb h
     have ha':a/64 < 64^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using ha)
     have hb':b/64 < 64^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hb)
     have hhd:b % 64 ≤ a % 64:=by simpa [g9] using h 0 (Nat.zero_lt_succ k)
     have htl:=ihk (a/64) (b/64) ha' hb' (fun l hl=>by simpa [g8] using h (l+1) (Nat.succ_lt_succ hl))
     omega
   exact absurd (this L (x/64) (y/64) hx' hy' htail) (Nat.not_le_of_gt hgt)
  have hdiv:(x - y)/64=x/64 - y/64:=by omega
  have hmod:(x - y) % 64=x % 64 - y % 64:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx,fun l hl=>?_⟩
  cases l with
  | zero=>rw [g9,g9,g9,hmod]
  | succ l=>rw [g8,g8,g8,hdiv];exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
def f4:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*f4 L
def j0 (K:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*j0 K rest
lemma u2:∀ (L x:ℕ),x < 64^L ->
  (x&&&f4 L=f4 L<->∀ l < L,32 ≤ a7 x l):=by
 intro L;induction L with
 | zero =>
  intro x hx
  have hx0:x=0:=by simp at hx;omega
  subst hx0;simp [f4]
 | succ L ih =>
  intro x hx
  have hx':x/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx)
  have hsplit:∀ a b:ℕ,(a&&&b=b)<->(a % 64&&&b % 64=b % 64/\(a/64)&&&(b/64)=b/64):=by
   intro a b
   constructor
   . intro h;constructor
     . apply Nat.eq_of_testBit_eq;intro r
       have h64:(64:ℕ)=2^6:=by decide
       rw [Nat.testBit_land,h64,Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
       by_cases hr:r < 6
       . simp only [hr,decide_true,Bool.true_and];rw [← Nat.testBit_land,h]
       . simp [hr]
     . apply Nat.eq_of_testBit_eq;intro r
       have h64:(64:ℕ)=2^6:=by decide
       rw [Nat.testBit_land,h64,Nat.testBit_div_two_pow,Nat.testBit_div_two_pow,← Nat.testBit_land,h]
   . rintro ⟨hlo,hhi⟩
     apply Nat.eq_of_testBit_eq;intro r
     by_cases hr:r < 6
     . have h64:(64:ℕ)=2^6:=by decide
       have h1:=congrArg (fun n=>n.testBit r) hlo
       rw [Nat.testBit_land,h64,Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow] at h1
       simp only [hr,decide_true,Bool.true_and] at h1
       rw [Nat.testBit_land];exact h1
     . have h64:(64:ℕ)=2^6:=by decide
       have hr':r=(r - 6)+6:=by omega
       have h1:=congrArg (fun n=>n.testBit (r - 6)) hhi
       rw [Nat.testBit_land,h64,Nat.testBit_div_two_pow,Nat.testBit_div_two_pow] at h1
       rw [hr',Nat.testBit_land];exact h1
  rw [hsplit]
  unfold f4
  have hm:(32+64*f4 L) % 64=32:=by omega
  have hd:(32+64*f4 L)/64=f4 L:=by omega
  rw [hm,hd,ih (x/64) hx']
  have hbit32:∀ v < 64,(v&&&32=32<->32 ≤ v):=by decide
  rw [hbit32 (x % 64) (Nat.mod_lt x (by decide))]
  constructor
  . rintro ⟨h0,htl⟩ l hl
    cases l with
    | zero=>rw [g9];exact h0
    | succ l=>rw [g8];exact htl l (Nat.lt_of_succ_lt_succ hl)
  . intro h;exact ⟨by simpa [g9] using h 0 (Nat.zero_lt_succ L),
     fun l hl=>by simpa [g8] using h (l+1) (Nat.succ_lt_succ hl)⟩
lemma I6 (K:ℕ) (lanes:List (ℕ×ℕ))
  (hK:K ≤ 30) (hLb:∀ p ∈ lanes,1 ≤ p.2/\p.2 ≤ 19+K) :
  j0 K lanes < 64^lanes.length /\
  ∀ l < lanes.length,a7 (j0 K lanes) l=32+K - (lanes.getD l (0,0)).2:=by
 induction lanes with
 | nil=>exact ⟨by simp [j0],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  have hp:=hLb p (by simp)
  obtain ⟨hlt,hl_eq⟩:=ih (fun q hq=>hLb q (List.mem_cons_of_mem _ hq))
  have hval:32+K - p.2 < 64:=by omega
  unfold j0
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];omega
  . cases l with
    | zero=>rw [g9];simp only [List.getD_cons_zero];omega
    | succ l =>
     rw [g8]
     have hdiv:((32+K - p.2)+64*j0 K rest)/64=j0 K rest:=by omega
     rw [hdiv];simpa [List.getD_cons_succ] using hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma w1 {x y L:ℕ} (hx:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma E3 {u v:ℕ} (hu:u ≤ 1) (hv:v ≤ 1):(u|||v) ≤ 1/\((u|||v)=1->u=1\/v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma D8 {u v:ℕ} (hu:u ≤ 1) (hv:v ≤ 1):(u&&&v) ≤ 1/\((u&&&v)=1->u=1/\v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma Fc {x y:ℕ} (hx:x ≤ 1) (hy:y ≤ 1) :
  (x=0/\y=0->(x&&&y)=0/\x+y=0) /\
  (x=1\/y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Ei {aa ab ba bb:ℕ} (h1:aa ≤ 1) (h2:ab ≤ 1) (h3:ba ≤ 1) (h4:bb ≤ 1) :
  ((aa|||ab)&&&(ba|||bb)) ≤ ((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Eq {aa ab ba bb:ℕ} (h1:aa ≤ 1) (h2:ab ≤ 1) (h3:ba ≤ 1) (h4:bb ≤ 1) :
  ((aa|||ab)&&&(ba|||bb)) ≤ ((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Fd {u v x y:ℕ} (h1:u ≤ 1) (h2:v ≤ 1) (h3:x ≤ 1) (h4:y ≤ 1) :
  ((u|||x)|||(v&&&y)) ≤ 1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Fh {u v x y:ℕ} (h1:u ≤ 1) (h2:v ≤ 1) (h3:x ≤ 1) (h4:y ≤ 1) :
  ((u&&&x)|||(v|||y)) ≤ 1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma r6 {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x|||y < 64^L:=by
 have h64:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,← Nat.pow_mul]
 rw [h64] at hx hy ⊢
 exact Nat.or_lt_two_pow hx hy
end BitPacked
section MaskOps
def b7 (M a b:ℕ):Finset ℕ:=({a&&&b,a|||b}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def d3 (M a:ℕ):Finset ℕ:=({M^^^a}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def d7 (M:ℕ) (av:Finset ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma M4 (M a b:ℕ):b7 M a b=b7 M b a:=by
 simp [b7,Nat.and_comm,Nat.or_comm,Finset.pair_comm]
lemma h5 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma h7 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_lor]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma w7 {M M':ℕ} (hsub:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply Nat.eq_of_testBit_eq;intro r
 have hm:=congrArg (fun n=>n.testBit r) hsub
 simp only [Nat.testBit_land,Nat.testBit_xor] at hm ⊢
 revert hm;cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma m0 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply Nat.eq_of_testBit_eq;intro r
 have hm:=congrArg (fun n=>n.testBit r) h
 simp only [Nat.testBit_land,Nat.testBit_lor] at hm ⊢
 revert hm;cases x.testBit r <;> cases M.testBit r <;> simp
lemma I9 {M M':ℕ} (av:Finset ℕ) {a b z:ℕ}
  (ha:d7 M' av (a&&&M')) (hb:d7 M' av (b&&&M'))
  (hz:z ∈ b7 M a b) :
  d7 M' av (z&&&M') \/
  (∃ a' ∈ av,∃ b' ∈ av,a'≠b'/\(z&&&M') ∈ b7 M' a' b'):=by
 simp only [b7,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 by_cases h0:z&&&M'=0
 . exact Or.inl (Or.inl h0)
 . by_cases h1:z&&&M'=M'
   . exact Or.inl (Or.inr (Or.inl h1))
   . rcases hz.1 with rfl | rfl
     . rw [h5] at h0 h1 ⊢
       rcases ha with ha0 | ha1 | ham
       . simp [ha0] at h0
       . left;rw [ha1,Nat.and_comm,h5];simpa [Nat.and_self] using hb
       . rcases hb with hb0 | hb1 | hbm
         . simp [hb0] at h0
         . left;rw [hb1,Nat.and_assoc,Nat.and_self];exact Or.inr (Or.inr ham)
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.and_self];exact Or.inr (Or.inr hbm)
           . exact Or.inr ⟨a&&&M',ham,b&&&M',hbm,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
     . rw [h7] at h0 h1 ⊢
       rcases ha with ha0 | ha1 | ham
       . left;rw [ha0,Nat.zero_or];exact hb
       . rw [ha1,Nat.or_comm,m0 (by rw [Nat.and_assoc,Nat.and_self])] at h1
         exact absurd rfl h1
       . rcases hb with hb0 | hb1 | hbm
         . left;rw [hb0,Nat.or_zero];exact Or.inr (Or.inr ham)
         . rw [hb1,m0 (by rw [Nat.and_assoc,Nat.and_self])] at h1
           exact absurd rfl h1
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.or_self];exact Or.inr (Or.inr hbm)
           . exact Or.inr ⟨a&&&M',ham,b&&&M',hbm,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
lemma J0 {M M':ℕ} (hsub:M'&&&M=M') (av:Finset ℕ) {a z:ℕ}
  (ha:d7 M' av (a&&&M')) (hz:z ∈ d3 M a) :
  d7 M' av (z&&&M')\/(∃ a' ∈ av,(z&&&M') ∈ d3 M' a'):=by
 simp only [d3,Finset.mem_filter,Finset.mem_singleton] at hz
 rcases hz with ⟨rfl,_⟩
 rw [w7 hsub]
 rcases ha with ha0 | ha1 | ham
 . left;right;left;simp [ha0]
 . left;left;simp [ha1]
 . by_cases h0:M'^^^(a&&&M')=0
   . exact Or.inl (Or.inl h0)
   . by_cases h1:M'^^^(a&&&M')=M'
     . exact Or.inl (Or.inr (Or.inl h1))
     . exact Or.inr ⟨a&&&M',ham,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,h0,h1⟩⟩
def c6 (M' w:ℕ):Bool:=decide (w&&&M'=0\/w&&&M'=M')
lemma i3 (M' w:ℕ):c6 M' w=true<->(w&&&M'=0\/w&&&M'=M'):=by
 unfold c6;simp
theorem H9 {M M' target:ℕ} (hsub:M'&&&M=M')
  (ht0:target&&&M'≠0) (ht1:target&&&M'≠M') :
  ∀ (zs:List ℕ) (s:Finset ℕ) (av:Finset ℕ),
   e1 (b7 M) (d3 M) target zs s ->
   (∀ w ∈ s,d7 M' av (w&&&M')) ->
   ∃ m,m+(s.filter (fun w=>c6 M' w=true)).card ≤ zs.length /\
    e3 (b7 M') (d3 M') (target&&&M') m av:=by
 intro zs;induction zs with
 | nil =>
  intro s av htr hinv
  change s={target} at htr;subst htr
  have hnf:c6 M' target=false:=by
   cases h:c6 M' target
   . rfl
   . rcases (i3 M' target).mp h with h0 | h1
     . exact absurd h0 ht0
     . exact absurd h1 ht1
  have hfc:({target}:Finset ℕ).filter (fun w=>c6 M' w=true)=∅:=by
   ext x;simp only [Finset.mem_filter,Finset.mem_singleton,Finset.notMem_empty,iff_false,not_and]
   rintro rfl;simp [hnf]
  refine ⟨0,by simp [hfc],?_⟩
  rcases hinv target (Finset.mem_singleton_self _) with h0 | h1 | hm
  . exact absurd h0 ht0
  . exact absurd h1 ht1
  . exact hm
 | cons z zs ih =>
  intro s av htr hinv
  rcases htr with ⟨s',⟨A,rest,hok,hout,hs,rfl⟩,htl⟩
  have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
  have hinv_rest:∀ w ∈ rest,d7 M' av (w&&&M'):=fun w hw =>
   hinv w (hs ▸ Finset.mem_union_right _ hw)
  rcases hok with ⟨a,b,hab,rfl,hz⟩ | ⟨a,rfl,hz⟩
  . have ha_mem:a ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have hb_mem:b ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have ha_inv:=hinv a ha_mem
    have hb_inv:=hinv b hb_mem
    have hcard_s:(s.filter (fun w=>c6 M' w=true)).card ≤
      (rest.filter (fun w=>c6 M' w=true)).card +
      (if c6 M' a=true then 1 else 0)+(if c6 M' b=true then 1 else 0):=by
     rw [hs,Finset.filter_union]
     have hu:=Finset.card_union_le (({a,b}:Finset ℕ).filter (fun w=>c6 M' w=true))
      (rest.filter (fun w=>c6 M' w=true))
     have hpair:(({a,b}:Finset ℕ).filter (fun w=>c6 M' w=true)).card ≤
       (if c6 M' a=true then 1 else 0)+(if c6 M' b=true then 1 else 0):=by
      rw [Finset.filter_insert,Finset.filter_singleton]
      split_ifs
      . exact le_trans (Finset.card_insert_le _ _) (by simp)
      . simp
      . simp
      . simp
     omega
    have hcard_s':((insert z rest).filter (fun w=>c6 M' w=true)).card =
      (rest.filter (fun w=>c6 M' w=true)).card+(if c6 M' z=true then 1 else 0):=by
     rw [Finset.filter_insert]
     split_ifs with hf
     . rw [Finset.card_insert_of_notMem (fun hm=>hzr (Finset.mem_filter.mp hm).1)]
     . simp
    have hboth_flat:c6 M' a=true->c6 M' b=true->c6 M' z=true:=by
     intro hfa hfb
     rw [i3] at hfa hfb ⊢
     simp only [b7,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
     rcases hz.1 with rfl | rfl
     . rw [h5]
       rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1,h2]
     . rw [h7]
       rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1,h2]
    by_cases htriv:c6 M' a=true\/c6 M' b=true\/c6 M' z=true
    . have hz_in:d7 M' av (z&&&M'):=by
       rcases htriv with hfa | hfb | hfz
       . rcases (i3 M' a).mp hfa with h0 | h1
         . simp only [b7,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [h5,h0];left;simp
           . rw [h7,h0,Nat.zero_or];exact hb_inv
         . simp only [b7,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [h5,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact hb_inv
           . rw [h7,h1,Nat.or_comm,m0 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (i3 M' b).mp hfb with h0 | h1
         . simp only [b7,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [h5,h0];left;simp
           . rw [h7,h0,Nat.or_zero];exact ha_inv
         . simp only [b7,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [h5,h1,Nat.and_assoc,Nat.and_self];exact ha_inv
           . rw [h7,h1,m0 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (i3 M' z).mp hfz with h0 | h1
         . exact Or.inl h0
         . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z rest,d7 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
      obtain ⟨m',hm',hb'⟩:=ih (insert z rest) av htl hinv'
      refine ⟨m',?_,hb'⟩
      simp only [List.length_cons]
      cases hfa:c6 M' a <;> cases hfb:c6 M' b
      . simp only [hfa,hfb,Bool.false_eq_true,↓reduceIte] at hcard_s hcard_s';omega
      . simp only [hfa,hfb,Bool.false_eq_true,↓reduceIte] at hcard_s hcard_s';omega
      . simp only [hfa,hfb,Bool.false_eq_true,↓reduceIte] at hcard_s hcard_s';omega
      . have hfz:=hboth_flat hfa hfb
        simp only [hfa,hfb,hfz,↓reduceIte] at hcard_s hcard_s';omega
    . push Not at htriv
      obtain ⟨hfa,hfb,hfz⟩:=htriv
      have hfa':c6 M' a=false:=Bool.eq_false_iff.mpr hfa
      have hfb':c6 M' b=false:=Bool.eq_false_iff.mpr hfb
      have hfz':c6 M' z=false:=Bool.eq_false_iff.mpr hfz
      simp only [hfa',hfb',hfz',Bool.false_eq_true,↓reduceIte,Nat.add_zero] at hcard_s hcard_s'
      rcases I9 av ha_inv hb_inv hz with hz_in | ⟨a',ha',b',hb',hab',hz'⟩
      . have hinv':∀ w ∈ insert z rest,d7 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
        obtain ⟨m',hm',hbm'⟩:=ih (insert z rest) av htl hinv'
        exact ⟨m',by simp only [List.length_cons];omega,hbm'⟩
      . have hinv':∀ w ∈ insert z rest,d7 M' (insert (z&&&M') av) (w&&&M'):=by
         intro w hw;rcases Finset.mem_insert.mp hw with rfl | hw'
         . exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
         . rcases hinv_rest w hw' with h0 | h1 | hm
           . exact Or.inl h0
           . exact Or.inr (Or.inl h1)
           . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        obtain ⟨m',hm',hbm'⟩:=ih (insert z rest) (insert (z&&&M') av) htl hinv'
        exact ⟨m'+1,by simp only [List.length_cons];omega,
         Or.inr (Or.inl ⟨a',ha',b',hb',hab',z&&&M',hz',hbm'⟩)⟩
  . have ha_mem:a ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have ha_inv:=hinv a ha_mem
    have hzeq:z=M^^^a:=(Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1)
    have hflat_eq:c6 M' z=c6 M' a:=by
     rw [hzeq,Bool.eq_iff_iff,i3,i3,w7 hsub]
     constructor
     . rintro (h0 | h1)
       . right;have:=congrArg (M'^^^·) h0;simpa [← Nat.xor_assoc] using this
       . left;have:=congrArg (M'^^^·) h1;simpa [← Nat.xor_assoc] using this
     . rintro (h0 | h1)
       . right;simp [h0]
       . left;simp [h1]
    have hcard_s:(s.filter (fun w=>c6 M' w=true)).card ≤
      (rest.filter (fun w=>c6 M' w=true)).card+(if c6 M' a=true then 1 else 0):=by
     rw [hs,Finset.filter_union,Finset.filter_singleton]
     have hu:=Finset.card_union_le (if c6 M' a=true then {a} else ∅)
      (rest.filter (fun w=>c6 M' w=true))
     split_ifs at hu ⊢ <;> simp only [Finset.card_singleton,Finset.card_empty] at hu <;> omega
    have hcard_s':((insert z rest).filter (fun w=>c6 M' w=true)).card =
      (rest.filter (fun w=>c6 M' w=true)).card+(if c6 M' a=true then 1 else 0):=by
     rw [Finset.filter_insert,hflat_eq]
     split_ifs with hf
     . rw [Finset.card_insert_of_notMem (fun hm=>hzr (Finset.mem_filter.mp hm).1)]
     . simp
    by_cases hfa:c6 M' a=true
    . have hz_in:d7 M' av (z&&&M'):=by
       rcases (i3 M' z).mp (hflat_eq ▸ hfa) with h0 | h1
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z rest,d7 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
      obtain ⟨m',hm',hb'⟩:=ih (insert z rest) av htl hinv'
      exact ⟨m',by simp only [List.length_cons];omega,hb'⟩
    . rcases J0 hsub av ha_inv hz with hz_in | ⟨a',ha',hz'⟩
      . have hinv':∀ w ∈ insert z rest,d7 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
        obtain ⟨m',hm',hb'⟩:=ih (insert z rest) av htl hinv'
        exact ⟨m',by simp only [List.length_cons];omega,hb'⟩
      . have hinv':∀ w ∈ insert z rest,d7 M' (insert (z&&&M') av) (w&&&M'):=by
         intro w hw;rcases Finset.mem_insert.mp hw with rfl | hw'
         . exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
         . rcases hinv_rest w hw' with h0 | h1 | hm
           . exact Or.inl h0
           . exact Or.inr (Or.inl h1)
           . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        obtain ⟨m',hm',hb'⟩:=ih (insert z rest) (insert (z&&&M') av) htl hinv'
        exact ⟨m'+1,by simp only [List.length_cons];omega,
         Or.inr (Or.inr ⟨a',ha',z&&&M',hz',hb'⟩)⟩
end MaskOps
section Encoding
def l4:List Bool->ℕ
 | []=>0
 | b::l=>b.toNat+2*l4 l
theorem D7 (l:List Bool) (i:ℕ):(l4 l).testBit i=l.getD i false:=by
 induction l generalizing i with
 | nil=>simp [l4]
 | cons b l ih =>
  cases i with
  | zero=>simp only [l4,Nat.testBit_zero,List.getD_cons_zero];cases b <;> simp
  | succ i =>
   rw [Nat.testBit_add_one,List.getD_cons_succ,← ih i]
   congr 1;simp only [l4];cases b
   . simp
   . simp;omega
def e9 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ:=l4 (pairs.map fun pq=>w.testBit pq.1)
def f6 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ:=l4 (pairs.map fun pq=>w.testBit pq.2)
lemma J5 {α:Type} (l:List α) (f:α->Bool) (r:ℕ) :
  (l.map f).getD r false=if h:r < l.length then f l[r] else false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 by_cases h:r < l.length
 . simp [h]
 . simp [h]
lemma i5 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (e9 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].1 else false:=by
 rw [e9,D7,J5]
lemma i4 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (f6 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].2 else false:=by
 rw [f6,D7,J5]
lemma Qh (pairs:List (ℕ×ℕ)) (a b:ℕ):e9 pairs (a&&&b)=e9 pairs a&&&e9 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,i5,i5,i5]
 split_ifs <;> simp
lemma Sf (pairs:List (ℕ×ℕ)) (a b:ℕ):e9 pairs (a|||b)=e9 pairs a|||e9 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,i5,i5,i5]
 split_ifs <;> simp
lemma Pv (pairs:List (ℕ×ℕ)) (a b:ℕ):f6 pairs (a&&&b)=f6 pairs a&&&f6 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,i4,i4,i4]
 split_ifs <;> simp
lemma Se (pairs:List (ℕ×ℕ)) (a b:ℕ):f6 pairs (a|||b)=f6 pairs a|||f6 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,i4,i4,i4]
 split_ifs <;> simp
lemma Qi {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.1=true) (a:ℕ) :
  e9 pairs (M^^^a)=(2^pairs.length - 1)^^^e9 pairs a:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,i5,i5]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
lemma Pw {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.2=true) (a:ℕ) :
  f6 pairs (M^^^a)=(2^pairs.length - 1)^^^f6 pairs a:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,i4,i4]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
def j4 (M target:ℕ) (cells:List ℕ):List (ℕ×ℕ) :=
 (cells.filter fun b=>M.testBit b&&target.testBit b).flatMap fun p =>
  (cells.filter fun b=>M.testBit b&&!target.testBit b).map fun q=>(p,q)
lemma J9 (M target:ℕ) (cells:List ℕ) :
  ∀ pq ∈ j4 M target cells,
   M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=by
 intro pq hpq
 simp only [j4,List.mem_flatMap,List.mem_map,List.mem_filter,Bool.and_eq_true,Bool.not_eq_true'] at hpq
 rcases hpq with ⟨p,⟨_,hMp,htp⟩,q,⟨_,hMq,htq⟩,rfl⟩
 exact ⟨hMp,htp,hMq,htq⟩
end Encoding
structure E where
 tt:ℕ
 lo:ℕ
 hi:ℕ
 s0:ℕ
 s1:ℕ
 a:ℕ
 b:ℕ
 c:ℕ
 deriving DecidableEq
structure J where
 ls:ℕ
 pz:ℕ
 ws:List E
 deriving DecidableEq
section FastEval
def c9 (n:ℕ) (f:ℕ->Bool):Bool :=
 Nat.rec (motive:=fun _=>Bool) (f 0) (fun m _=>f (Nat.succ m)) n
def y1 {α:Type} (n:ℕ) (f:ℕ->α):α :=
 Nat.rec (motive:=fun _=>α) (f 0) (fun m _=>f (Nat.succ m)) n
theorem q6 (n:ℕ) (f:ℕ->Bool):c9 n f=f n:=by cases n <;> rfl
theorem Zu {α:Type} (n:ℕ) (f:ℕ->α):y1 n f=f n:=by cases n <;> rfl
def d6 (x y:Bool):Bool:=Bool.rec (motive:=fun _=>Bool) y true x
theorem h6 (x y:Bool):d6 x y=(x||y):=by cases x <;> rfl
def j6 (ls a b s:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) true false (Nat.ble s ls))
    true (Nat.beq b ls))
   true (Nat.beq a ls))
  true (Nat.beq ls 0)
def t1 (ls a s:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) true false (Nat.ble s ls))
   true (Nat.beq a ls))
  true (Nat.beq ls 0)
theorem Qj (ls a b s:ℕ) (h:ls=0\/ls=a\/ls=b\/ls < s):j6 ls a b s=true:=by
 unfold j6;simp only [g0]
 rcases h with rfl | h | h | hlt
 . simp
 . subst h;simp [Nat.beq_eq]
 . subst h;simp [Nat.beq_eq]
 . have hble:Nat.ble s ls=false:=by
    cases hb:Nat.ble s ls
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
   split_ifs <;> simp_all
theorem Pe (ls a s:ℕ) (h:ls=0\/ls=a\/ls < s):t1 ls a s=true:=by
 unfold t1;simp only [g0]
 rcases h with rfl | h | hlt
 . simp
 . subst h;simp [Nat.beq_eq]
 . have hble:Nat.ble s ls=false:=by
    cases hb:Nat.ble s ls
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
   split_ifs <;> simp_all
def c8 (d:Bool) (w:E):ℕ:=Bool.rec (motive:=fun _=>ℕ) w.s0 w.s1 d
def b5 (d:Bool) (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.lor (c8 d w) ih) ws
theorem r8 (d:Bool):b5 d []=0:=rfl
theorem j2 (d:Bool) (w:E) (ws:List E):b5 d (w::ws)=(c8 d w)|||b5 d ws:=rfl
theorem K3 (d:Bool) (l1 l2:List E):b5 d (l1++l2)=b5 d l1|||b5 d l2:=by
 induction l1 with
 | nil=>simp [r8]
 | cons x xs ih=>simp [j2,ih,Nat.or_assoc]
theorem D3 (d:Bool) (ws:List E) (r:ℕ) :
  (b5 d ws).testBit r=ws.any (fun w=>(c8 d w).testBit r):=by
 induction ws with
 | nil=>simp [r8]
 | cons w ws ih=>simp [j2,ih]
def u5 (m60:ℕ) (ws:List E):ℕ->ℕ->Bool :=
 List.rec (motive:=fun _=>ℕ->ℕ->Bool)
  (fun b8 sA=>Nat.beq (Nat.lor b8 sA) m60)
  (fun w tl ih =>
   y1 (Nat.land w.hi w.s1) (fun wA =>
   y1 (b5 true tl) (fun suf =>
   fun b8 sA =>
    Bool.rec (motive:=fun _=>Bool)
     (c9 (Nat.lor b8 w.s0) (fun f8 =>
      c9 (Nat.lor sA wA) (fun s1 =>
       Bool.rec (motive:=fun _=>Bool)
        (Bool.rec (motive:=fun _=>Bool)
         (d6
          (Bool.rec (motive:=fun _=>Bool) false (ih f8 sA) (Nat.beq (Nat.lor (Nat.lor f8 sA) suf) m60))
          (Bool.rec (motive:=fun _=>Bool) false (ih b8 s1) (Nat.beq (Nat.lor (Nat.lor b8 s1) suf) m60)))
         (Bool.rec (motive:=fun _=>Bool) false (ih f8 sA) (Nat.beq (Nat.lor (Nat.lor f8 sA) suf) m60))
         (Nat.beq s1 sA))
        (Bool.rec (motive:=fun _=>Bool) false (ih b8 s1) (Nat.beq (Nat.lor (Nat.lor b8 s1) suf) m60))
        (Nat.beq f8 b8))))
     true (Nat.beq (Nat.lor b8 sA) m60))))
  ws
def u7 (m60:ℕ) (ws:List E):Bool :=
 Bool.rec (motive:=fun _=>Bool) (u5 m60 ws 0 0) true (Nat.beq (b5 false ws) m60)
def E8 (z:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun x _ ih=>Bool.rec (motive:=fun _=>Bool) ih true (Nat.beq z x.tt))
  ws
theorem Sg (z:ℕ) (ws:List E):E8 z ws=(ws.map E.tt).contains z:=by
 induction ws with
 | nil=>rfl
 | cons x xs ih =>
  change Bool.rec (motive:=fun _=>Bool) (E8 z xs) true (Nat.beq z x.tt)=_
  rw [g0,ih,List.map_cons,List.contains_cons]
  have hq:Nat.beq z x.tt=(z==x.tt):=rfl
  rw [hq];cases z==x.tt <;> simp
def g2 (cell z:ℕ) (ws:List E):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) true false (E8 z ws))
   false (Nat.beq z cell))
  false (Nat.beq z 0)
theorem J6 {cell z:ℕ} {ws:List E} (h0:z≠0) (h1:z≠cell) (hm:z ∉ ws.map E.tt) :
  g2 cell z ws=true:=by
 unfold g2;simp only [g0,Sg]
 have b0:Nat.beq z 0=false:=by
  cases h:Nat.beq z 0
  . rfl
  . exact absurd (Nat.beq_eq.mp h) h0
 have b1:Nat.beq z cell=false:=by
  cases h:Nat.beq z cell
  . rfl
  . exact absurd (Nat.beq_eq.mp h) h1
 have bm:(ws.map E.tt).contains z=false:=by
  cases h:(ws.map E.tt).contains z
  . rfl
  . exact absurd (List.contains_iff_mem.mp h) hm
 simp only [b0,b1,bm,Bool.false_eq_true,↓reduceIte]
def t5 (xs acc:List E) (k:List E->Bool):Bool :=
 List.rec (motive:=fun _=>List E->Bool) (fun acc=>k acc)
  (fun x _ ih acc=>ih (x::acc)) xs acc
theorem E6 (xs:List E):∀ acc k,t5 xs acc k=k (xs.reverse++acc):=by
 induction xs with
 | nil=>intro _ _;rfl
 | cons x xs ih=>intro acc k;change t5 xs (x::acc) k=_;rw [ih];simp
def g4 (target:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool) (Nat.beq a.tt target) (fun _ _ _=>false) t) ws
theorem L9 (target:ℕ) (ws:List E):g4 target ws=(ws.map E.tt==[target]):=by
 cases ws with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp [g4];rfl
  | cons _ _=>simp [g4]
def j5 (target ngoal:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (d6 (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (d6 (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
    (fun _ _ _=>false) t2)
   t)
  ws
def t0 (cell target ngoal:ℕ) (ws:List E):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (d6 (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (c9 (Nat.land a.tt b.tt) fun ab =>
     c9 (Nat.lor a.tt b.tt) fun aob =>
      d6 (Nat.beq a.tt target)
      (d6 (Nat.beq b.tt target)
      (d6 (Nat.beq ab target)
      (d6 (Nat.beq aob target)
      (d6 (Nat.beq ab ngoal)
      (d6 (Nat.beq aob ngoal)
       (c9 (Nat.xor cell a.tt) fun na =>
       c9 (Nat.xor cell b.tt) fun nb =>
        d6 (Nat.beq (Nat.land na b.tt) target)
        (d6 (Nat.beq (Nat.lor na b.tt) target)
        (d6 (Nat.beq (Nat.land a.tt nb) target)
           (Nat.beq (Nat.lor a.tt nb) target))))))))))
    (fun c t3 _=>List.rec (motive:=fun _=>Bool)
     (c9 (Nat.land a.tt b.tt) fun ab =>
      c9 (Nat.lor a.tt b.tt) fun aob =>
       d6 (Nat.beq a.tt target)
       (d6 (Nat.beq b.tt target)
       (d6 (Nat.beq c.tt target)
       (d6 (Nat.beq (Nat.land ab c.tt) target)
       (d6 (Nat.beq (Nat.lor aob c.tt) target)
       (d6 (Nat.beq (Nat.lor ab c.tt) target)
       (d6 (Nat.beq (Nat.land aob c.tt) target)
       (d6 (Nat.beq (Nat.lor (Nat.land a.tt c.tt) b.tt) target)
       (d6 (Nat.beq (Nat.land (Nat.lor a.tt c.tt) b.tt) target)
       (d6 (Nat.beq (Nat.lor (Nat.land b.tt c.tt) a.tt) target)
         (Nat.beq (Nat.land (Nat.lor b.tt c.tt) a.tt) target)))))))))))
     (fun _ _ _=>false) t3)
    t2)
   t)
  ws
def x3 (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun _ _ ih=>Nat.succ ih) ws
theorem Q4 (ws:List E):x3 ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ _ ih=>change x3 _+1=_+1;rw [ih]
def p5 (m60:ℕ) (chkT chkS:Bool) (next:ℕ->ℕ->List E->Bool) (ls z:ℕ) (c:List E):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool) (next ls z c) (Bool.rec (motive:=fun _=>Bool) false (next ls z c) (u7 m60 c)) chkS)
  (Bool.rec (motive:=fun _=>Bool) false (next ls z c) (Nat.beq (b5 false c) m60))
  chkT
def A8 (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.lor w.s0 ih) ws
def A9 (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.lor w.s1 ih) ws
theorem M6 (ws:List E):A8 ws=b5 false ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change Nat.lor w.s0 (A8 ws)=Nat.lor w.s0 (b5 false ws);rw [ih]
theorem M7 (ws:List E):A9 ws=b5 true ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change Nat.lor w.s1 (A9 ws)=Nat.lor w.s1 (b5 true ws);rw [ih]
def L2 (m60:ℕ) (next:ℕ->ℕ->List E->Bool)
  (a b:E) (pmCut:ℕ) (pre mid post:List E) (isOr:Bool) (tt x y zc pz0:ℕ):Bool :=
 c9 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
 c9 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
 c9 (Nat.xor zlo zhi) fun zs1 =>
 c9 (Nat.land zlo zs1) fun zs0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (t5 mid post fun m=>t5 pre m fun r =>
    next tt pz0 (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::r))
   (Nat.beq (Nat.lor (Nat.lor pmCut (A8 post)) zs0) m60)
def L4 (cell m60 guard pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a b:E) (pmCut:ℕ) (pre mid post:List E) (isOr:Bool) (tt:ℕ):Bool :=
 c9 (Bool.rec (motive:=fun _=>ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
 c9 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
 c9 (Nat.lor x y) fun zc =>
 c9 (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (L2 m60 next a b pmCut pre mid post isOr tt x y zc pz0)
    (g2 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def u6 (cell m60 guard ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a b:E) (pmCut:ℕ) (pre mid post:List E) (isOr:Bool):Bool :=
 c9 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
  Bool.rec (motive:=fun _=>Bool) false
   (L4 cell m60 guard pz next ws a b pmCut pre mid post isOr tt)
   (j6 ls a.tt b.tt tt)
def y8 (cell m60 guard ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a:E) (pre:List E) (rem mid:List E) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s0)) true
     (u6 cell m60 guard ls pz next ws a b pmCut pre mid post true))
    true
    (u6 cell m60 guard ls pz next ws a b pmCut pre mid post false))
  rem mid pmCut
def D4 (cell m60 guard ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (rem pre:List E) (preCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun a rest ih pre preCut =>
   Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s0)) true
    (y8 cell m60 guard ls pz next ws a pre rest [] preCut))
  rem pre preCut
def Q1 (m60 guard maxNext sz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (a b:E) (pmCut:ℕ) (pre mid post:List E) (isOr:Bool) (tt x y zc pz0:ℕ):Bool :=
 c9 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
 c9 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
 c9 (Nat.xor zlo zhi) fun zs1 =>
 c9 (Nat.land zlo zs1) fun zs0 =>
 c9 (Nat.lor (Nat.lor pmCut (A9 post)) zs1) fun baseZ =>
  t5 mid post fun m=>t5 pre m fun r =>
   d6
    (Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool) false
      (p5 m60 false (Nat.beq sz maxNext) next tt pz0 (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::r))
      (Nat.beq baseZ m60))
     (Nat.ble (Nat.sub sz 1) maxNext))
   (d6
    (Bool.rec (motive:=fun _=>Bool) false
     (c9 (Nat.sub pz0 a.c) fun pza =>
      Bool.rec (motive:=fun _=>Bool) false
       (Bool.rec (motive:=fun _=>Bool) false
        (p5 m60 (Nat.beq sz maxNext) (Nat.beq (Nat.succ sz) maxNext) next tt pza (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::a::r))
        (Nat.beq (Nat.lor baseZ a.s1) m60))
       (Nat.beq (Nat.land pza guard) guard))
     (Nat.ble sz maxNext))
   (d6
    (Bool.rec (motive:=fun _=>Bool) false
     (c9 (Nat.sub pz0 b.c) fun pzb =>
      Bool.rec (motive:=fun _=>Bool) false
       (Bool.rec (motive:=fun _=>Bool) false
        (p5 m60 (Nat.beq sz maxNext) (Nat.beq (Nat.succ sz) maxNext) next tt pzb (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::b::r))
        (Nat.beq (Nat.lor baseZ b.s1) m60))
       (Nat.beq (Nat.land pzb guard) guard))
     (Nat.ble sz maxNext))
    (Bool.rec (motive:=fun _=>Bool) false
     (c9 (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
      Bool.rec (motive:=fun _=>Bool) false
       (p5 m60 (Nat.beq (Nat.succ sz) maxNext) (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) next tt pzab (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::a::b::r))
       (Nat.beq (Nat.land pzab guard) guard))
     (Nat.ble (Nat.succ sz) maxNext))))
def Q2 (cell m60 guard maxNext sz pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a b:E) (pmCut:ℕ) (pre mid post:List E) (isOr:Bool) (tt:ℕ):Bool :=
 c9 (Bool.rec (motive:=fun _=>ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
 c9 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
 c9 (Nat.lor x y) fun zc =>
 c9 (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (Q1 m60 guard maxNext sz next a b pmCut pre mid post isOr tt x y zc pz0)
    (g2 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def v2 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a b:E) (pmCut:ℕ) (pre mid post:List E) (isOr:Bool):Bool :=
 c9 (Bool.rec (motive:=fun _=>ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
  Bool.rec (motive:=fun _=>Bool) false
   (Q2 cell m60 guard maxNext sz pz next ws a b pmCut pre mid post isOr tt)
   (j6 ls a.tt b.tt tt)
def z7 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a:E) (pre:List E) (rem mid:List E) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut b.s1)) true
     (v2 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post true))
    true
    (v2 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post false))
  rem mid pmCut
def E2 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (rem pre:List E) (preCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun a rest ih pre preCut =>
   Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s1)) true
    (z7 cell m60 guard maxNext sz ls pz next ws a pre rest [] preCut))
  rem pre preCut
def S7 (m60 guard maxNext sz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (a:E) (preCut:ℕ) (pre post:List E) (tt pz0:ℕ):Bool :=
 c9 (Nat.xor m60 a.lo) fun zlo =>
 c9 (Nat.xor m60 a.hi) fun zhi =>
 c9 (Nat.land a.hi a.s1) fun zs0 =>
 c9 (Nat.lor (Nat.lor preCut (A9 post)) a.s1) fun baseZ =>
  t5 pre post fun r =>
   d6
    (Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool) false
      (p5 m60 (Nat.beq sz maxNext) (Nat.beq (Nat.succ sz) maxNext) next tt pz0 (⟨tt,zlo,zhi,zs0,a.s1,a.b,a.a,a.c⟩::r))
      (Nat.beq baseZ m60))
     (Nat.ble sz maxNext))
    (Bool.rec (motive:=fun _=>Bool) false
     (c9 (Nat.sub pz0 a.c) fun pza =>
      Bool.rec (motive:=fun _=>Bool) false
       (p5 m60 (Nat.beq (Nat.succ sz) maxNext) (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) next tt pza (⟨tt,zlo,zhi,zs0,a.s1,a.b,a.a,a.c⟩::a::r))
       (Nat.beq (Nat.land pza guard) guard))
     (Nat.ble (Nat.succ sz) maxNext))
def S8 (cell m60 guard maxNext sz pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a:E) (preCut:ℕ) (pre post:List E) (tt:ℕ):Bool :=
 c9 (Nat.sub pz a.c) fun pz0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (S7 m60 guard maxNext sz next a preCut pre post tt pz0)
    (g2 cell tt ws))
   (Nat.beq (Nat.land pz0 guard) guard)
def B7 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (a:E) (preCut:ℕ) (pre post:List E):Bool :=
 c9 (Nat.xor cell a.tt) fun tt =>
  Bool.rec (motive:=fun _=>Bool) false
   (S8 cell m60 guard maxNext sz pz next ws a preCut pre post tt)
   (t1 ls a.tt tt)
def G3 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool) (ws:List E)
  (rem pre:List E) (preCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List E->ℕ->Bool) (fun _ _=>false)
  (fun a post ih pre preCut =>
   Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut a.s1)) true
    (B7 cell m60 guard maxNext sz ls pz next ws a preCut pre post))
  rem pre preCut
def x2 (cell target m60 guard:ℕ) (nk:ℕ) (next:ℕ->ℕ->List E->Bool) (ls pz:ℕ) (ws:List E):Bool :=
 c9 (x3 ws) fun sz =>
  c9 (Nat.succ nk) fun maxNext =>
   d6 (g4 target ws)
    (Bool.rec (motive:=fun _=>Bool)
     (d6 (E2 cell m60 guard maxNext sz ls pz next ws ws [] 0)
        (G3 cell m60 guard maxNext sz ls pz next ws ws [] 0))
     (Bool.rec (motive:=fun _=>Bool) false (D4 cell m60 guard ls pz next ws ws [] 0)
      (Nat.beq (A8 ws) m60))
     (Nat.beq sz (Nat.succ maxNext)))
def Y (cell target ngoal m60 guard:ℕ):ℕ->ℕ->ℕ->List E->Bool :=
 Nat.rec (motive:=fun _=>ℕ->ℕ->List E->Bool)
  (fun _ _ ws=>g4 target ws)
  (fun k ih =>
   Nat.rec (motive:=fun _=>ℕ->ℕ->List E->Bool)
    (fun _ _ ws=>j5 target ngoal ws)
    (fun k1 _ =>
     Nat.rec (motive:=fun _=>ℕ->ℕ->List E->Bool)
      (fun _ _ ws=>t0 cell target ngoal ws)
      (fun k2 _=>x2 cell target m60 guard (Nat.succ (Nat.succ k2)) ih)
      k1)
    k)
def g6 (pre mid post:List E):List E:=pre.reverse++(mid.reverse++post)
def j3 (m60:ℕ) (chkT chkS:Bool) (ls pz:ℕ) (c:List E):List J :=
 if chkT then (if Nat.beq (b5 false c) m60 then [⟨ls,pz,c⟩] else [])
 else if chkS then (if u7 m60 c then [⟨ls,pz,c⟩] else [])
 else [⟨ls,pz,c⟩]
theorem L6 (m60:ℕ) (chkT chkS:Bool) (next:ℕ->ℕ->List E->Bool) (ls pz:ℕ) (c:List E) :
  p5 m60 chkT chkS next ls pz c=(j3 m60 chkT chkS ls pz c).any (fun s=>next s.ls s.pz s.ws):=by
 unfold p5 j3;simp only [g0]
 cases chkT <;> cases chkS <;> cases Nat.beq (b5 false c) m60 <;> cases u7 m60 c <;> simp
def g3 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List E)
  (a b:E) (sa sb pmCut:ℕ) (r post:List E) (isOr:Bool):List J :=
 let tt:=if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
 if !j6 ls a.tt b.tt tt then [] else
 let x:=if isOr then Nat.land a.a b.a else Nat.lor a.a b.a
 let y:=if isOr then Nat.lor a.b b.b else Nat.land a.b b.b
 let zc:=Nat.lor x y
 let pz0:=Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc
 if !Nat.beq (Nat.land pz0 guard) guard then [] else
 if !g2 cell tt ws then [] else
 let zlo:=if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo
 let zhi:=if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi
 let zs1:=Nat.xor zlo zhi
 let zs0:=Nat.land zlo zs1
 let nw:E:=⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩
 let baseZ:=Nat.lor (Nat.lor pmCut (b5 d post)) (if d then zs1 else zs0)
 (if Nat.ble (Nat.sub sz 1) maxNext&&Nat.beq baseZ m60 then j3 m60 false (d&&Nat.beq sz maxNext) tt pz0 (nw::r) else []) ++
 (let pza:=Nat.sub pz0 a.c
  if Nat.ble sz maxNext&&Nat.beq (Nat.land pza guard) guard&&Nat.beq (Nat.lor baseZ sa) m60
  then j3 m60 (d&&Nat.beq sz maxNext) (d&&Nat.beq (Nat.succ sz) maxNext) tt pza (nw::a::r) else []) ++
 (let pzb:=Nat.sub pz0 b.c
  if Nat.ble sz maxNext&&Nat.beq (Nat.land pzb guard) guard&&Nat.beq (Nat.lor baseZ sb) m60
  then j3 m60 (d&&Nat.beq sz maxNext) (d&&Nat.beq (Nat.succ sz) maxNext) tt pzb (nw::b::r) else []) ++
 (let pzab:=Nat.sub (Nat.sub pz0 a.c) b.c
  if Nat.ble (Nat.succ sz) maxNext&&Nat.beq (Nat.land pzab guard) guard
  then j3 m60 (d&&Nat.beq (Nat.succ sz) maxNext) (d&&Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pzab (nw::a::b::r) else [])
def j1 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List E) (a:E) (sa:ℕ) (pre:List E) :
  List E->List E->ℕ->List J
 | [],_,_=>[]
 | b::post,mid,pmCut =>
  let sb:=c8 d b
  let r:=g6 pre mid post
  g3 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post false ++
  g3 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post true ++
  j1 cell m60 guard d maxNext sz ls pz ws a sa pre post (b::mid) (Nat.lor pmCut sb)
def h8 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List E):List E->List E->ℕ->List J
 | [],_,_=>[]
 | a::rest,pre,preCut =>
  let sa:=c8 d a
  j1 cell m60 guard d maxNext sz ls pz ws a sa pre rest [] preCut ++
  h8 cell m60 guard d maxNext sz ls pz ws rest (a::pre) (Nat.lor preCut sa)
def r9 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List E) (a:E) (preCut:ℕ) (r post:List E):List J :=
 let tt:=Nat.xor cell a.tt
 if !t1 ls a.tt tt then [] else
 let pz0:=Nat.sub pz a.c
 if !Nat.beq (Nat.land pz0 guard) guard then [] else
 if !g2 cell tt ws then [] else
 let zlo:=Nat.xor m60 a.lo
 let zhi:=Nat.xor m60 a.hi
 let zs0:=Nat.land a.hi a.s1
 let nw:E:=⟨tt,zlo,zhi,zs0,a.s1,a.b,a.a,a.c⟩
 let baseZ:=Nat.lor (Nat.lor preCut (b5 d post)) (if d then a.s1 else zs0)
 (if Nat.ble sz maxNext&&Nat.beq baseZ m60
  then j3 m60 (d&&Nat.beq sz maxNext) (d&&Nat.beq (Nat.succ sz) maxNext) tt pz0 (nw::r) else []) ++
 (let pza:=Nat.sub pz0 a.c
  if Nat.ble (Nat.succ sz) maxNext&&Nat.beq (Nat.land pza guard) guard
  then j3 m60 (d&&Nat.beq (Nat.succ sz) maxNext) (d&&Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pza (nw::a::r) else [])
def l3 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List E):List E->List E->ℕ->List J
 | [],_,_=>[]
 | a::post,pre,preCut =>
  r9 cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse++post) post ++
  l3 cell m60 guard d maxNext sz ls pz ws post (a::pre) (Nat.lor preCut (c8 d a))
def g5 (cell m60 guard:ℕ) (nk:ℕ) (st0:J):List J :=
 let sz:=x3 st0.ws
 let maxNext:=Nat.succ nk
 if Nat.beq sz (Nat.succ maxNext) then
  if Nat.beq (b5 false st0.ws) m60 then h8 cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 else []
 else
  h8 cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 ++
  l3 cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0
lemma D5 {α:Type} (c:Bool) (l:List α) (f:α->Bool) :
  (if c=true then l else []).any f=(c&&l.any f):=by
 cases c <;> simp
theorem K0 (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a b:E) (pmCut:ℕ) (pre mid post:List E) (isOr:Bool) :
  u6 cell m60 guard ls pz next ws a b pmCut pre mid post isOr =
   (g3 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a b a.s0 b.s0 pmCut (g6 pre mid post) post isOr).any
    (fun s=>next s.ls s.pz s.ws):=by
 unfold u6 L4 L2 g3 g6
 simp only [q6,g0,E6,M6,j3,Bool.false_and]
 have hble0:Nat.ble (Nat.sub (Nat.succ maxNext) 1) maxNext=true:=by
  rw [Nat.ble_eq];change maxNext.succ - 1 ≤ maxNext;omega
 have hble1:Nat.ble (Nat.succ maxNext) maxNext=false:=by
  cases h:Nat.ble (Nat.succ maxNext) maxNext
  . rfl
  . have:=Nat.ble_eq.mp h;omega
 have hble2:Nat.ble (Nat.succ (Nat.succ maxNext)) maxNext=false:=by
  cases h:Nat.ble (Nat.succ (Nat.succ maxNext)) maxNext
  . rfl
  . have:=Nat.ble_eq.mp h;omega
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true,hble0,hble1,hble2,
  Bool.true_and,Bool.false_and,List.append_nil]
 . cases j6 ls a.tt b.tt (Nat.land a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases g2 cell (Nat.land a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
         cases Nat.beq (Nat.lor (Nat.lor pmCut (b5 false post)) (Nat.land (Nat.land a.lo b.lo) (Nat.xor (Nat.land a.lo b.lo) (Nat.land a.hi b.hi)))) m60 <;> simp
 . cases j6 ls a.tt b.tt (Nat.lor a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases g2 cell (Nat.lor a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
         cases Nat.beq (Nat.lor (Nat.lor pmCut (b5 false post)) (Nat.land (Nat.lor a.lo b.lo) (Nat.xor (Nat.lor a.lo b.lo) (Nat.lor a.hi b.hi)))) m60 <;> simp
theorem Ev (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a:E) (pre:List E) :
  ∀ rem mid pmCut,
   y8 cell m60 guard ls pz next ws a pre rem mid pmCut =
    (j1 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a a.s0 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) (y8 cell m60 guard ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s0)) true
    (u6 cell m60 guard ls pz next ws a b pmCut pre mid post true))
   true
   (u6 cell m60 guard ls pz next ws a b pmCut pre mid post false)=_
  rw [g0,g0,ih,K0 cell m60 guard maxNext,K0 cell m60 guard maxNext]
  simp only [j1,c8,List.any_append]
  cases (g3 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a b a.s0 b.s0 pmCut (g6 pre mid post) post false).any (fun s=>next s.ls s.pz s.ws) <;>
  cases (g3 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a b a.s0 b.s0 pmCut (g6 pre mid post) post true).any (fun s=>next s.ls s.pz s.ws) <;> simp
theorem Ew (cell m60 guard maxNext ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) :
  ∀ rem pre preCut,
   D4 cell m60 guard ls pz next ws rem pre preCut =
    (h8 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws rem pre preCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a rest ih =>
  intro pre preCut
  change Bool.rec (motive:=fun _=>Bool)
   (D4 cell m60 guard ls pz next ws rest (a::pre) (Nat.lor preCut a.s0)) true
   (y8 cell m60 guard ls pz next ws a pre rest [] preCut)=_
  rw [g0,ih,Ev cell m60 guard maxNext]
  simp only [h8,c8,List.any_append]
  cases (j1 cell m60 guard false maxNext (Nat.succ maxNext) ls pz ws a a.s0 pre rest [] preCut).any (fun s=>next s.ls s.pz s.ws) <;> simp
theorem M3 (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a b:E) (pmCut:ℕ) (pre mid post:List E) (isOr:Bool) :
  v2 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post isOr =
   (g3 cell m60 guard true maxNext sz ls pz ws a b a.s1 b.s1 pmCut (g6 pre mid post) post isOr).any
    (fun s=>next s.ls s.pz s.ws):=by
 unfold v2 Q2 Q1 g3 g6
 simp only [q6,g0,E6,h6,L6,M7,Bool.true_and]
 have hd:∀ (b1:Bool) (c:Bool),(if b1=true then c else false)=(b1&&c):=by
  intro b1 c;cases b1 <;> simp
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
 . cases j6 ls a.tt b.tt (Nat.land a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases g2 cell (Nat.land a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
          D5,hd,Bool.and_assoc]
 . cases j6 ls a.tt b.tt (Nat.lor a.tt b.tt)
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
       cases g2 cell (Nat.lor a.tt b.tt) ws
       . simp
       . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
          D5,hd,Bool.and_assoc]
theorem Ki (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a:E) (pre:List E) :
  ∀ rem mid pmCut,
   z7 cell m60 guard maxNext sz ls pz next ws a pre rem mid pmCut =
    (j1 cell m60 guard true maxNext sz ls pz ws a a.s1 pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) (z7 cell m60 guard maxNext sz ls pz next ws a pre post (b::mid) (Nat.lor pmCut b.s1)) true
    (v2 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post true))
   true
   (v2 cell m60 guard maxNext sz ls pz next ws a b pmCut pre mid post false)=_
  rw [g0,g0,ih,M3,M3]
  simp only [j1,c8,List.any_append]
  cases (g3 cell m60 guard true maxNext sz ls pz ws a b a.s1 b.s1 pmCut (g6 pre mid post) post false).any (fun s=>next s.ls s.pz s.ws) <;>
  cases (g3 cell m60 guard true maxNext sz ls pz ws a b a.s1 b.s1 pmCut (g6 pre mid post) post true).any (fun s=>next s.ls s.pz s.ws) <;> simp
theorem Kj (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) :
  ∀ rem pre preCut,
   E2 cell m60 guard maxNext sz ls pz next ws rem pre preCut =
    (h8 cell m60 guard true maxNext sz ls pz ws rem pre preCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a rest ih =>
  intro pre preCut
  change Bool.rec (motive:=fun _=>Bool)
   (E2 cell m60 guard maxNext sz ls pz next ws rest (a::pre) (Nat.lor preCut a.s1)) true
   (z7 cell m60 guard maxNext sz ls pz next ws a pre rest [] preCut)=_
  rw [g0,ih,Ki]
  simp only [h8,c8,List.any_append]
  cases (j1 cell m60 guard true maxNext sz ls pz ws a a.s1 pre rest [] preCut).any (fun s=>next s.ls s.pz s.ws) <;> simp
theorem Vk (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) (a:E) (preCut:ℕ) (pre post:List E) :
  B7 cell m60 guard maxNext sz ls pz next ws a preCut pre post =
   (r9 cell m60 guard true maxNext sz ls pz ws a preCut (pre.reverse++post) post).any
    (fun s=>next s.ls s.pz s.ws):=by
 unfold B7 S8 S7 r9
 simp only [q6,g0,E6,h6,L6,M7,Bool.true_and]
 have hd:∀ (b1:Bool) (c:Bool),(if b1=true then c else false)=(b1&&c):=by
  intro b1 c;cases b1 <;> simp
 cases t1 ls a.tt (Nat.xor cell a.tt)
 . simp
 . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
   cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases g2 cell (Nat.xor cell a.tt) ws
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,D5,hd,Bool.and_assoc]
theorem Vj (cell m60 guard maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List E->Bool)
  (ws:List E) :
  ∀ rem pre preCut,
   G3 cell m60 guard maxNext sz ls pz next ws rem pre preCut =
    (l3 cell m60 guard true maxNext sz ls pz ws rem pre preCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a post ih =>
  intro pre preCut
  change Bool.rec (motive:=fun _=>Bool)
   (G3 cell m60 guard maxNext sz ls pz next ws post (a::pre) (Nat.lor preCut a.s1)) true
   (B7 cell m60 guard maxNext sz ls pz next ws a preCut pre post)=_
  rw [g0,ih,Vk]
  simp only [l3,c8,List.any_append]
  cases (r9 cell m60 guard true maxNext sz ls pz ws a preCut (pre.reverse++post) post).any (fun s=>next s.ls s.pz s.ws) <;> simp
theorem N2 (cell target m60 guard:ℕ) (nk:ℕ) (next:ℕ->ℕ->List E->Bool) (st0:J) :
  x2 cell target m60 guard nk next st0.ls st0.pz st0.ws =
   (g4 target st0.ws||(g5 cell m60 guard nk st0).any (fun s=>next s.ls s.pz s.ws)):=by
 unfold x2 g5
 simp only [q6,h6,g0,Kj,Vj,M6]
 congr 1
 cases hsz:Nat.beq (x3 st0.ws) (Nat.succ (Nat.succ nk))
 . simp [List.any_append]
 . simp only [↓reduceIte]
   cases Nat.beq (b5 false st0.ws) m60
   . simp
   . simp only [↓reduceIte]
     rw [Nat.beq_eq.mp hsz]
     exact Ew cell m60 guard (Nat.succ nk) st0.ls st0.pz next st0.ws st0.ws [] 0
theorem Fe (cell target ngoal m60 guard k:ℕ) (L:List J)
  (h1:L.all (fun s=>!g4 target s.ws)=true)
  (h2:(L.flatMap (g5 cell m60 guard (k+2))).all
   (fun s=>!Y cell target ngoal m60 guard (k+2) s.ls s.pz s.ws)=true) :
  L.all (fun s=>!Y cell target ngoal m60 guard (k+3) s.ls s.pz s.ws)=true:=by
 rw [List.all_eq_true];intro s hs
 change !x2 cell target m60 guard (k+2) (Y cell target ngoal m60 guard (k+2)) s.ls s.pz s.ws=true
 rw [N2]
 have hng:g4 target s.ws=false:=by simpa using List.all_eq_true.mp h1 s hs
 rw [hng,Bool.false_or,Bool.not_eq_true']
 cases h:(g5 cell m60 guard (k+2) s).any (fun c=>Y cell target ngoal m60 guard (k+2) c.ls c.pz c.ws)
 . rfl
 . exfalso
   obtain ⟨c,hc,hnc⟩:=List.any_eq_true.mp h
   have hm:c ∈ L.flatMap (g5 cell m60 guard (k+2)):=List.mem_flatMap.mpr ⟨s,hs,hc⟩
   have:=List.all_eq_true.mp h2 c hm
   simp [hnc] at this
def V (ws:List E):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun x _ ih=>Nat.add x.c ih) ws
def a2 (m60 guard binit k:ℕ) (l:List E):Bool :=
 !l.isEmpty&&Nat.ble l.length (k+1) &&
 Nat.beq (Nat.land (Nat.sub binit (V l)) guard) guard &&
 Nat.beq (b5 (!Nat.beq l.length (k+1)) l) m60 &&
 (if Nat.beq l.length k then u7 m60 l else true)
end FastEval
section Soundness
def x0 (x L:ℕ) (P:ℕ->Prop):Prop :=
 x < 64^L/\∀ l < L,a7 x l ≤ 1/\(a7 x l=1->P l)
structure b9 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:E):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=e9 pairs w.tt
 hhi:w.hi=f6 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha:x0 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:x0 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
lemma k5 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:b9 M pairs lanes w) :
  x0 w.c lanes.length (fun l=>c6 (lanes.getD l (0,0)).1 w.tt=true):=by
 refine ⟨hw.hc ▸ r6 hw.ha.1 hw.hb.1,fun l hl=>?_⟩
 rw [hw.hc,w8]
 have ⟨ha1,haP⟩:=hw.ha.2 l hl
 have ⟨hb1,hbP⟩:=hw.hb.2 l hl
 obtain ⟨h1,h2⟩:=E3 ha1 hb1
 refine ⟨h1,fun he=>(i3 _ _).mpr ?_⟩
 rcases h2 he with ha | hb
 . exact Or.inl (haP ha)
 . exact Or.inr (hbP hb)
lemma u3 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:b9 M pairs lanes w) (r:ℕ) :
  w.s0.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1&&!w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs0,hw.hs1,hw.hlo,hw.hhi,Nat.testBit_land,Nat.testBit_xor,i5,i4]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma y6 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:b9 M pairs lanes w) (r:ℕ) :
  (w.hi&&&w.s1).testBit r=if h:r < pairs.length then (!w.tt.testBit pairs[r].1&&w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_land,Nat.testBit_xor,i5,i4]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma w4 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (hw:b9 M pairs lanes w) (r:ℕ) :
  w.s1.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,i5,i4]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma Rh {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:E}
  (ha:b9 M pairs lanes a) (hb:b9 M pairs lanes b) :
  let tt:=a.tt&&&b.tt
  let lo:=a.lo&&&b.lo
  let hi:=a.hi&&&b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let xa:=a.a|||b.a
  let xb:=a.b&&&b.b
  b9 M pairs lanes ⟨tt,lo,hi,s0,s1,xa,xb,xa|||xb⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,?_,?_,rfl⟩
 . rw [h5,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Qh]
 . rw [ha.hhi,hb.hhi,Pv]
 . refine ⟨r6 ha.ha.1 hb.ha.1,fun l hl=>?_⟩
   rw [w8]
   have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl
   obtain ⟨h1,h2⟩:=E3 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [h5]
   rcases h2 he with h | h
   . rw [uP h,Nat.zero_and]
   . rw [vP h,Nat.and_zero]
 . refine ⟨w1 ha.hb.1,fun l hl=>?_⟩
   rw [l9]
   have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl
   obtain ⟨h1,h2⟩:=D8 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [h5,uP (h2 he).1,vP (h2 he).2,Nat.and_self]
lemma Xh {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:E}
  (ha:b9 M pairs lanes a) (hb:b9 M pairs lanes b) :
  let tt:=a.tt|||b.tt
  let lo:=a.lo|||b.lo
  let hi:=a.hi|||b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let xa:=a.a&&&b.a
  let xb:=a.b|||b.b
  b9 M pairs lanes ⟨tt,lo,hi,s0,s1,xa,xb,xa|||xb⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,?_,?_,rfl⟩
 . rw [h7,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Sf]
 . rw [ha.hhi,hb.hhi,Se]
 . refine ⟨w1 ha.ha.1,fun l hl=>?_⟩
   rw [l9]
   have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl
   obtain ⟨h1,h2⟩:=D8 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [h7,uP (h2 he).1,vP (h2 he).2];rfl
 . refine ⟨r6 ha.hb.1 hb.hb.1,fun l hl=>?_⟩
   rw [w8]
   have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl
   obtain ⟨h1,h2⟩:=E3 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [h7]
   rcases h2 he with h | h
   . rw [uP h,Nat.or_comm,m0 (by rw [Nat.and_assoc,Nat.and_self])]
   . rw [vP h,m0 (by rw [Nat.and_assoc,Nat.and_self])]
lemma Ri {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a:E}
  (hM_p:∀ pq ∈ pairs,M.testBit pq.1=true/\M.testBit pq.2=true)
  (hL_sub:∀ p ∈ lanes,p.1&&&M=p.1)
  (ha:b9 M pairs lanes a) :
  let m60:=2^pairs.length - 1
  let lo:=m60^^^a.lo
  let hi:=m60^^^a.hi
  b9 M pairs lanes ⟨M^^^a.tt,lo,hi,a.hi&&&a.s1,a.s1,a.b,a.a,a.c⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
 . apply Nat.eq_of_testBit_eq;intro r
   have hsub:=congrArg (fun n=>n.testBit r) ha.sub
   simp only [Nat.testBit_land,Nat.testBit_xor] at hsub ⊢
   revert hsub;cases M.testBit r <;> cases a.tt.testBit r <;> simp
 . rw [ha.hlo,Qi (fun pq h=>(hM_p pq h).1)]
 . rw [ha.hhi,Pw (fun pq h=>(hM_p pq h).2)]
 . rw [ha.hs1]
   apply Nat.eq_of_testBit_eq;intro r
   simp only [Nat.testBit_xor]
   cases (2^pairs.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
 . rw [ha.hs1,ha.hlo,ha.hhi]
   apply Nat.eq_of_testBit_eq;intro r
   simp only [Nat.testBit_land,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,i5,i4]
   by_cases hr:r < pairs.length
   . simp only [hr,↓reduceDIte,decide_true]
     cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> rfl
   . simp [hr]
 . refine ⟨ha.hb.1,fun l hl=>?_⟩
   obtain ⟨h1,hP⟩:=ha.hb.2 l hl
   refine ⟨h1,fun he=>?_⟩
   have hmem:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [w7 (hL_sub _ hmem),hP he,Nat.xor_self]
 . refine ⟨ha.ha.1,fun l hl=>?_⟩
   obtain ⟨h1,hP⟩:=ha.ha.2 l hl
   refine ⟨h1,fun he=>?_⟩
   have hmem:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [w7 (hL_sub _ hmem),hP he,Nat.xor_zero]
 . rw [ha.hc,Nat.or_comm]
lemma Du {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:E}
  (ha:b9 M pairs lanes a) (hb:b9 M pairs lanes b) (isOr:Bool) :
  ∀ l < lanes.length,
   let za:=if isOr then a.a&&&b.a else a.a|||b.a
   let zb:=if isOr then a.b|||b.b else a.b&&&b.b
   let zc:=za|||zb
   a7 (a.c&&&b.c) l ≤ a7 zc l:=by
 intro l hl
 have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1
 have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1
 rw [ha.hc,hb.hc]
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true,l9,w8]
 . exact Ei h1 h2 h3 h4
 . exact Eq h1 h2 h3 h4
lemma Ps (M p q a b z:ℕ) (hz:z ∈ b7 M a b)
  (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only [b7,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Qn (M p q:ℕ) (hp:M.testBit p=true) (hq:M.testBit q=true)
  (a z:ℕ) (hz:z ∈ d3 M a) (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q:=by
 simp only [d3,Finset.mem_filter,Finset.mem_singleton] at hz
 rcases hz with ⟨rfl,_⟩
 revert hd;simp only [Nat.testBit_xor,hp,hq]
 cases a.testBit p <;> cases a.testBit q <;> simp
lemma w9 (M p q a b z:ℕ) (hz:z ∈ b7 M a b)
  (hd:z.testBit p=true/\z.testBit q=false) :
  (a.testBit p=true/\a.testBit q=false)\/(b.testBit p=true/\b.testBit q=false):=by
 simp only [b7,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Pa (M p q a b z:ℕ) (hz:z ∈ b7 M a b)
  (hd:z.testBit p=false/\z.testBit q=true) :
  (a.testBit p=false/\a.testBit q=true)\/(b.testBit p=false/\b.testBit q=true):=by
 simp only [b7,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma r4 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {zs:List ℕ} {ws:List E} (hwf:∀ w ∈ ws,b9 M pairs lanes w)
  (h:e1 (b7 M) (d3 M) target zs (ws.map E.tt).toFinset) :
  b5 true ws=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [D3,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr)
   have hgd:target.testBit pairs[r].1≠target.testBit pairs[r].2:=by simp [hpr.2.1,hpr.2.2.2]
   obtain ⟨t,ht,hd⟩:=Ds (fun w=>w.testBit pairs[r].1≠w.testBit pairs[r].2)
    hgd (Ps M pairs[r].1 pairs[r].2) (Qn M pairs[r].1 pairs[r].2 hpr.1 hpr.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s1.testBit r=true
   rw [w4 (hwf w hw)];simp [hr,hd]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(c8 true w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp h1
     change w.s1.testBit r=true at hwr
     rw [w4 (hwf w hw)] at hwr;simp [hr] at hwr
lemma u4 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k:ℕ} {zs:List ℕ} {ws:List E} (hnd:(ws.map E.tt).Nodup)
  (hwf:∀ w ∈ ws,b9 M pairs lanes w)
  (h:e1 (b7 M) (d3 M) target zs (ws.map E.tt).toFinset)
  (hle:zs.length ≤ k) (hc:ws.length=k+1) :
  b5 false ws=2^pairs.length - 1:=by
 have hcard_le:=l8 h
 rw [List.toFinset_card_of_nodup hnd,List.length_map,hc] at hcard_le
 have hzeq:zs.length=k:=by omega
 apply Nat.eq_of_testBit_eq;intro r
 rw [D3,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr)
   have hgd:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨hpr.2.1,hpr.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=C9 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    hgd (w9 M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup hnd,List.length_map,hc,hzeq])
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s0.testBit r=true
   rw [u3 (hwf w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(c8 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp h1
     change w.s0.testBit r=true at hwr
     rw [u3 (hwf w hw)] at hwr;simp [hr] at hwr
theorem Dn {M target:ℕ} {pairs:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false) :
  ∀ (zs:List ℕ) (s:Finset ℕ),e1 (b7 M) (d3 M) target zs s->s.card=zs.length ->
  ∃ R S:Finset ℕ,R ⊆ s/\S ⊆ s/\Disjoint R S /\
   ∀ r (hr:r < pairs.length),
    (∃ w ∈ R,w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false) \/
    (∃ w ∈ S,w.testBit pairs[r].1=false/\w.testBit pairs[r].2=true):=by
 intro zs;induction zs with
 | nil=>intro s h hc;change s={target} at h;simp [h] at hc
 | cons z zs ih =>
  intro s htr hc
  rcases htr with ⟨s',⟨A,rest,hok,hout,hs,rfl⟩,htl⟩
  have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
  have htcard:=l8 htl;rw [Finset.card_insert_of_notMem hzr] at htcard
  rcases hok with ⟨a,b,hab,rfl,hz⟩ | ⟨a,rfl,hz⟩
  . have hs':s=insert a (insert b rest):=by rw [hs];ext x;simp
    by_cases hreuse:a ∈ rest\/b ∈ rest
    . have hrc:rest.card ≥ zs.length:=by
       rw [hs'] at hc;simp only [List.length_cons] at hc
       rcases hreuse with ha' | hb'
       . rw [Finset.insert_comm,Finset.insert_eq_of_mem ha'] at hc
         have:=Finset.card_insert_le b rest;omega
       . rw [Finset.insert_eq_of_mem hb'] at hc
         have:=Finset.card_insert_le a rest;omega
      have ht_eq:(insert z rest).card=zs.length+1:=by
       rw [Finset.card_insert_of_notMem hzr];omega
      refine ⟨s,∅,Finset.Subset.refl _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun r hr=>?_⟩
      have hpr:=hp _ (List.getElem_mem hr)
      obtain ⟨w,hw,hd⟩:=C9 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
       ⟨hpr.2.1,hpr.2.2.2⟩ (w9 M pairs[r].1 pairs[r].2) htl ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      . rcases w9 M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
        . exact Or.inl ⟨a,hs' ▸ by simp,h1⟩
        . exact Or.inl ⟨b,hs' ▸ by simp,h2⟩
      . exact Or.inl ⟨w,hs' ▸ by simp [hw'],hd⟩
    . push Not at hreuse;obtain ⟨ha_nr,hb_nr⟩:=hreuse
      have hsc:s.card=rest.card+2:=by
       rw [hs',Finset.card_insert_of_notMem (by simp [hab,ha_nr]),Finset.card_insert_of_notMem hb_nr]
      have ht_eq:(insert z rest).card=zs.length:=by
       rw [Finset.card_insert_of_notMem hzr];simp only [List.length_cons] at hc;omega
      obtain ⟨R',S',hR',hS',hdisj,hcov⟩:=ih (insert z rest) htl ht_eq
      have hsubR:R'.erase z ⊆ rest:=fun u hu =>
       (Finset.mem_insert.mp (hR' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
      have hsubS:S'.erase z ⊆ rest:=fun u hu =>
       (Finset.mem_insert.mp (hS' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
      by_cases hzR:z ∈ R'
      . have hzS:z ∉ S':=Finset.disjoint_left.mp hdisj hzR
        have hSrest:S' ⊆ rest:=fun u hu=>(Finset.mem_insert.mp (hS' hu)).resolve_left (fun he=>hzS (he ▸ hu))
        refine ⟨insert a (insert b (R'.erase z)),S',
         hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubR),
         hSrest.trans (fun u hu=>hs' ▸ by simp [hu]),?_,fun r hr=>?_⟩
        . rw [Finset.disjoint_left];intro u hu huS
          rcases Finset.mem_insert.mp hu with rfl | hu1
          . exact ha_nr (hSrest huS)
          . rcases Finset.mem_insert.mp hu1 with rfl | hu2
            . exact hb_nr (hSrest huS)
            . exact Finset.disjoint_left.mp hdisj (Finset.mem_erase.mp hu2).2 huS
        . rcases hcov r hr with ⟨w,hw,hw0⟩ | ⟨w,hw,hwA⟩
          . by_cases hwz:w=z
            . subst hwz
              rcases w9 M pairs[r].1 pairs[r].2 a b w hz hw0 with h1 | h2
              . exact Or.inl ⟨a,by simp,h1⟩
              . exact Or.inl ⟨b,by simp,h2⟩
            . exact Or.inl ⟨w,by simp [hwz,hw],hw0⟩
          . exact Or.inr ⟨w,hw,hwA⟩
      . by_cases hzS:z ∈ S'
        . have hRrest:R' ⊆ rest:=fun u hu=>(Finset.mem_insert.mp (hR' hu)).resolve_left (fun he=>hzR (he ▸ hu))
          refine ⟨R',insert a (insert b (S'.erase z)),
           hRrest.trans (fun u hu=>hs' ▸ by simp [hu]),
           hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubS),?_,fun r hr=>?_⟩
          . rw [Finset.disjoint_right];intro u hu huR
            rcases Finset.mem_insert.mp hu with rfl | hu1
            . exact ha_nr (hRrest huR)
            . rcases Finset.mem_insert.mp hu1 with rfl | hu2
              . exact hb_nr (hRrest huR)
              . exact Finset.disjoint_right.mp hdisj (Finset.mem_erase.mp hu2).2 huR
          . rcases hcov r hr with ⟨w,hw,hw0⟩ | ⟨w,hw,hwA⟩
            . exact Or.inl ⟨w,hw,hw0⟩
            . by_cases hwz:w=z
              . subst hwz
                rcases Pa M pairs[r].1 pairs[r].2 a b w hz hwA with h1 | h2
                . exact Or.inr ⟨a,by simp,h1⟩
                . exact Or.inr ⟨b,by simp,h2⟩
              . exact Or.inr ⟨w,by simp [hwz,hw],hwA⟩
        . have hRrest:R' ⊆ rest:=fun u hu=>(Finset.mem_insert.mp (hR' hu)).resolve_left (fun he=>hzR (he ▸ hu))
          have hSrest:S' ⊆ rest:=fun u hu=>(Finset.mem_insert.mp (hS' hu)).resolve_left (fun he=>hzS (he ▸ hu))
          exact ⟨R',S',hRrest.trans (fun u hu=>hs' ▸ by simp [hu]),hSrest.trans (fun u hu=>hs' ▸ by simp [hu]),hdisj,hcov⟩
  . have hs':s=insert a rest:=by rw [hs];ext x;simp
    have ha_nr:a ∉ rest:=by
     intro hm;rw [hs',Finset.insert_eq_of_mem hm] at hc;simp only [List.length_cons] at hc;omega
    have hsc:s.card=rest.card+1:=by rw [hs',Finset.card_insert_of_notMem ha_nr]
    have ht_eq:(insert z rest).card=zs.length+1:=by
     rw [Finset.card_insert_of_notMem hzr];simp only [List.length_cons] at hc;omega
    have hzeq:z=M^^^a:=Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1
    refine ⟨rest,{a},fun u hu=>hs' ▸ by simp [hu],Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
     Finset.disjoint_singleton_right.mpr ha_nr,fun r hr=>?_⟩
    have hpr:=hp _ (List.getElem_mem hr)
    obtain ⟨w,hw,hd⟩:=C9 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
     ⟨hpr.2.1,hpr.2.2.2⟩ (w9 M pairs[r].1 pairs[r].2) htl ht_eq
    rcases Finset.mem_insert.mp hw with rfl | hw'
    . right;refine ⟨a,Finset.mem_singleton_self _,?_⟩
      rw [hzeq,Nat.testBit_xor,Nat.testBit_xor,hpr.1,hpr.2.2.1] at hd
      cases ha1:a.testBit pairs[r].1 <;> cases ha2:a.testBit pairs[r].2 <;> simp_all
    . exact Or.inl ⟨w,hw',hd⟩
lemma z4 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (rest:List E) (hwf:∀ w ∈ rest,b9 M pairs lanes w)
  (R S:Finset ℕ) (b8 sA:ℕ)
  (hR:R ⊆ (rest.map E.tt).toFinset) (hS:S ⊆ (rest.map E.tt).toFinset)
  (hcov:∀ r (hr:r < pairs.length),b8.testBit r=true\/sA.testBit r=true \/
   (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
   (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true))
  (hhi:∀ r,pairs.length ≤ r->b8.testBit r=false/\sA.testBit r=false) :
  Nat.beq (Nat.lor (Nat.lor b8 sA) (b5 true rest)) (2^pairs.length - 1)=true:=by
 rw [Nat.beq_eq,d5,d5]
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_lor,Nat.testBit_lor,D3,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,Bool.or_eq_true]
   rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
   . exact Or.inl (Or.inl h1)
   . exact Or.inl (Or.inr h2)
   . right;rw [List.any_eq_true]
     obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu))
     refine ⟨w,hw,?_⟩
     change w.s1.testBit r=true;rw [w4 (hwf w hw)];simp [hr,hu1,hu2]
   . right;rw [List.any_eq_true]
     obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu))
     refine ⟨w,hw,?_⟩
     change w.s1.testBit r=true;rw [w4 (hwf w hw)];simp [hr,hu1,hu2]
 . simp only [hr,decide_false]
   have ⟨h1,h2⟩:=hhi r (Nat.le_of_not_lt hr)
   have h3:rest.any (fun w=>(c8 true w).testBit r)=false:=by
    cases hq:rest.any (fun w=>(c8 true w).testBit r)
    . rfl
    . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp hq
      change w.s1.testBit r=true at hwr
      rw [w4 (hwf w hw)] at hwr;simp [hr] at hwr
   simp [h1,h2,h3]
lemma Dp {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} :
  ∀ (ws:List E),(ws.map E.tt).Nodup->(∀ w ∈ ws,b9 M pairs lanes w) ->
  ∀ (R S:Finset ℕ) (b8 sA:ℕ),
   R ⊆ (ws.map E.tt).toFinset->S ⊆ (ws.map E.tt).toFinset->Disjoint R S ->
   (∀ r (hr:r < pairs.length),b8.testBit r=true\/sA.testBit r=true \/
    (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
    (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true)) ->
   (∀ r,pairs.length ≤ r->b8.testBit r=false/\sA.testBit r=false) ->
   u5 (2^pairs.length - 1) ws b8 sA=true:=by
 intro ws;induction ws with
 | nil =>
  intro _ _ R S b8 sA hR hS _ hcov hhi
  have hR0:R=∅:=Finset.subset_empty.mp (by simpa using hR)
  have hS0:S=∅:=Finset.subset_empty.mp (by simpa using hS)
  subst hR0 hS0
  change Nat.beq (Nat.lor b8 sA) (2^pairs.length - 1)=true
  rw [Nat.beq_eq,d5];apply Nat.eq_of_testBit_eq;intro r
  rw [Nat.testBit_lor,Nat.testBit_two_pow_sub_one]
  by_cases hr:r < pairs.length
  . simp only [hr,decide_true,Bool.or_eq_true]
    rcases hcov r hr with h1 | h2 | ⟨_,hw,_⟩ | ⟨_,hw,_⟩
    . exact Or.inl h1
    . exact Or.inr h2
    . simp at hw
    . simp at hw
  . simp only [hr,decide_false]
    have ⟨h1,h2⟩:=hhi r (Nat.le_of_not_lt hr);simp [h1,h2]
 | cons w rest ih =>
  intro hnd hwf R S b8 sA hR hS hdisj hcov hhi
  have hnd':w.tt ∉ rest.map E.tt/\(rest.map E.tt).Nodup:=List.nodup_cons.mp hnd
  have hwf_w:=hwf w (by simp)
  have hwf_r:∀ x ∈ rest,b9 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  change (y1 (Nat.land w.hi w.s1) (fun wA=>y1 (b5 true rest) (fun suf =>
   fun b8 sA=>Bool.rec (c9 (Nat.lor b8 w.s0) (fun f8=>c9 (Nat.lor sA wA) (fun s1 =>
    Bool.rec (Bool.rec (d6
     (Bool.rec false (u5 (2^pairs.length - 1) rest f8 sA) (Nat.beq (Nat.lor (Nat.lor f8 sA) suf) (2^pairs.length - 1)))
     (Bool.rec false (u5 (2^pairs.length - 1) rest b8 s1) (Nat.beq (Nat.lor (Nat.lor b8 s1) suf) (2^pairs.length - 1))))
     (Bool.rec false (u5 (2^pairs.length - 1) rest f8 sA) (Nat.beq (Nat.lor (Nat.lor f8 sA) suf) (2^pairs.length - 1)))
     (Nat.beq s1 sA))
     (Bool.rec false (u5 (2^pairs.length - 1) rest b8 s1) (Nat.beq (Nat.lor (Nat.lor b8 s1) suf) (2^pairs.length - 1)))
     (Nat.beq f8 b8))))
    true (Nat.beq (Nat.lor b8 sA) (2^pairs.length - 1))))) b8 sA=true
  simp only [Zu,q6,g0]
  by_cases hdone:Nat.beq (Nat.lor b8 sA) (2^pairs.length - 1)=true
  . simp only [hdone,↓reduceIte]
  . simp only [hdone,Bool.false_eq_true,↓reduceIte]
    have hsub_er:∀ (A:Finset ℕ),A ⊆ ((w::rest).map E.tt).toFinset->A.erase w.tt ⊆ (rest.map E.tt).toFinset:=by
     intro A hA u hu
     have hu':=Finset.mem_erase.mp hu
     have hm:=List.mem_toFinset.mp (hA hu'.2)
     exact List.mem_toFinset.mpr ((List.mem_cons.mp hm).resolve_left hu'.1)
    have hhi_r1:∀ r,pairs.length ≤ r->(Nat.lor b8 w.s0).testBit r=false/\sA.testBit r=false:=by
     intro r hr;have ⟨h1,h2⟩:=hhi r hr
     have hlt:¬ r < pairs.length:=by omega
     rw [d5,Nat.testBit_lor,u3 hwf_w];simp [h1,h2,hlt]
    have hhi_s1:∀ r,pairs.length ≤ r->b8.testBit r=false/\(Nat.lor sA (Nat.land w.hi w.s1)).testBit r=false:=by
     intro r hr;have ⟨h1,h2⟩:=hhi r hr
     have hlt:¬ r < pairs.length:=by omega
     rw [d5,Nat.testBit_lor,e2,y6 hwf_w];simp [h1,h2,hlt]
    have hcov_R:w.tt ∉ S->∀ r (hr:r < pairs.length),(Nat.lor b8 w.s0).testBit r=true\/sA.testBit r=true \/
      (∃ u ∈ R.erase w.tt,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
      (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
     intro hwS r hr
     rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
     . left;rw [d5,Nat.testBit_lor,h1];rfl
     . right;left;exact h2
     . by_cases huw:u=w.tt
       . subst huw;left;rw [d5,Nat.testBit_lor,u3 hwf_w];simp [hr,hu1,hu2]
       . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
     . right;right;right;exact ⟨u,hu,hu1,hu2⟩
    have hcov_S:w.tt ∉ R->∀ r (hr:r < pairs.length),b8.testBit r=true\/(Nat.lor sA (Nat.land w.hi w.s1)).testBit r=true \/
      (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
      (∃ u ∈ S.erase w.tt,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
     intro hwR r hr
     rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
     . left;exact h1
     . right;left;rw [d5,Nat.testBit_lor,h2];rfl
     . right;right;left;exact ⟨u,hu,hu1,hu2⟩
     . by_cases huw:u=w.tt
       . subst huw;right;left;rw [d5,Nat.testBit_lor,e2,y6 hwf_w];simp [hr,hu1,hu2]
       . right;right;right;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
    by_cases hr1:Nat.beq (Nat.lor b8 w.s0) b8=true
    . simp only [hr1,↓reduceIte]
      have heq_r:Nat.lor b8 w.s0=b8:=Nat.beq_eq.mp hr1
      have hcov':∀ r (hr:r < pairs.length),b8.testBit r=true\/(Nat.lor sA (Nat.land w.hi w.s1)).testBit r=true \/
        (∃ u ∈ R.erase w.tt,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
        (∃ u ∈ S.erase w.tt,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
       intro r hr
       rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
       . left;exact h1
       . right;left;rw [d5,Nat.testBit_lor,h2];rfl
       . by_cases huw:u=w.tt
         . subst huw;left;rw [← heq_r,d5,Nat.testBit_lor,u3 hwf_w];simp [hr,hu1,hu2]
         . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
       . by_cases huw:u=w.tt
         . subst huw;right;left;rw [d5,Nat.testBit_lor,e2,y6 hwf_w];simp [hr,hu1,hu2]
         . right;right;right;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
      have hsuf:=z4 rest hwf_r (R.erase w.tt) (S.erase w.tt) b8 (Nat.lor sA (Nat.land w.hi w.s1))
       (hsub_er R hR) (hsub_er S hS) hcov' hhi_s1
      simp only [hsuf,↓reduceIte]
      exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) b8 (Nat.lor sA (Nat.land w.hi w.s1))
       (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_s1
    . simp only [hr1,Bool.false_eq_true,↓reduceIte]
      by_cases hs1:Nat.beq (Nat.lor sA (Nat.land w.hi w.s1)) sA=true
      . simp only [hs1,↓reduceIte]
        have heq_s:Nat.lor sA (Nat.land w.hi w.s1)=sA:=Nat.beq_eq.mp hs1
        have hcov':∀ r (hr:r < pairs.length),(Nat.lor b8 w.s0).testBit r=true\/sA.testBit r=true \/
          (∃ u ∈ R.erase w.tt,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
          (∃ u ∈ S.erase w.tt,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
         intro r hr
         rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
         . left;rw [d5,Nat.testBit_lor,h1];rfl
         . right;left;exact h2
         . by_cases huw:u=w.tt
           . subst huw;left;rw [d5,Nat.testBit_lor,u3 hwf_w];simp [hr,hu1,hu2]
           . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
         . by_cases huw:u=w.tt
           . subst huw;right;left;rw [← heq_s,d5,Nat.testBit_lor,e2,y6 hwf_w];simp [hr,hu1,hu2]
           . right;right;right;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
        have hsuf:=z4 rest hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor b8 w.s0) sA
         (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
        simp only [hsuf,↓reduceIte]
        exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor b8 w.s0) sA
         (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
      . simp only [hs1,Bool.false_eq_true,↓reduceIte,h6,Bool.or_eq_true]
        by_cases hwS:w.tt ∈ S
        . right
          have hwR:w.tt ∉ R:=Finset.disjoint_right.mp hdisj hwS
          have hRrest:R ⊆ (rest.map E.tt).toFinset:=fun u hu =>
           List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he=>hwR (he ▸ hu)))
          have hsuf:=z4 rest hwf_r R (S.erase w.tt) b8 (Nat.lor sA (Nat.land w.hi w.s1)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
          simp only [hsuf,↓reduceIte]
          exact ih hnd'.2 hwf_r R (S.erase w.tt) b8 (Nat.lor sA (Nat.land w.hi w.s1))
           hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
        . left
          have hSrest:S ⊆ (rest.map E.tt).toFinset:=fun u hu =>
           List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he=>hwS (he ▸ hu)))
          have hsuf:=z4 rest hwf_r (R.erase w.tt) S (Nat.lor b8 w.s0) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
          simp only [hsuf,↓reduceIte]
          exact ih hnd'.2 hwf_r (R.erase w.tt) S (Nat.lor b8 w.s0) sA
           (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1
lemma C8 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k:ℕ} {zs:List ℕ} {ws:List E} (hnd:(ws.map E.tt).Nodup)
  (hwf:∀ w ∈ ws,b9 M pairs lanes w)
  (h:e1 (b7 M) (d3 M) target zs (ws.map E.tt).toFinset)
  (hle:zs.length ≤ k) (hc:ws.length=k) :
  u7 (2^pairs.length - 1) ws=true:=by
 unfold u7;rw [g0]
 by_cases h0:Nat.beq (b5 false ws) (2^pairs.length - 1)=true
 . simp only [h0,↓reduceIte]
 . simp only [h0,Bool.false_eq_true,↓reduceIte]
   have hcard_le:=l8 h
   rw [List.toFinset_card_of_nodup hnd,List.length_map,hc] at hcard_le
   by_cases htight:zs.length+1=k
   . exfalso
     have hcut0:=u4 hp hnd hwf h (Nat.le_refl _) (by omega)
     simp [hcut0] at h0
   . have hzeq:zs.length=k:=by omega
     obtain ⟨R,S,hR,hS,hdisj,hcov⟩ :=
      Dn hp zs (ws.map E.tt).toFinset h (by rw [List.toFinset_card_of_nodup hnd,List.length_map,hc,hzeq])
     exact Dp ws hnd hwf R S 0 0 hR hS hdisj
      (fun r hr=>Or.inr (Or.inr (hcov r hr))) (fun _ _=>⟨by simp,by simp⟩)
lemma J1 {M target:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup)
  (h:e1 (b7 M) (d3 M) target zs (ws.map E.tt).toFinset) (hle:zs.length ≤ 1) :
  j5 target (M^^^target) ws=true:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=y5 hnd h
  simp [j5,h6,ha]
 | cons z zs =>
  have hz0:zs=[]:=List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hle;omega)
  subst hz0
  rcases h with ⟨s',⟨A,rest,hok,hout,hs,rfl⟩,htl⟩
  change insert z rest={target} at htl
  have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
  have hr0:rest=∅:=by
   have hc:=congrArg Finset.card htl
   rw [Finset.card_insert_of_notMem hzr,Finset.card_singleton] at hc
   exact Finset.card_eq_zero.mp (by omega)
  subst hr0
  have hzg:z=target:=Finset.singleton_injective (by simpa using htl)
  subst hzg
  rcases hok with ⟨a,b,hab,rfl,hz⟩ | ⟨a,rfl,hz⟩
  . have hs':(ws.map E.tt).toFinset={a,b}:=by simpa using hs
    have hlen:ws.length=2:=by
     rw [← List.length_map E.tt,← List.toFinset_card_of_nodup hnd,hs',Finset.card_pair hab]
    match ws,hlen,hs' with
    | [x,y],_,hs' =>
     have hxy_fs:({x.tt,y.tt}:Finset ℕ)={a,b}:=by simpa using hs'
     have hxy:(x.tt=a/\y.tt=b)\/(x.tt=b/\y.tt=a):=by
      have hx:x.tt ∈ ({a,b}:Finset ℕ):=hxy_fs ▸ by simp
      have hy:y.tt ∈ ({a,b}:Finset ℕ):=hxy_fs ▸ by simp
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
      have hne:x.tt≠y.tt:=by simpa using (List.nodup_cons.mp hnd).1
      rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;>
       first | exact absurd (h1.trans h2.symm) hne | exact Or.inl ⟨h1,h2⟩ | exact Or.inr ⟨h1,h2⟩
     simp only [b7,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
     rcases hxy with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . rcases hz.1 with he | he <;> simp [j5,h6,h1,h2,← he]
     . rcases hz.1 with he | he
       . simp only [j5,h6,Bool.or_eq_true,Nat.beq_eq,e2];left;rw [h1,h2,Nat.and_comm,← he]
       . simp only [j5,h6,Bool.or_eq_true,Nat.beq_eq,d5];right;rw [h1,h2,Nat.or_comm,← he]
  . have hs':(ws.map E.tt).toFinset={a}:=by simpa using hs
    obtain ⟨x,rfl,hx⟩:=y5 hnd hs'
    simp only [d3,Finset.mem_filter,Finset.mem_singleton] at hz
    have hae:a=M^^^z:=by
     have:=congrArg (M^^^·) hz.1;simpa [← Nat.xor_assoc] using this.symm
    simp [j5,h6,hx,hae]
lemma Eo {M target:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup) (hsub:∀ w ∈ ws,w.tt&&&M=w.tt) (ht0:target≠0) (ht1:target≠M)
  (h:e1 (b7 M) (d3 M) target zs (ws.map E.tt).toFinset) (hle:zs.length ≤ 2) :
  t0 M target (M^^^target) ws=true:=by
 have hcomp_and_or:∀ a:ℕ,a&&&M=a->(M^^^a)&&&a=0/\(M^^^a)|||a=M:=by
  intro a ha;constructor
  . apply Nat.eq_of_testBit_eq;intro r
    have hr:=congrArg (fun n=>n.testBit r) ha
    simp only [Nat.testBit_land,Nat.testBit_xor,Nat.zero_testBit] at hr ⊢
    revert hr;cases M.testBit r <;> cases a.testBit r <;> simp
  . apply Nat.eq_of_testBit_eq;intro r
    have hr:=congrArg (fun n=>n.testBit r) ha
    simp only [Nat.testBit_land,Nat.testBit_lor,Nat.testBit_xor] at hr ⊢
    revert hr;cases M.testBit r <;> cases a.testBit r <;> simp
 by_cases h1:zs.length ≤ 1
 . have hr1:=J1 hnd h h1
   cases ws with
   | nil=>simp [j5] at hr1
   | cons a t =>
    cases t with
    | nil=>simpa [t0,j5] using hr1
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only [j5,h6,Bool.or_eq_true,Nat.beq_eq] at hr1
      simp only [t0,q6,h6,Bool.or_eq_true,Nat.beq_eq]
      rcases hr1 with h | h
      . right;right;left;exact h
      . right;right;right;left;exact h
     | cons _ _=>simp [j5] at hr1
 . have hlen2:zs.length=2:=by omega
   have hcard_ws:=l8 h
   rw [List.toFinset_card_of_nodup hnd,List.length_map,hlen2] at hcard_ws
   match zs,hlen2 with
   | [z1,z2],_ =>
    rcases h with ⟨s1,⟨A1,rest1,hok1,hout1,hs0,rfl⟩,⟨e7,⟨A2,rest2,hok2,hout2,hs1,rfl⟩,htl⟩⟩
    change insert z2 rest2={target} at htl
    have hzr2:z2 ∉ rest2:=fun hm=>hout2 (hs1 ▸ Finset.mem_union_right _ hm)
    have hr20:rest2=∅:=by
     have hc:=congrArg Finset.card htl
     rw [Finset.card_insert_of_notMem hzr2,Finset.card_singleton] at hc
     exact Finset.card_eq_zero.mp (by omega)
    subst hr20
    have hz2g:z2=target:=Finset.singleton_injective (by simpa using htl)
    subst z2
    have hs1':insert z1 rest1=A2:=by simpa using hs1
    have hzr1:z1 ∉ rest1:=fun hm=>hout1 (hs0 ▸ Finset.mem_union_right _ hm)
    have hws_ne:ws≠[]:=by
     intro he;subst he;simp only [List.map_nil,List.toFinset_nil] at hs0
     rcases hok1 with ⟨a,_,_,rfl,_⟩ | ⟨a,rfl,_⟩ <;>
      exact absurd (hs0 ▸ Finset.mem_union_left _ (by simp):a ∈ (∅:Finset ℕ)) (Finset.notMem_empty a)
    match ws,hcard_ws,hws_ne with
    | [x],_,_ =>
     have hxfs:({x.tt}:Finset ℕ)=A1 ∪ rest1:=by simpa using hs0
     rcases hok1 with ⟨a,b,hab,rfl,hz1⟩ | ⟨a,rfl,hz1⟩
     . exfalso
       have ha:a ∈ ({x.tt}:Finset ℕ):=hxfs ▸ Finset.mem_union_left _ (by simp)
       have hb:b ∈ ({x.tt}:Finset ℕ):=hxfs ▸ Finset.mem_union_left _ (by simp)
       simp only [Finset.mem_singleton] at ha hb;exact hab (ha.trans hb.symm)
     . have hxa:x.tt=a:=by
        have ha:a ∈ ({x.tt}:Finset ℕ):=hxfs ▸ Finset.mem_union_left _ (by simp)
        exact (Finset.mem_singleton.mp ha).symm
       have hz1_eq:z1=M^^^a:=Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
       have hr1_sub:rest1 ⊆ {a}:=by
        intro u hu;have:u ∈ ({x.tt}:Finset ℕ):=hxfs ▸ Finset.mem_union_right _ hu
        simpa [hxa] using this
       rcases hok2 with ⟨u,v,huv,rfl,hz2⟩ | ⟨u,rfl,hz2⟩
       . exfalso
         have hsub2:({u,v}:Finset ℕ) ⊆ {z1,a}:=hs1' ▸ Finset.insert_subset_insert z1 hr1_sub
         have hu:u=z1\/u=a:=by simpa using hsub2 (by simp)
         have hv:v=z1\/v=a:=by simpa using hsub2 (by simp)
         have huv_pair:(u=z1/\v=a)\/(u=a/\v=z1):=by
          rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
           first | exact absurd rfl huv | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
         have hza:=hcomp_and_or a (hxa ▸ hsub x (by simp))
         simp only [b7,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz2
         rcases huv_pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
         . rcases hz2.1 with h | h
           . exact ht0 (h.trans (hz1_eq ▸ hza.1))
           . exact ht1 (h.trans (hz1_eq ▸ hza.2))
         . rcases hz2.1 with h | h
           . exact ht0 (h.trans (Nat.and_comm _ _ ▸ hz1_eq ▸ hza.1))
           . exact ht1 (h.trans (Nat.or_comm _ _ ▸ hz1_eq ▸ hza.2))
       . have hu_eq:z1=u:=Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
         have hz2_eq:target=M^^^z1:=by
          have:=Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
          rwa [← hu_eq] at this
         have hxt:x.tt=target:=by rw [hz2_eq,hz1_eq,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor,hxa]
         simp [t0,h6,hxt]
    | [x,y],_,_ =>
     have hndxy:x.tt≠y.tt:=by simpa using (List.nodup_cons.mp hnd).1
     have hxyfs:({x.tt,y.tt}:Finset ℕ)=A1 ∪ rest1:=by simpa using hs0
     simp only [t0,q6,h6,Bool.or_eq_true,Nat.beq_eq,e2,d5,t4]
     have hmem_xy:∀ u,u ∈ A1 ∪ rest1->u=x.tt\/u=y.tt:=fun u hu=>by
      rw [← hxyfs] at hu;simpa only [Finset.mem_insert,Finset.mem_singleton] using hu
     rcases hok1 with ⟨a,b,hab,rfl,hz1⟩ | ⟨a,rfl,hz1⟩
     . have hab_xy:(a=x.tt/\b=y.tt)\/(a=y.tt/\b=x.tt):=by
        have ha:=hmem_xy a (Finset.mem_union_left _ (by simp))
        have hb:=hmem_xy b (Finset.mem_union_left _ (by simp))
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
         first | exact absurd rfl hab | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
       have hz1_op:z1=x.tt&&&y.tt\/z1=x.tt|||y.tt:=by
        simp only [b7,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz1
        rcases hab_xy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact hz1.1
        . rcases hz1.1 with h | h
          . left;rw [h,Nat.and_comm]
          . right;rw [h,Nat.or_comm]
       rcases hok2 with ⟨u,v,huv,rfl,hz2⟩ | ⟨u,rfl,hz2⟩
       . have hz1_uv:z1=u\/z1=v:=by
          have:z1 ∈ ({u,v}:Finset ℕ):=hs1' ▸ Finset.mem_insert_self _ _
          simpa using this
         have hother:∃ w,(w=x.tt\/w=y.tt)/\((u=z1/\v=w)\/(u=w/\v=z1)):=by
          rcases hz1_uv with rfl | rfl
          . have hv:v ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:v ∈ ({z1,v}:Finset ℕ)))).resolve_left huv.symm
            exact ⟨v,hmem_xy v (Finset.mem_union_right _ hv),Or.inl ⟨rfl,rfl⟩⟩
          . have hu:u ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:u ∈ ({u,z1}:Finset ℕ)))).resolve_left huv
            exact ⟨u,hmem_xy u (Finset.mem_union_right _ hu),Or.inr ⟨rfl,rfl⟩⟩
         obtain ⟨w,hw,hpair⟩:=hother
         simp only [b7,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz2
         have htz:target=z1&&&w\/target=z1|||w:=by
          rcases hpair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          . exact hz2.1
          . rcases hz2.1 with h | h
            . left;rw [h,Nat.and_comm]
            . right;rw [h,Nat.or_comm]
         have habsorb:∀ p q:ℕ,(p&&&q)&&&p=p&&&q/\(p&&&q)|||p=p /\
           (p|||q)&&&p=p/\(p|||q)|||p=p|||q:=fun p q=>by
          refine ⟨?_,?_,?_,?_⟩ <;> (apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_lor];cases p.testBit r <;> cases q.testBit r <;> rfl)
         rcases hz1_op with rfl | rfl <;> rcases hw with rfl | rfl <;> rcases htz with h | h
         . right;right;left;rw [h,(habsorb x.tt y.tt).1]
         . left;rw [h,(habsorb x.tt y.tt).2.1]
         . right;right;left;rw [h,Nat.and_comm x.tt y.tt,(habsorb y.tt x.tt).1,Nat.and_comm]
         . right;left;rw [h,Nat.and_comm x.tt y.tt,(habsorb y.tt x.tt).2.1]
         . left;rw [h,(habsorb x.tt y.tt).2.2.1]
         . right;right;right;left;rw [h,(habsorb x.tt y.tt).2.2.2]
         . right;left;rw [h,Nat.or_comm x.tt y.tt,(habsorb y.tt x.tt).2.2.1]
         . right;right;right;left;rw [h,Nat.or_comm x.tt y.tt,(habsorb y.tt x.tt).2.2.2,Nat.or_comm]
       . have hu_eq:z1=u:=Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
         have hz2_eq:z1=M^^^target:=by
          have h1:=Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
          rw [← hu_eq] at h1
          have:=congrArg (M^^^·) h1;simpa [← Nat.xor_assoc] using this.symm
         rcases hz1_op with he | he
         . right;right;right;right;left;exact he.symm.trans hz2_eq
         . right;right;right;right;right;left;exact he.symm.trans hz2_eq
     . have ha_xy:a=x.tt\/a=y.tt:=hmem_xy a (Finset.mem_union_left _ (by simp))
       have hz1_eq:z1=M^^^a:=Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
       rcases hok2 with ⟨u,v,huv,rfl,hz2⟩ | ⟨u,rfl,hz2⟩
       . have hz1_uv:z1=u\/z1=v:=by
          have:z1 ∈ ({u,v}:Finset ℕ):=hs1' ▸ Finset.mem_insert_self _ _
          simpa using this
         have hother:∃ w,(w=x.tt\/w=y.tt)/\((u=z1/\v=w)\/(u=w/\v=z1)):=by
          rcases hz1_uv with rfl | rfl
          . have hv:v ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:v ∈ ({z1,v}:Finset ℕ)))).resolve_left huv.symm
            exact ⟨v,hmem_xy v (Finset.mem_union_right _ hv),Or.inl ⟨rfl,rfl⟩⟩
          . have hu:u ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:u ∈ ({u,z1}:Finset ℕ)))).resolve_left huv
            exact ⟨u,hmem_xy u (Finset.mem_union_right _ hu),Or.inr ⟨rfl,rfl⟩⟩
         obtain ⟨w,hw,hpair⟩:=hother
         simp only [b7,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz2
         have htz:target=z1&&&w\/target=z1|||w:=by
          rcases hpair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          . exact hz2.1
          . rcases hz2.1 with h | h
            . left;rw [h,Nat.and_comm]
            . right;rw [h,Nat.or_comm]
         rcases ha_xy with rfl | rfl <;> rcases hw with rfl | rfl
         . exfalso
           have hza:=hcomp_and_or x.tt (hsub x (by simp))
           rcases htz with h | h
           . exact ht0 (h.trans (hz1_eq ▸ hza.1))
           . exact ht1 (h.trans (hz1_eq ▸ hza.2))
         . rcases htz with h | h
           . right;right;right;right;right;right;left;exact (hz1_eq ▸ h).symm
           . right;right;right;right;right;right;right;left;exact (hz1_eq ▸ h).symm
         . rcases htz with h | h
           . right;right;right;right;right;right;right;right;left;rw [Nat.and_comm];exact (hz1_eq ▸ h).symm
           . right;right;right;right;right;right;right;right;right;rw [Nat.or_comm];exact (hz1_eq ▸ h).symm
         . exfalso
           have hza:=hcomp_and_or y.tt (hsub y (by simp))
           rcases htz with h | h
           . exact ht0 (h.trans (hz1_eq ▸ hza.1))
           . exact ht1 (h.trans (hz1_eq ▸ hza.2))
       . have hu_eq:z1=u:=Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
         have hz2_eq:target=M^^^z1:=by
          have h1:=Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
          rwa [← hu_eq] at h1
         have hat:a=target:=by rw [hz2_eq,hz1_eq,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
         rcases ha_xy with rfl | rfl
         . left;exact hat
         . right;left;exact hat
    | [x,y,w],_,_ =>
     have hnd3:x.tt≠y.tt/\x.tt≠w.tt/\y.tt≠w.tt:=by
      have h1:=List.nodup_cons.mp hnd
      have h2:=List.nodup_cons.mp h1.2
      exact ⟨fun he=>h1.1 (by simp [he]),fun he=>h1.1 (by simp [he]),fun he=>h2.1 (by simp [he])⟩
     have h3fs:({x.tt,y.tt,w.tt}:Finset ℕ)=A1 ∪ rest1:=by simpa using hs0
     have hcard3:(A1 ∪ rest1).card=3:=by
      rw [← h3fs,Finset.card_insert_of_notMem (by simp [hnd3.1,hnd3.2.1]),
        Finset.card_insert_of_notMem (by simp [hnd3.2.2]),Finset.card_singleton]
     rcases hok1 with ⟨a,b,hab,rfl,hz1⟩ | ⟨a,rfl,_⟩
     . rcases hok2 with ⟨u,v,huv,rfl,hz2⟩ | ⟨u,rfl,_⟩
       . have hrcard:rest1.card=1:=by
          have hc2:(insert z1 rest1).card=2:=by rw [hs1',Finset.card_pair huv]
          rw [Finset.card_insert_of_notMem hzr1] at hc2;omega
         obtain ⟨c,hc_eq⟩:=Finset.card_eq_one.mp hrcard
         subst hc_eq
         have huv_pair:(u=z1/\v=c)\/(u=c/\v=z1):=by
          have h1:u ∈ ({z1,c}:Finset ℕ):=hs1' ▸ by simp
          have h2:v ∈ ({z1,c}:Finset ℕ):=hs1' ▸ by simp
          simp only [Finset.mem_insert,Finset.mem_singleton] at h1 h2
          rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
           first | exact absurd rfl huv | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
         have habc:({a,b,c}:Finset ℕ)={x.tt,y.tt,w.tt}:=by
          rw [h3fs];ext q;simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton];tauto
         have ha_nc:a≠c:=by
          intro he;subst he
          have:({a,b}:Finset ℕ) ∪ {a}={a,b}:=by ext q;simp
          rw [this] at hcard3;have:=Finset.card_insert_le a {b};simp at this;omega
         have hb_nc:b≠c:=by
          intro he;subst he
          have:({a,b}:Finset ℕ) ∪ {b}={a,b}:=by ext q;simp
          rw [this] at hcard3;have:=Finset.card_insert_le a {b};simp at this;omega
         have hperm3:(c=w.tt/\((a=x.tt/\b=y.tt)\/(a=y.tt/\b=x.tt))) \/
                (c=y.tt/\((a=x.tt/\b=w.tt)\/(a=w.tt/\b=x.tt))) \/
                (c=x.tt/\((a=y.tt/\b=w.tt)\/(a=w.tt/\b=y.tt))):=by
          have ha:a ∈ ({x.tt,y.tt,w.tt}:Finset ℕ):=habc ▸ by simp
          have hb:b ∈ ({x.tt,y.tt,w.tt}:Finset ℕ):=habc ▸ by simp
          have hc':c ∈ ({x.tt,y.tt,w.tt}:Finset ℕ):=habc ▸ by simp
          simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb hc'
          rcases hc' with rfl | rfl | rfl <;> rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
           first
           | exact absurd rfl hab
           | exact absurd rfl ha_nc
           | exact absurd rfl hb_nc
           | exact Or.inl ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩
           | exact Or.inl ⟨rfl,Or.inr ⟨rfl,rfl⟩⟩
           | exact Or.inr (Or.inl ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩)
           | exact Or.inr (Or.inl ⟨rfl,Or.inr ⟨rfl,rfl⟩⟩)
           | exact Or.inr (Or.inr ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩)
           | exact Or.inr (Or.inr ⟨rfl,Or.inr ⟨rfl,rfl⟩⟩)
         simp only [b7,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz1 hz2
         have htz:target=z1&&&c\/target=z1|||c:=by
          rcases huv_pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          . exact hz2.1
          . rcases hz2.1 with h | h
            . left;rw [h,Nat.and_comm]
            . right;rw [h,Nat.or_comm]
         simp only [t0,q6,h6,Bool.or_eq_true,Nat.beq_eq,e2,d5]
         have hl3:∀ p q r:ℕ,(p&&&q)&&&r=(q&&&p)&&&r/\(p|||q)|||r=(q|||p)|||r /\
           (p&&&r)&&&q=(p&&&q)&&&r/\(q&&&r)&&&p=(p&&&q)&&&r /\
           (p|||r)|||q=(p|||q)|||r/\(q|||r)|||p=(p|||q)|||r:=fun p q r=>by
          refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
           (apply Nat.eq_of_testBit_eq;intro k;simp only [Nat.testBit_land,Nat.testBit_lor];
            cases p.testBit k <;> cases q.testBit k <;> cases r.testBit k <;> rfl)
         rcases hperm3 with ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ <;>
          rcases hz1.1 with rfl | rfl <;> rcases htz with h | h
         all_goals
          try (rw [Nat.and_comm y.tt x.tt] at h)
          try (rw [Nat.or_comm y.tt x.tt] at h)
          try (rw [Nat.and_comm w.tt x.tt] at h)
          try (rw [Nat.or_comm w.tt x.tt] at h)
          try (rw [Nat.and_comm w.tt y.tt] at h)
          try (rw [Nat.or_comm w.tt y.tt] at h)
          try (rw [(hl3 x.tt y.tt w.tt).2.2.1] at h)
          try (rw [(hl3 x.tt y.tt w.tt).2.2.2.1] at h)
          try (rw [(hl3 x.tt y.tt w.tt).2.2.2.2.1] at h)
          try (rw [(hl3 x.tt y.tt w.tt).2.2.2.2.2] at h)
          simp [← h]
       . exfalso
         have hc1:(insert z1 rest1).card=1:=by rw [hs1',Finset.card_singleton]
         rw [Finset.card_insert_of_notMem hzr1] at hc1
         have hr0:rest1.card=0:=by omega
         have hu:=Finset.card_union_le ({a,b}:Finset ℕ) rest1
         have h2:=Finset.card_insert_le a {b};simp at h2;omega
     . exfalso
       have hrcard:rest1.card ≤ 1:=by
        rcases hok2 with ⟨u,v,huv,rfl,_⟩ | ⟨u,rfl,_⟩
        . have hc2:(insert z1 rest1).card=2:=by rw [hs1',Finset.card_pair huv]
          rw [Finset.card_insert_of_notMem hzr1] at hc2;omega
        . have hc1:(insert z1 rest1).card=1:=by rw [hs1',Finset.card_singleton]
          rw [Finset.card_insert_of_notMem hzr1] at hc1;omega
       have hu:=Finset.card_union_le ({a}:Finset ℕ) rest1;rw [Finset.card_singleton] at hu;omega
    | _::_::_::_::_,hc,_=>simp only [List.length_cons] at hc;omega
def d2 (ws:List E) (l:ℕ):ℕ:=(ws.map fun w=>a7 w.c l).sum
lemma Eb {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List E} (hnd:(ws.map E.tt).Nodup) (hwf:∀ w ∈ ws,b9 M pairs lanes w)
  {l:ℕ} (hl:l < lanes.length) :
  d2 ws l ≤ ((ws.map E.tt).toFinset.filter (fun t=>c6 (lanes.getD l (0,0)).1 t=true)).card:=by
 induction ws with
 | nil=>simp [d2]
 | cons w rest ih =>
  have hnd':=List.nodup_cons.mp hnd
  have hwf_w:=hwf w (by simp)
  have hwf_r:∀ x ∈ rest,b9 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  have iht:=ih hnd'.2 hwf_r
  have ⟨hc1,hcP⟩:=(k5 hwf_w).2 l hl
  simp only [d2,List.map_cons,List.sum_cons,List.toFinset_cons,Finset.filter_insert]
  have hnm:w.tt ∉ (rest.map E.tt).toFinset.filter (fun t=>c6 (lanes.getD l (0,0)).1 t=true) :=
   fun hm=>hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
  by_cases hf:c6 (lanes.getD l (0,0)).1 w.tt=true
  . simp only [hf,↓reduceIte,Finset.card_insert_of_notMem hnm];unfold d2 at iht;omega
  . have hc0:a7 w.c l=0:=by
     by_contra hne;exact hf (hcP (by omega))
    simp only [hf,hc0,Nat.zero_add];exact iht
def i8 (avM_fn:ℕ->Finset ℕ) (lanes:List (ℕ×ℕ)) (k pz:ℕ) (ws:List E):Prop :=
 pz < 64^lanes.length /\
 ∀ l < lanes.length,
  let M_l:=(lanes.getD l (0,0)).1
  let lb_l:=(lanes.getD l (0,0)).2
  a7 pz l ≤ 62 /\
  ∃ u:ℕ,∃ av:Finset ℕ,
   e6 (b7 M_l) (d3 M_l) u (avM_fn M_l) av /\
   (∀ w ∈ ws,d7 M_l av (w.tt&&&M_l)) /\
   a7 pz l+lb_l+d2 ws l=32+u+k
lemma w5 {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ e3 (b7 p.1) (d3 p.1) (target&&&p.1) (p.2 - 1) (avM_fn p.1))
  {k pz:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup) (hwf:∀ w ∈ ws,b9 M pairs lanes w)
  (hinv:i8 avM_fn lanes k pz ws)
  (htr:e1 (b7 M) (d3 M) target zs (ws.map E.tt).toFinset) (hle:zs.length ≤ k) :
  pz&&&f4 lanes.length=f4 lanes.length:=by
 rw [u2 lanes.length pz hinv.1]
 intro l hl
 have hmem:lanes.getD l (0,0) ∈ lanes:=by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
 obtain ⟨hsub_l,ht0_l,ht1_l,hlb1,hno⟩:=hL_ok _ hmem
 obtain ⟨_,u,av,hr_av,hav_ws,heq⟩:=hinv.2 l hl
 have hav_fs:∀ t ∈ (ws.map E.tt).toFinset,d7 (lanes.getD l (0,0)).1 av (t&&&(lanes.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht);exact hav_ws w hw
 obtain ⟨m,hm_le,hb_m⟩:=H9 hsub_l ht0_l ht1_l zs (ws.map E.tt).toFinset av htr hav_fs
 have hb_all:=J7 hr_av hb_m
 have hge_lb:(lanes.getD l (0,0)).2 ≤ u+m:=by
  by_contra hlt
  exact hno (y9 hb_all (by omega))
 have hfc:=Eb hnd hwf hl
 omega
lemma Dy {cell m60 guard:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws pre:List E} {a b:E} :
  ∀ (l1 acc:List E) (accCut:ℕ) (post:List E) (c:J),
   (c ∈ g3 cell m60 guard d maxNext sz ls pz ws a b (c8 d a) (c8 d b)
      (Nat.lor accCut (b5 d l1)) (g6 pre (l1.reverse++acc) post) post false \/
    c ∈ g3 cell m60 guard d maxNext sz ls pz ws a b (c8 d a) (c8 d b)
      (Nat.lor accCut (b5 d l1)) (g6 pre (l1.reverse++acc) post) post true) ->
   c ∈ j1 cell m60 guard d maxNext sz ls pz ws a (c8 d a) pre (l1++(b::post)) acc accCut:=by
 intro l1;induction l1 with
 | nil =>
  intro acc accCut post c hc
  simp only [List.nil_append,j1,List.mem_append,List.reverse_nil,r8,d5,Nat.or_zero] at hc ⊢
  rcases hc with h | h
  . exact Or.inl (Or.inl h)
  . exact Or.inl (Or.inr h)
 | cons y ys ih =>
  intro acc accCut post c hc
  simp only [List.cons_append,j1,List.mem_append];right
  apply ih (y::acc) (Nat.lor accCut (c8 d y)) post c
  simpa [List.reverse_cons,List.append_assoc,j2,d5,Nat.or_assoc] using hc
lemma Dz {cell m60 guard:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws:List E} {a b:E} :
  ∀ (l0 acc:List E) (accCut:ℕ) (l1 post:List E) (c:J),
   (c ∈ g3 cell m60 guard d maxNext sz ls pz ws a b (c8 d a) (c8 d b)
      (Nat.lor (Nat.lor accCut (b5 d l0)) (b5 d l1)) (g6 (l0.reverse++acc) l1.reverse post) post false \/
    c ∈ g3 cell m60 guard d maxNext sz ls pz ws a b (c8 d a) (c8 d b)
      (Nat.lor (Nat.lor accCut (b5 d l0)) (b5 d l1)) (g6 (l0.reverse++acc) l1.reverse post) post true) ->
   c ∈ h8 cell m60 guard d maxNext sz ls pz ws (l0++(a::(l1++(b::post)))) acc accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro acc accCut l1 post c hc
  simp only [List.nil_append,h8,List.mem_append,List.reverse_nil,r8,d5,Nat.or_zero] at hc ⊢
  left;exact Dy l1 [] accCut post c (by simpa using hc)
 | cons y ys ih =>
  intro acc accCut l1 post c hc
  simp only [List.cons_append,h8,List.mem_append];right
  apply ih (y::acc) (Nat.lor accCut (c8 d y)) l1 post c
  simpa [List.reverse_cons,List.append_assoc,j2,d5,Nat.or_assoc] using hc
lemma Ff {cell m60 guard:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws:List E} {a:E} :
  ∀ (l0 acc:List E) (accCut:ℕ) (post:List E) (c:J),
   c ∈ r9 cell m60 guard d maxNext sz ls pz ws a (Nat.lor accCut (b5 d l0)) ((l0.reverse++acc).reverse++post) post ->
   c ∈ l3 cell m60 guard d maxNext sz ls pz ws (l0++(a::post)) acc accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro acc accCut post c hc
  simp only [List.nil_append,l3,List.mem_append,List.reverse_nil,r8,d5,Nat.or_zero] at hc ⊢
  left;exact hc
 | cons y ys ih =>
  intro acc accCut post c hc
  simp only [List.cons_append,l3,List.mem_append];right
  apply ih (y::acc) (Nat.lor accCut (c8 d y)) post c
  simpa [List.reverse_cons,List.append_assoc,j2,d5,Nat.or_assoc] using hc
lemma J8 {l1 l2:List E} (hp:l1.Perm l2) (l:ℕ):d2 l1 l=d2 l2 l :=
 (hp.map _).sum_eq
lemma Dq {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {k pz:ℕ} {ws r:List E} {a b nw:E} (isOr:Bool)
  (hwf_a:b9 M pairs lanes a) (hwf_b:b9 M pairs lanes b)
  (hnw_tt:nw.tt=if isOr then a.tt|||b.tt else a.tt&&&b.tt)
  (hnw_c:nw.c=(if isOr then a.a&&&b.a else a.a|||b.a)|||(if isOr then a.b|||b.b else a.b&&&b.b))
  (hz_bop:nw.tt ∈ b7 M a.tt b.tt)
  (hperm:ws.Perm (a::b::r))
  (hinv:i8 avM_fn lanes (k+1) pz ws)
  (hge32:∀ l < lanes.length,32 ≤ a7 pz l)
  (keepA keepB:Bool) :
  let pz0:=(pz+(a.c&&&b.c)) - nw.c
  let pz':=match keepA,keepB with
   | false,false=>pz0
   | true,false=>pz0 - a.c
   | false,true=>pz0 - b.c
   | true,true=>(pz0 - a.c) - b.c
  let cws:=match keepA,keepB with
   | false,false=>nw::r
   | true,false=>nw::a::r
   | false,true=>nw::b::r
   | true,true=>nw::a::b::r
  i8 avM_fn lanes k pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,a7 pz0 l ≤ 62 /\
   a7 pz0 l+a7 nw.c l=a7 pz l+a7 (a.c&&&b.c) l):=by
 have hac_bl:=k5 hwf_a
 have hbc_bl:=k5 hwf_b
 have habc_lt:a.c&&&b.c < 64^lanes.length:=w1 hac_bl.1
 have hzc_lt:nw.c < 64^lanes.length:=by
  rw [hnw_c];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
  . exact r6 (r6 hwf_a.ha.1 hwf_b.ha.1) (w1 hwf_a.hb.1)
  . exact r6 (w1 hwf_a.ha.1) (r6 hwf_a.hb.1 hwf_b.hb.1)
 have hzc_le1:∀ l < lanes.length,a7 nw.c l ≤ 1:=by
  intro l hl;rw [hnw_c]
  have h1:=(hwf_a.ha.2 l hl).1;have h2:=(hwf_a.hb.2 l hl).1
  have h3:=(hwf_b.ha.2 l hl).1;have h4:=(hwf_b.hb.2 l hl).1
  cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true,l9,w8]
  . exact Fd h1 h2 h3 h4
  . exact Fh h1 h2 h3 h4
 have habc_le1:∀ l < lanes.length,a7 (a.c&&&b.c) l ≤ 1:=by
  intro l hl;rw [l9]
  have h1:=(hac_bl.2 l hl).1;have h2:=(hbc_bl.2 l hl).1
  exact (D8 h1 h2).1
 have hadd:=I4 lanes.length pz (a.c&&&b.c) hinv.1 habc_lt (fun l hl=>by
  have:=(hinv.2 l hl).1;have:=habc_le1 l hl;omega)
 have hsub0:=g7 lanes.length (pz+(a.c&&&b.c)) nw.c hadd.1 hzc_lt (fun l hl=>by
  rw [hadd.2 l hl];have:=hge32 l hl;have:=hzc_le1 l hl;omega)
 have hcl:=Du hwf_a hwf_b isOr
 have hpz0_props:∀ l < lanes.length,a7 ((pz+(a.c&&&b.c)) - nw.c) l ≤ 62 /\
   31 ≤ a7 ((pz+(a.c&&&b.c)) - nw.c) l /\
   a7 ((pz+(a.c&&&b.c)) - nw.c) l+a7 nw.c l=a7 pz l+a7 (a.c&&&b.c) l:=by
  intro l hl
  rw [hsub0.2 l hl,hadd.2 l hl]
  have h62:=(hinv.2 l hl).1
  have h32:=hge32 l hl
  have hcz:=hzc_le1 l hl
  have hle_cz:a7 (a.c&&&b.c) l ≤ a7 nw.c l:=by rw [hnw_c];exact hcl l hl
  omega
 have hstep_lane:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1
   let lb_l:=(lanes.getD l (0,0)).2
   ∃ u':ℕ,∃ av':Finset ℕ,
    e6 (b7 M_l) (d3 M_l) u' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::b::r),d7 M_l av' (w.tt&&&M_l)) /\
    a7 ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+d2 (nw::r) l=32+u'+k:=by
  intro l hl
  obtain ⟨_,u,av,hr_av,hav_ws,heq⟩:=hinv.2 l hl
  have ha_in:a ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hb_in:b ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hr_in:∀ x ∈ r,x ∈ ws:=fun x hx=>hperm.mem_iff.mpr (by simp [hx])
  have hsum_ws:d2 ws l=a7 a.c l+a7 b.c l+d2 r l:=by
   rw [J8 hperm l];simp only [d2,List.map_cons,List.sum_cons];omega
  have hsum_nwr:d2 (nw::r) l=a7 nw.c l+d2 r l:=by
   simp only [d2,List.map_cons,List.sum_cons]
  have ⟨_,_,hpz0_eq⟩:=hpz0_props l hl
  have hca1:=(hac_bl.2 l hl).1;have hcb1:=(hbc_bl.2 l hl).1
  by_cases hboth0:a7 a.c l=0/\a7 b.c l=0
  . rcases I9 av (hav_ws a ha_in) (hav_ws b hb_in) hz_bop with hz_in | ⟨a',ha',b',hb',hab',hz'⟩
    . refine ⟨u+1,av,I8 hr_av,?_,?_⟩
      . intro w hw;simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hwb | hrw
        . exact hz_in
        . rw [hwa];exact hav_ws a ha_in
        . rw [hwb];exact hav_ws b hb_in
        . exact hav_ws w (hr_in w hrw)
      . have hab0:a7 (a.c&&&b.c) l=0:=by rw [l9,hboth0.1,hboth0.2];rfl
        omega
    . refine ⟨u+1,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,J2 hr_av ha' hb' hab' hz',?_,?_⟩
      . intro w hw;simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hwb | hrw
        . exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        . rw [hwa];rcases hav_ws a ha_in with h0 | h1 | hm
          . exact Or.inl h0
          . exact Or.inr (Or.inl h1)
          . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        . rw [hwb];rcases hav_ws b hb_in with h0 | h1 | hm
          . exact Or.inl h0
          . exact Or.inr (Or.inl h1)
          . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        . rcases hav_ws w (hr_in w hrw) with h0 | h1 | hm
          . exact Or.inl h0
          . exact Or.inr (Or.inl h1)
          . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      . have hab0:a7 (a.c&&&b.c) l=0:=by rw [l9,hboth0.1,hboth0.2];rfl
        omega
  . have hone:a7 a.c l=1\/a7 b.c l=1:=by omega
    have hz_in:d7 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rcases hone with hca | hcb
     . rcases (i3 _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [h5,h0];left;simp
         . rw [h7,h0,Nat.zero_or];exact hav_ws b hb_in
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [h5,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact hav_ws b hb_in
         . rw [h7,h1,Nat.or_comm,m0 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
     . rcases (i3 _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [h5,h0];left;simp
         . rw [h7,h0,Nat.or_zero];exact hav_ws a ha_in
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [h5,h1,Nat.and_assoc,Nat.and_self];exact hav_ws a ha_in
         . rw [h7,h1,m0 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
    refine ⟨u,av,hr_av,?_,?_⟩
    . intro w hw;simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hwb | hrw
      . exact hz_in
      . rw [hwa];exact hav_ws a ha_in
      . rw [hwb];exact hav_ws b hb_in
      . exact hav_ws w (hr_in w hrw)
    . have hrel:=(Fc hca1 hcb1).2 hone
      rw [l9] at hpz0_eq
      omega
 refine ⟨?_,hsub0.1,fun l hl=>⟨(hpz0_props l hl).1,(hpz0_props l hl).2.2⟩⟩
 cases keepA <;> cases keepB
 . refine ⟨hsub0.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   exact ⟨(hpz0_props l hl).1,u',av',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),heq'⟩
 . have hsb:=g7 lanes.length ((pz+(a.c&&&b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
    (fun l hl=>by have:=(hpz0_props l hl).2.1;have:=(hbc_bl.2 l hl).1;omega)
   refine ⟨hsb.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1;have h31:=(hpz0_props l hl).2.1;have hcb:=(hbc_bl.2 l hl).1
   rw [hsb.2 l hl]
   refine ⟨by omega,u',av',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),?_⟩
   have hsc:d2 (nw::b::r) l=a7 b.c l+d2 (nw::r) l:=by
    simp only [d2,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
 . have hsa:=g7 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by have:=(hpz0_props l hl).2.1;have:=(hac_bl.2 l hl).1;omega)
   refine ⟨hsa.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1;have h31:=(hpz0_props l hl).2.1;have hca:=(hac_bl.2 l hl).1
   rw [hsa.2 l hl]
   refine ⟨by omega,u',av',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),?_⟩
   have hsc:d2 (nw::a::r) l=a7 a.c l+d2 (nw::r) l:=by
    simp only [d2,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
 . have hsa:=g7 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by have:=(hpz0_props l hl).2.1;have:=(hac_bl.2 l hl).1;omega)
   have hsab:=g7 lanes.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
    (fun l hl=>by rw [hsa.2 l hl];have:=(hpz0_props l hl).2.1;have:=(hac_bl.2 l hl).1;have:=(hbc_bl.2 l hl).1;omega)
   refine ⟨hsab.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1;have h31:=(hpz0_props l hl).2.1
   have hca:=(hac_bl.2 l hl).1;have hcb:=(hbc_bl.2 l hl).1
   rw [hsab.2 l hl,hsa.2 l hl]
   refine ⟨by omega,u',av',hr',hav',?_⟩
   have hsc:d2 (nw::a::b::r) l=a7 a.c l+a7 b.c l+d2 (nw::r) l:=by
    simp only [d2,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
lemma Dw {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hL_sub:∀ p ∈ lanes,p.1&&&M=p.1)
  {k pz:ℕ} {ws r:List E} {a nw:E}
  (hwf_a:b9 M pairs lanes a)
  (hnw_tt:nw.tt=M^^^a.tt) (hnw_c:nw.c=a.c)
  (hz_uop:nw.tt ∈ d3 M a.tt)
  (hperm:ws.Perm (a::r))
  (hinv:i8 avM_fn lanes (k+1) pz ws)
  (hge32:∀ l < lanes.length,32 ≤ a7 pz l)
  (keepA:Bool) :
  let pz0:=pz - a.c
  let pz':=if keepA then pz0 - a.c else pz0
  let cws:=if keepA then nw::a::r else nw::r
  i8 avM_fn lanes k pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,a7 pz0 l ≤ 62/\a7 pz0 l=a7 pz l - a7 a.c l):=by
 have hac_bl:=k5 hwf_a
 have hsub0:=g7 lanes.length pz a.c hinv.1 hac_bl.1 (fun l hl=>by
  have:=hge32 l hl;have:=(hac_bl.2 l hl).1;omega)
 have hstep_lane:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1
   let lb_l:=(lanes.getD l (0,0)).2
   ∃ u':ℕ,∃ av':Finset ℕ,
    e6 (b7 M_l) (d3 M_l) u' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::r),d7 M_l av' (w.tt&&&M_l)) /\
    a7 (pz - a.c) l+lb_l+d2 (nw::r) l=32+u'+k:=by
  intro l hl
  have hmem:lanes.getD l (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
  obtain ⟨_,u,av,hr_av,hav_ws,heq⟩:=hinv.2 l hl
  have ha_in:a ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hr_in:∀ x ∈ r,x ∈ ws:=fun x hx=>hperm.mem_iff.mpr (by simp [hx])
  have hsum_ws:d2 ws l=a7 a.c l+d2 r l:=by
   rw [J8 hperm l];simp only [d2,List.map_cons,List.sum_cons]
  have hsum_nwr:d2 (nw::r) l=a7 a.c l+d2 r l:=by
   simp only [d2,List.map_cons,List.sum_cons,hnw_c]
  have hca1:=(hac_bl.2 l hl).1;have h32:=hge32 l hl
  rw [hsub0.2 l hl]
  by_cases hca0:a7 a.c l=0
  . rcases J0 (hL_sub _ hmem) av (hav_ws a ha_in) hz_uop with hz_in | ⟨a',ha',hz'⟩
    . refine ⟨u+1,av,I8 hr_av,?_,by omega⟩
      intro w hw;simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hrw
      . exact hz_in
      . rw [hwa];exact hav_ws a ha_in
      . exact hav_ws w (hr_in w hrw)
    . refine ⟨u+1,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,J3 hr_av ha' hz',?_,by omega⟩
      intro w hw;simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hrw
      . exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
      . rw [hwa];rcases hav_ws a ha_in with h0 | h1 | hm
        . exact Or.inl h0
        . exact Or.inr (Or.inl h1)
        . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      . rcases hav_ws w (hr_in w hrw) with h0 | h1 | hm
        . exact Or.inl h0
        . exact Or.inr (Or.inl h1)
        . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
  . have hca1':a7 a.c l=1:=by omega
    have hz_in:d7 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rw [hnw_tt,w7 (hL_sub _ hmem)]
     rcases (i3 _ _).mp ((hac_bl.2 l hl).2 hca1') with h0 | h1
     . right;left;rw [h0,Nat.xor_zero]
     . left;rw [h1,Nat.xor_self]
    refine ⟨u,av,hr_av,?_,by omega⟩
    intro w hw;simp only [List.mem_cons] at hw
    rcases hw with rfl | hwa | hrw
    . exact hz_in
    . rw [hwa];exact hav_ws a ha_in
    . exact hav_ws w (hr_in w hrw)
 refine ⟨?_,hsub0.1,fun l hl=>⟨by rw [hsub0.2 l hl];have:=(hinv.2 l hl).1;omega,hsub0.2 l hl⟩⟩
 cases keepA <;> simp only [↓reduceIte,Bool.false_eq_true]
 . refine ⟨hsub0.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   exact ⟨by rw [hsub0.2 l hl];have:=(hinv.2 l hl).1;omega,u',av',hr',
    fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;tauto),heq'⟩
 . have hsa:=g7 lanes.length (pz - a.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by rw [hsub0.2 l hl];have:=hge32 l hl;have:=(hac_bl.2 l hl).1;omega)
   refine ⟨hsa.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hinv.2 l hl).1;have h32:=hge32 l hl;have hca:=(hac_bl.2 l hl).1
   rw [hsa.2 l hl,hsub0.2 l hl]
   refine ⟨by omega,u',av',hr',hav',?_⟩
   have hsc:d2 (nw::a::r) l=a7 a.c l+d2 (nw::r) l:=by
    simp only [d2,List.map_cons,List.sum_cons];omega
   rw [hsub0.2 l hl] at heq'
   omega
lemma Om {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ e3 (b7 p.1) (d3 p.1) (target&&&p.1) (p.2 - 1) (avM_fn p.1))
  {k ls pz:ℕ} {zs:List ℕ} {ws:List E}
  (hnd:(ws.map E.tt).Nodup) (hwf:∀ w ∈ ws,b9 M pairs lanes w)
  (hinv:i8 avM_fn lanes (k+3) pz ws)
  (hpor:i1 (b7 M) (d3 M) target ls zs (ws.map E.tt).toFinset)
  (hle:zs.length ≤ k+3) (hng:ws.map E.tt≠[target]) :
  ∃ c ∈ g5 M (2^pairs.length - 1) (f4 lanes.length) (k+2) ⟨ls,pz,ws⟩,
   ∃ zs',zs'.length ≤ k+2 /\
    (c.ws.map E.tt).Nodup/\(∀ w ∈ c.ws,b9 M pairs lanes w) /\
    i8 avM_fn lanes (k+2) c.pz c.ws /\
    i1 (b7 M) (d3 M) target c.ls zs' (c.ws.map E.tt).toFinset:=by
 have htr:=q9 hpor
 cases zs with
 | nil =>
  obtain ⟨x,rfl,hx⟩:=y5 hnd hpor
  exact absurd (by simp [hx]) hng
 | cons z zs' =>
  rcases hpor with ⟨s',⟨A,rest,hok,hpor_c,hout,hs,rfl⟩,htl_por⟩
  have htl_tr:=q9 htl_por
  have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
  have hle':zs'.length ≤ k+2:=by simp only [List.length_cons] at hle;omega
  have htr_card:=l8 htl_tr
  rw [Finset.card_insert_of_notMem hzr] at htr_card
  have hge32:∀ l < lanes.length,32 ≤ a7 pz l :=
   (u2 lanes.length pz hinv.1).mp (w5 hL_ok hnd hwf hinv htr hle)
  let m60:=2^pairs.length - 1
  let gd:=f4 lanes.length
  have hmem_chk:∀ (chkT chkS:Bool) (cls cpz:ℕ) (cws:List E),
    (cws.map E.tt).Nodup->(∀ w ∈ cws,b9 M pairs lanes w) ->
    (cws.map E.tt).toFinset=insert z rest ->
    (chkT=true->cws.length=k+3)->(chkS=true->cws.length=k+2) ->
    ⟨cls,cpz,cws⟩ ∈ j3 m60 chkT chkS cls cpz cws:=by
   intro chkT chkS cls cpz cws hnc hwfc hfc hT hS
   unfold j3;cases chkT
   . simp only [Bool.false_eq_true,↓reduceIte]
     cases chkS
     . simp
     . have hd:=C8 hp hnc hwfc (hfc ▸ htl_tr) hle' (hS rfl)
       simp [hd,m60]
   . have h0:=u4 hp hnc hwfc (hfc ▸ htl_tr) hle' (hT rfl)
     simp [h0,m60]
  rcases hok with ⟨a_tt,b_tt,hab_tt,rfl,hz⟩ | ⟨a_tt,rfl,hz⟩
  . have ha_mem:a_tt ∈ ws.map E.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
    have hb_mem:b_tt ∈ ws.map E.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
    obtain ⟨wa,hwa_in,rfl⟩:=List.mem_map.mp ha_mem
    obtain ⟨wb,hwb_in,rfl⟩:=List.mem_map.mp hb_mem
    have hwab:wa≠wb:=fun he=>hab_tt (congrArg E.tt he)
    have go:∀ {d:Bool} {a b:E} {l0 l1 post:List E},
      ws=l0++(a::(l1++(b::post))) ->
      (ws.map E.tt).toFinset=({a.tt,b.tt}:Finset ℕ) ∪ rest ->
      z ∈ b7 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z) ->
      (∀ cws:List E,(cws.map E.tt).Nodup->(∀ w ∈ cws,b9 M pairs lanes w) ->
       (cws.map E.tt).toFinset=insert z rest->b5 d cws=m60) ->
      ∃ c ∈ h8 M m60 gd d (k+3) ws.length ls pz ws ws [] 0,
       ∃ zs',zs'.length ≤ k+2 /\
        (c.ws.map E.tt).Nodup/\(∀ w ∈ c.ws,b9 M pairs lanes w) /\
        i8 avM_fn lanes (k+2) c.pz c.ws /\
        i1 (b7 M) (d3 M) target c.ls zs' (c.ws.map E.tt).toFinset:=by
     intro d a b l0 l1 post hws hset hz' hpor_ab hcut_c
     let r:=l0++l1++post
     have hperm:ws.Perm (a::b::r):=by
      rw [hws]
      have p1:(l0++(a::(l1++(b::post)))).Perm (a::(l0++(l1++(b::post)))):=List.perm_middle
      have p2:(l0++(l1++(b::post))).Perm (b::(l0++l1++post)):=by
       simpa [List.append_assoc] using (List.perm_middle (l₁:=l0++l1) (a:=b) (l₂:=post))
      exact p1.trans (p2.cons a)
     have hnd_abr:((a::b::r).map E.tt).Nodup:=(hperm.map E.tt).nodup_iff.mp hnd
     have ha_nr:a.tt ∉ r.map E.tt:=fun hm=>(List.nodup_cons.mp hnd_abr).1 (List.mem_cons_of_mem _ hm)
     have hb_nr:b.tt ∉ r.map E.tt:=(List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).1
     have hr_nd:(r.map E.tt).Nodup:=(List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).2
     have hab':a.tt≠b.tt:=fun he=>(List.nodup_cons.mp hnd_abr).1 (by simp [he])
     have hr_len:ws.length=r.length+2:=by simpa using hperm.length_eq
     have hwf_a:b9 M pairs lanes a:=hwf a (hperm.mem_iff.mpr (by simp))
     have hwf_b:b9 M pairs lanes b:=hwf b (hperm.mem_iff.mpr (by simp))
     have hwf_r:∀ w ∈ r,b9 M pairs lanes w:=fun w hw=>hwf w (hperm.mem_iff.mpr (by simp [hw]))
     have hz_props:=Finset.mem_filter.mp hz'
     have hfr:g2 M z ws=true :=
      J6 hz_props.2.1 hz_props.2.2 (fun hm=>hout (List.mem_toFinset.mpr hm))
     have hpor_b:j6 ls a.tt b.tt z=true:=Qj ls a.tt b.tt z hpor_ab
     have hz_op:∃ isOr:Bool,z=if isOr then a.tt|||b.tt else a.tt&&&b.tt:=by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz_props
      rcases hz_props.1 with h | h
      . exact ⟨false,h⟩
      . exact ⟨true,h⟩
     obtain ⟨isOr,hz_eq⟩:=hz_op
     let zlo:=if isOr then a.lo|||b.lo else a.lo&&&b.lo
     let zhi:=if isOr then a.hi|||b.hi else a.hi&&&b.hi
     let zs1:=zlo^^^zhi
     let zs0:=zlo&&&zs1
     let za:=if isOr then a.a&&&b.a else a.a|||b.a
     let zb:=if isOr then a.b|||b.b else a.b&&&b.b
     let zc:=za|||zb
     let nw:E:=⟨z,zlo,zhi,zs0,zs1,za,zb,zc⟩
     have hwf_nw:b9 M pairs lanes nw:=by
      cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at hz_eq zlo zhi zs1 zs0 za zb zc nw ⊢
      . subst hz_eq;exact Rh hwf_a hwf_b
      . subst hz_eq;exact Xh hwf_a hwf_b
     have henne:∀ v,v ∈ r.map E.tt<->v ∈ rest/\v≠a.tt/\v≠b.tt:=by
      intro v
      have hbase:(ws.map E.tt).toFinset=insert a.tt (insert b.tt (r.map E.tt).toFinset):=by
       ext x;simp [(hperm.map E.tt).mem_iff]
      have he:v ∈ insert a.tt (insert b.tt (r.map E.tt).toFinset)<->v ∈ ({a.tt,b.tt}:Finset ℕ) ∪ rest:=by
       rw [← hbase,← hset]
      simp only [Finset.mem_insert,Finset.mem_union,Finset.mem_singleton,List.mem_toFinset] at he
      constructor
      . intro hv
        have h1:v≠a.tt:=fun h=>ha_nr (h ▸ hv)
        have h2:v≠b.tt:=fun h=>hb_nr (h ▸ hv)
        rcases he.mp (Or.inr (Or.inr hv)) with (h | h) | hr
        . exact absurd h h1
        . exact absurd h h2
        . exact ⟨hr,h1,h2⟩
      . rintro ⟨hv,h1,h2⟩
        rcases he.mpr (Or.inr hv) with h | h | hr
        . exact absurd h h1
        . exact absurd h h2
        . exact hr
     let keepA:Bool:=decide (a.tt ∈ rest)
     let keepB:Bool:=decide (b.tt ∈ rest)
     let pz0:=(pz+(a.c&&&b.c)) - nw.c
     have hli:=Dq (nw:=nw) isOr hwf_a hwf_b hz_eq rfl hz' hperm hinv hge32 keepA keepB
     have hstep_inv:=hli.1
     have hpz0_lt:=hli.2.1
     have h_cws_def:∃ cws cpz,
       cws=(match keepA,keepB with | false,false=>nw::r | true,false=>nw::a::r | false,true=>nw::b::r | true,true=>nw::a::b::r) /\
       cpz=(match keepA,keepB with | false,false=>pz0 | true,false=>pz0 - a.c | false,true=>pz0 - b.c | true,true=>(pz0 - a.c) - b.c) /\
       (cws.map E.tt).Nodup/\(∀ w ∈ cws,b9 M pairs lanes w) /\
       (cws.map E.tt).toFinset=insert z rest/\cws.length ≤ k+3:=by
      have hz_nr:z ∉ r.map E.tt:=fun hm=>hzr (henne z |>.mp hm).1
      have hz_na:z≠a.tt:=fun he=>hout (hset ▸ by simp [he])
      have hz_nb:z≠b.tt:=fun he=>hout (hset ▸ by simp [he])
      cases hka:keepA <;> cases hkb:keepB
      . have ha':a.tt ∉ rest:=by simpa [keepA] using hka
        have hb':b.tt ∉ rest:=by simpa [keepB] using hkb
        have hnd_c:((nw::r).map E.tt).Nodup:=List.nodup_cons.mpr ⟨hz_nr,hr_nd⟩
        have hfs_c:((nw::r).map E.tt).toFinset=insert z rest:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,henne,nw]
         constructor
         . rintro (rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           exact Or.inr ⟨hv,fun h=>ha' (h ▸ hv),fun h=>hb' (h ▸ hv)⟩
        have hlen_c:(nw::r).length ≤ k+3:=by
         rw [← List.length_map E.tt,← List.toFinset_card_of_nodup hnd_c,hfs_c,Finset.card_insert_of_notMem hzr];omega
        exact ⟨nw::r,pz0,rfl,rfl,hnd_c,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact hwf_nw;exact hwf_r w hw,hfs_c,hlen_c⟩
      . have ha':a.tt ∉ rest:=by simpa [keepA] using hka
        have hb':b.tt ∈ rest:=by simpa [keepB] using hkb
        have hnd_c:((nw::b::r).map E.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,hz_nb,hz_nr],List.nodup_cons.mpr ⟨hb_nr,hr_nd⟩⟩
        have hfs_c:((nw::b::r).map E.tt).toFinset=insert z rest:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,henne,nw]
         constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr hb';exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           by_cases h2:v=b.tt
           . exact Or.inr (Or.inl h2)
           . exact Or.inr (Or.inr ⟨hv,fun h=>ha' (h ▸ hv),h2⟩)
        have hlen_c:(nw::b::r).length ≤ k+3:=by
         rw [← List.length_map E.tt,← List.toFinset_card_of_nodup hnd_c,hfs_c,Finset.card_insert_of_notMem hzr];omega
        exact ⟨nw::b::r,pz0 - b.c,rfl,rfl,hnd_c,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact hwf_nw;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_b;exact hwf_r w hw,hfs_c,hlen_c⟩
      . have ha':a.tt ∈ rest:=by simpa [keepA] using hka
        have hb':b.tt ∉ rest:=by simpa [keepB] using hkb
        have hnd_c:((nw::a::r).map E.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,hz_na,hz_nr],List.nodup_cons.mpr ⟨ha_nr,hr_nd⟩⟩
        have hfs_c:((nw::a::r).map E.tt).toFinset=insert z rest:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,henne,nw]
         constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr ha';exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           by_cases h1:v=a.tt
           . exact Or.inr (Or.inl h1)
           . exact Or.inr (Or.inr ⟨hv,h1,fun h=>hb' (h ▸ hv)⟩)
        have hlen_c:(nw::a::r).length ≤ k+3:=by
         rw [← List.length_map E.tt,← List.toFinset_card_of_nodup hnd_c,hfs_c,Finset.card_insert_of_notMem hzr];omega
        exact ⟨nw::a::r,pz0 - a.c,rfl,rfl,hnd_c,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact hwf_nw;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_a;exact hwf_r w hw,hfs_c,hlen_c⟩
      . have ha':a.tt ∈ rest:=by simpa [keepA] using hka
        have hb':b.tt ∈ rest:=by simpa [keepB] using hkb
        have hnd_c:((nw::a::b::r).map E.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,hz_na,hz_nb,hz_nr],List.nodup_cons.mpr ⟨by simp [hab',ha_nr],List.nodup_cons.mpr ⟨hb_nr,hr_nd⟩⟩⟩
        have hfs_c:((nw::a::b::r).map E.tt).toFinset=insert z rest:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,henne,nw]
         constructor
         . rintro (rfl | rfl | rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr ha';exact Or.inr hb';exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           by_cases h1:v=a.tt
           . exact Or.inr (Or.inl h1)
           . by_cases h2:v=b.tt
             . exact Or.inr (Or.inr (Or.inl h2))
             . exact Or.inr (Or.inr (Or.inr ⟨hv,h1,h2⟩))
        have hlen_c:(nw::a::b::r).length ≤ k+3:=by
         rw [← List.length_map E.tt,← List.toFinset_card_of_nodup hnd_c,hfs_c,Finset.card_insert_of_notMem hzr];omega
        exact ⟨nw::a::b::r,(pz0 - a.c) - b.c,rfl,rfl,hnd_c,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact hwf_nw;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_a;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_b;exact hwf_r w hw,hfs_c,hlen_c⟩
     obtain ⟨cws,cpz,hcws_eq,hcpz_eq,hnc,hwfc,hfc,hlen_c⟩:=h_cws_def
     have hstep_inv':i8 avM_fn lanes (k+2) cpz cws:=by rw [hcws_eq,hcpz_eq];exact hstep_inv
     have hcpz_gd:cpz&&&gd=gd:=w5 hL_ok hnc hwfc hstep_inv' (hfc ▸ htl_tr) hle'
     have hpz0_gd:pz0&&&gd=gd:=by
      rw [u2 lanes.length pz0 hpz0_lt]
      intro l hl
      have h32c:=(u2 lanes.length cpz hstep_inv'.1).mp hcpz_gd l hl
      have hsub_le:a7 cpz l ≤ a7 pz0 l:=by
       rw [hcpz_eq]
       have hac_bl:=k5 hwf_a;have hbc_bl:=k5 hwf_b
       have h31:∀ j < lanes.length,31 ≤ a7 pz0 j:=by
        intro j hj
        have hq:a7 pz0 j+a7 nw.c j=a7 pz j+a7 (a.c&&&b.c) j:=(hli.2.2 j hj).2
        have:=hge32 j hj
        have:=(k5 hwf_nw).2 j hj |>.1
        omega
       cases keepA <;> cases keepB
       . exact le_refl _
       . rw [(g7 lanes.length pz0 b.c hpz0_lt hbc_bl.1 (fun j hj=>by
          have:=h31 j hj;have:=(hbc_bl.2 j hj).1;omega)).2 l hl];omega
       . rw [(g7 lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj=>by
          have:=h31 j hj;have:=(hac_bl.2 j hj).1;omega)).2 l hl];omega
       . have hsa:=g7 lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj=>by
          have:=h31 j hj;have:=(hac_bl.2 j hj).1;omega)
         have hsab:=g7 lanes.length (pz0 - a.c) b.c hsa.1 hbc_bl.1 (fun j hj=>by
          rw [hsa.2 j hj];have:=h31 j hj;have:=(hac_bl.2 j hj).1;have:=(hbc_bl.2 j hj).1;omega)
         rw [hsab.2 l hl,hsa.2 l hl];omega
      omega
     have hcut:b5 d cws=m60:=hcut_c cws hnc hwfc hfc
     have hbase_cut:Nat.lor (Nat.lor (Nat.lor 0 (b5 d l0)) (b5 d l1)) (b5 d post)=b5 d r:=by
      simp [r,K3,Nat.or_assoc]
     have hbin:⟨z,cpz,cws⟩ ∈ g3 M m60 gd d (k+3) ws.length ls pz ws a b (c8 d a) (c8 d b)
       (Nat.lor (Nat.lor 0 (b5 d l0)) (b5 d l1)) r post isOr:=by
      unfold g3
      have hpor':j6 ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=true:=by
       cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at hz_eq ⊢ <;> simpa [e2,d5,← hz_eq] using hpor_b
      have hpz0':Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) ((if isOr then Nat.land a.a b.a else Nat.lor a.a b.a)|||(if isOr then Nat.lor a.b b.b else Nat.land a.b b.b))) gd) gd=true:=by
       simpa [Nat.beq_eq,e2,d5,pz0,nw,zc,za,zb] using hpz0_gd
      have hfr':g2 M (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) ws=true:=by
       cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at hz_eq ⊢ <;> simpa [e2,d5,← hz_eq] using hfr
      simp only [hpor',Bool.not_true,Bool.false_eq_true,↓reduceIte,hfr']
      have hcond_pz0:Nat.beq (Nat.land pz0 gd) gd=true:=Nat.beq_eq.mpr hpz0_gd
      have hbase_eq:Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (b5 d l0)) (b5 d l1)) (b5 d post)) (if d then zs1 else zs0) =
        c8 d nw|||b5 d r:=by
       rw [hbase_cut,d5,Nat.or_comm];cases d <;> rfl
      have hnw_eq:(⟨if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt,
        if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo,
        if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi,
        Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)),
        Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi),
        if isOr then Nat.land a.a b.a else Nat.lor a.a b.a,
        if isOr then Nat.lor a.b b.b else Nat.land a.b b.b,
        Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)⟩:E)=nw:=by
       cases isOr <;> simp [nw,hz_eq,zlo,zhi,zs1,zs0,za,zb,zc]
      have hz_if:(if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=z:=by
       cases isOr <;> simp [hz_eq]
      have hpz0_if:Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b))=pz0:=by
       cases isOr <;> rfl
      simp only [hpz0_if,hcond_pz0,Bool.not_true,Bool.false_eq_true,↓reduceIte]
      have hbase_if:Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (b5 d l0)) (b5 d l1)) (b5 d post))
        (if d then Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)
         else Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))) =
        c8 d nw|||b5 d r:=by
       cases isOr <;> simpa [zlo,zhi,zs1,zs0,e2,d5,t4] using hbase_eq
      rw [hnw_eq,hz_if,hbase_if]
      simp only [List.mem_append]
      cases hka:keepA <;> cases hkb:keepB <;> simp only [hka,hkb] at hcws_eq hcpz_eq
      . subst hcws_eq;subst hcpz_eq
        left;left;left
        have hle_b:Nat.ble (Nat.sub ws.length 1) (k+3)=true:=Nat.ble_eq.mpr (by change ws.length - 1 ≤ k+3;simp at hlen_c;omega)
        have hcut_b:Nat.beq (c8 d nw|||b5 d r) m60=true:=by simpa [Nat.beq_eq,j2] using hcut
        simp only [hle_b,hcut_b,Bool.and_self,↓reduceIte]
        exact hmem_chk false (d&&Nat.beq ws.length (k+3)) z pz0 (nw::r) hnc hwfc hfc (by simp)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
      . subst hcws_eq;subst hcpz_eq
        left;right
        have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
        have hgd_b:Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
        have hcut_b:Nat.beq (Nat.lor (c8 d nw|||b5 d r) (c8 d b)) m60=true:=by
         rw [Nat.beq_eq,d5,← hcut,j2,j2]
         apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_lor]
         cases (c8 d nw).testBit i <;> cases (b5 d r).testBit i <;> cases (c8 d b).testBit i <;> rfl
        simp only [hle_b,hgd_b,hcut_b,Bool.and_self,↓reduceIte]
        exact hmem_chk (d&&Nat.beq ws.length (k+3)) (d&&Nat.beq (Nat.succ ws.length) (k+3)) z (pz0 - b.c) (nw::b::r) hnc hwfc hfc
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
      . subst hcws_eq;subst hcpz_eq
        left;left;right
        have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
        have hgd_b:Nat.beq (Nat.land (Nat.sub pz0 a.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
        have hcut_b:Nat.beq (Nat.lor (c8 d nw|||b5 d r) (c8 d a)) m60=true:=by
         rw [Nat.beq_eq,d5,← hcut,j2,j2]
         apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_lor]
         cases (c8 d nw).testBit i <;> cases (b5 d r).testBit i <;> cases (c8 d a).testBit i <;> rfl
        simp only [hle_b,hgd_b,hcut_b,Bool.and_self,↓reduceIte]
        exact hmem_chk (d&&Nat.beq ws.length (k+3)) (d&&Nat.beq (Nat.succ ws.length) (k+3)) z (pz0 - a.c) (nw::a::r) hnc hwfc hfc
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
      . subst hcws_eq;subst hcpz_eq
        right
        have hle_b:Nat.ble (Nat.succ ws.length) (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
        have hgd_b:Nat.beq (Nat.land (Nat.sub (Nat.sub pz0 a.c) b.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
        simp only [hle_b,hgd_b,Bool.and_self,↓reduceIte]
        exact hmem_chk (d&&Nat.beq (Nat.succ ws.length) (k+3)) (d&&Nat.beq (Nat.succ (Nat.succ ws.length)) (k+3)) z ((pz0 - a.c) - b.c) (nw::a::b::r) hnc hwfc hfc
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
     have hmem_out:⟨z,cpz,cws⟩ ∈ h8 M m60 gd d (k+3) ws.length ls pz ws ws [] 0:=by
      have htmp:⟨z,cpz,cws⟩ ∈ h8 M m60 gd d (k+3) ws.length ls pz ws (l0++(a::(l1++(b::post)))) [] 0:=by
       apply Dz l0 [] 0 l1 post ⟨z,cpz,cws⟩
       have hrEq:g6 (l0.reverse++[]) l1.reverse post=r:=by simp [g6,r]
       rw [hrEq]
       cases isOr
       . exact Or.inl hbin
       . exact Or.inr hbin
      rwa [← hws] at htmp
     exact ⟨⟨z,cpz,cws⟩,hmem_out,zs',hle',hnc,hwfc,hstep_inv',hfc ▸ htl_por⟩
    unfold g5;simp only [Q4]
    split_ifs with htight hcut0
    . have hlen_t:ws.length=k+4:=Nat.beq_eq.mp htight
      have hcut_child:∀ (cws:List E),(cws.map E.tt).Nodup->(∀ w ∈ cws,b9 M pairs lanes w) ->
        (cws.map E.tt).toFinset=insert z rest->b5 false cws=m60:=by
       intro cws hnc hwfc hfc
       have hwr:ws.length ≤ rest.card+2:=by
        rw [← List.length_map E.tt,← List.toFinset_card_of_nodup hnd,hs]
        have h1:=Finset.card_union_le ({wa.tt,wb.tt}:Finset ℕ) rest
        have h2:=Finset.card_insert_le wa.tt {wb.tt};simp at h2;omega
       have hclen:cws.length=k+3:=by
        rw [← List.length_map E.tt,← List.toFinset_card_of_nodup hnc,hfc,Finset.card_insert_of_notMem hzr];omega
       exact u4 hp hnc hwfc (hfc ▸ htl_tr) hle' hclen
      have hpor_pair:ls=0\/ls=wa.tt\/ls=wb.tt\/ls < z:=by
       rcases hpor_c with h0 | hm | hlt
       . exact Or.inl h0
       . simp only [Finset.mem_insert,Finset.mem_singleton] at hm
         rcases hm with h | h
         . exact Or.inr (Or.inl h)
         . exact Or.inr (Or.inr (Or.inl h))
       . exact Or.inr (Or.inr (Or.inr hlt))
      obtain ⟨l0,l1,post,hws | hws⟩:=M8 hwa_in hwb_in hwab
      . exact go hws hs hz hpor_pair hcut_child
      . exact go hws (by rw [hs,Finset.pair_comm]) (M4 M wa.tt wb.tt ▸ hz) (by tauto) hcut_child
    . exfalso
      have h0:=u4 hp hnd hwf htr hle (Nat.beq_eq.mp htight)
      simp [h0] at hcut0
    . have hpor_pair:ls=0\/ls=wa.tt\/ls=wb.tt\/ls < z:=by
       rcases hpor_c with h0 | hm | hlt
       . exact Or.inl h0
       . simp only [Finset.mem_insert,Finset.mem_singleton] at hm
         rcases hm with h | h
         . exact Or.inr (Or.inl h)
         . exact Or.inr (Or.inr (Or.inl h))
       . exact Or.inr (Or.inr (Or.inr hlt))
      obtain ⟨l0,l1,post,hws | hws⟩:=M8 hwa_in hwb_in hwab
      . obtain ⟨c,hc,rest_ex⟩:=go hws hs hz hpor_pair (fun _ _ hwfc hfc=>r4 hp hwfc (hfc ▸ htl_tr))
        exact ⟨c,List.mem_append_left _ hc,rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go hws (by rw [hs,Finset.pair_comm]) (M4 M wa.tt wb.tt ▸ hz) (by tauto)
         (fun _ _ hwfc hfc=>r4 hp hwfc (hfc ▸ htl_tr))
        exact ⟨c,List.mem_append_left _ hc,rest_ex⟩
  . have ha_mem:a_tt ∈ ws.map E.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
    obtain ⟨a,ha_in,rfl⟩:=List.mem_map.mp ha_mem
    have hz_props:=Finset.mem_filter.mp hz
    have hzeq:z=M^^^a.tt:=Finset.mem_singleton.mp hz_props.1
    have hws_le:ws.length ≤ k+3:=by
     rw [← List.length_map E.tt,← List.toFinset_card_of_nodup hnd,hs]
     have:=Finset.card_union_le ({a.tt}:Finset ℕ) rest;rw [Finset.card_singleton] at this;omega
    have hfr:g2 M z ws=true :=
     J6 hz_props.2.1 hz_props.2.2 (fun hm=>hout (List.mem_toFinset.mpr hm))
    have hpor_u:t1 ls a.tt z=true:=Pe ls a.tt z (by
     rcases hpor_c with h0 | hm | hlt
     . exact Or.inl h0
     . exact Or.inr (Or.inl (Finset.mem_singleton.mp hm))
     . exact Or.inr (Or.inr hlt))
    obtain ⟨l0,post,hws⟩:=List.append_of_mem ha_in
    let r:=l0++post
    have hperm:ws.Perm (a::r):=by rw [hws];exact List.perm_middle
    have hnd_ar:((a::r).map E.tt).Nodup:=(hperm.map E.tt).nodup_iff.mp hnd
    have ha_nr:a.tt ∉ r.map E.tt:=(List.nodup_cons.mp hnd_ar).1
    have hr_nd:(r.map E.tt).Nodup:=(List.nodup_cons.mp hnd_ar).2
    have hr_len:ws.length=r.length+1:=by simpa using hperm.length_eq
    have hwf_a:b9 M pairs lanes a:=hwf a ha_in
    have hwf_r:∀ w ∈ r,b9 M pairs lanes w:=fun w hw=>hwf w (hperm.mem_iff.mpr (by simp [hw]))
    let nw:E:=⟨z,m60^^^a.lo,m60^^^a.hi,a.hi&&&a.s1,a.s1,a.b,a.a,a.c⟩
    have hwf_nw:b9 M pairs lanes nw:=by
     subst hzeq
     exact Ri (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(hL_ok p h).1) hwf_a
    have henne:∀ v,v ∈ r.map E.tt<->v ∈ rest/\v≠a.tt:=by
     intro v
     have hbase:(ws.map E.tt).toFinset=insert a.tt (r.map E.tt).toFinset:=by
      ext x;simp [(hperm.map E.tt).mem_iff]
     have he:v ∈ insert a.tt (r.map E.tt).toFinset<->v ∈ ({a.tt}:Finset ℕ) ∪ rest:=by rw [← hbase,← hs]
     simp only [Finset.mem_insert,Finset.mem_union,Finset.mem_singleton,List.mem_toFinset] at he
     constructor
     . intro hv;have hne:v≠a.tt:=fun h=>ha_nr (h ▸ hv)
       rcases he.mp (Or.inr hv) with h1 | hr
       . exact absurd h1 hne
       . exact ⟨hr,hne⟩
     . rintro ⟨hv,hne⟩
       rcases he.mpr (Or.inr hv) with h1 | hr
       . exact absurd h1 hne
       . exact hr
    let keepA:Bool:=decide (a.tt ∈ rest)
    have hli:=Dw (nw:=nw) (fun p h=>(hL_ok p h).1) hwf_a hzeq rfl hz hperm hinv hge32 keepA
    have hstep_inv:=hli.1
    have hpz0_lt:=hli.2.1
    have hz_nr:z ∉ r.map E.tt:=fun hm=>hzr (henne z |>.mp hm).1
    have hz_na:z≠a.tt:=fun he=>hout (hs ▸ by simp [he])
    let cws:=if keepA then nw::a::r else nw::r
    let cpz:=if keepA then (pz - a.c) - a.c else pz - a.c
    have hnd_c:(cws.map E.tt).Nodup:=by
     cases hka:keepA <;> simp only [cws,hka,↓reduceIte,Bool.false_eq_true]
     . exact List.nodup_cons.mpr ⟨hz_nr,hr_nd⟩
     . exact List.nodup_cons.mpr ⟨by simp [nw,hz_na,hz_nr],List.nodup_cons.mpr ⟨ha_nr,hr_nd⟩⟩
    have hwfc:∀ w ∈ cws,b9 M pairs lanes w:=by
     cases hka:keepA <;> simp only [cws,hka,↓reduceIte,Bool.false_eq_true]
     . intro w hw;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_nw;exact hwf_r w hw
     . intro w hw;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_nw;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_a;exact hwf_r w hw
    have hfc:(cws.map E.tt).toFinset=insert z rest:=by
     cases hka:keepA <;> simp only [cws,hka,↓reduceIte,Bool.false_eq_true]
     . have ha':a.tt ∉ rest:=by simpa [keepA] using hka
       ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,henne,nw]
       constructor
       . rintro (rfl | ⟨hv,_⟩);exact Or.inl rfl;exact Or.inr hv
       . rintro (rfl | hv);exact Or.inl rfl;exact Or.inr ⟨hv,fun h=>ha' (h ▸ hv)⟩
     . have ha':a.tt ∈ rest:=by simpa [keepA] using hka
       ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,henne,nw]
       constructor
       . rintro (rfl | rfl | ⟨hv,_⟩);exact Or.inl rfl;exact Or.inr ha';exact Or.inr hv
       . rintro (rfl | hv);exact Or.inl rfl
         by_cases h1:v=a.tt
         . exact Or.inr (Or.inl h1)
         . exact Or.inr (Or.inr ⟨hv,h1⟩)
    have hlen_c:cws.length ≤ k+3:=by
     rw [← List.length_map E.tt,← List.toFinset_card_of_nodup hnd_c,hfc,Finset.card_insert_of_notMem hzr];omega
    have hcpz_gd:cpz&&&gd=gd:=w5 hL_ok hnd_c hwfc hstep_inv (hfc ▸ htl_tr) hle'
    have hpz0_gd:(pz - a.c)&&&gd=gd:=by
     rw [u2 lanes.length (pz - a.c) hpz0_lt]
     intro l hl
     have h32c:=(u2 lanes.length cpz hstep_inv.1).mp hcpz_gd l hl
     cases hka:keepA <;> simp only [cpz,hka,↓reduceIte,Bool.false_eq_true] at h32c
     . exact h32c
     . have hac_bl:=k5 hwf_a
       have hsa:=g7 lanes.length (pz - a.c) a.c hpz0_lt hac_bl.1
        (fun j hj=>by rw [(hli.2.2 j hj).2];have:=hge32 j hj;have:=(hac_bl.2 j hj).1;omega)
       rw [hsa.2 l hl] at h32c;omega
    have hcut:b5 true cws=m60:=r4 hp hwfc (hfc ▸ htl_tr)
    have hbase_cut:Nat.lor (Nat.lor 0 (b5 true l0)) (b5 true post)=b5 true r:=by
     simp [r,K3]
    have hun:⟨z,cpz,cws⟩ ∈ r9 M m60 gd true (k+3) ws.length ls pz ws a (Nat.lor 0 (b5 true l0)) r post:=by
     unfold r9
     have hpor':t1 ls a.tt (Nat.xor M a.tt)=true:=by simpa [t4,← hzeq] using hpor_u
     have hpz0':Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd=true:=Nat.beq_eq.mpr hpz0_gd
     have hfr':g2 M (Nat.xor M a.tt) ws=true:=by simpa [t4,← hzeq] using hfr
     simp only [hpor',Bool.not_true,Bool.false_eq_true,↓reduceIte,hpz0',hfr',List.mem_append]
     have hnw_eq:(⟨Nat.xor M a.tt,Nat.xor m60 a.lo,Nat.xor m60 a.hi,Nat.land a.hi a.s1,a.s1,a.b,a.a,a.c⟩:E)=nw:=by
      simp [nw,hzeq]
     have hbase_eq:Nat.lor (Nat.lor (Nat.lor 0 (b5 true l0)) (b5 true post)) a.s1=c8 true nw|||b5 true r:=by
      rw [hbase_cut,d5,Nat.or_comm];rfl
     rw [hnw_eq,hbase_eq,show Nat.xor M a.tt=z from hzeq.symm]
     cases hka:keepA <;> simp only [cws,cpz,hka,↓reduceIte,Bool.false_eq_true] at hnd_c hwfc hfc hlen_c hcpz_gd hcut ⊢
     . left
       have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr hws_le
       have hcut_b:Nat.beq (c8 true nw|||b5 true r) m60=true:=by simpa [Nat.beq_eq,j2] using hcut
       simp only [hle_b,hcut_b,Bool.and_self,↓reduceIte]
       exact hmem_chk (true&&Nat.beq ws.length (k+3)) (true&&Nat.beq (Nat.succ ws.length) (k+3)) z (pz - a.c) (nw::r) hnd_c hwfc hfc
        (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
        (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
     . right
       have hle_b:Nat.ble (Nat.succ ws.length) (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
       have hgd_b:Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
       simp only [hle_b,hgd_b,Bool.and_self,↓reduceIte]
       exact hmem_chk (true&&Nat.beq (Nat.succ ws.length) (k+3)) (true&&Nat.beq (Nat.succ (Nat.succ ws.length)) (k+3)) z ((pz - a.c) - a.c) (nw::a::r) hnd_c hwfc hfc
        (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
        (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
    have hmem_un:⟨z,cpz,cws⟩ ∈ l3 M m60 gd true (k+3) ws.length ls pz ws ws [] 0:=by
     have htmp:⟨z,cpz,cws⟩ ∈ l3 M m60 gd true (k+3) ws.length ls pz ws (l0++(a::post)) [] 0:=by
      apply Ff l0 [] 0 post ⟨z,cpz,cws⟩
      simpa [r] using hun
     rwa [← hws] at htmp
    unfold g5;simp only [Q4]
    have hne_cap:Nat.beq ws.length (k+4)=false:=by
     cases hb:Nat.beq ws.length (k+4)
     . rfl
     . have:=Nat.beq_eq.mp hb;omega
    simp only [hne_cap,Bool.false_eq_true,↓reduceIte]
    exact ⟨⟨z,cpz,cws⟩,List.mem_append_right _ hmem_un,zs',hle',hnd_c,hwfc,hstep_inv,hfc ▸ htl_por⟩
theorem Fb {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (ht0:target≠0) (ht1:target≠M)
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ e3 (b7 p.1) (d3 p.1) (target&&&p.1) (p.2 - 1) (avM_fn p.1)) :
  ∀ (k ls pz:ℕ) (zs:List ℕ) (ws:List E),
   (ws.map E.tt).Nodup->(∀ w ∈ ws,b9 M pairs lanes w) ->
   i8 avM_fn lanes k pz ws ->
   i1 (b7 M) (d3 M) target ls zs (ws.map E.tt).toFinset ->
   zs.length ≤ k ->
   Y M target (M^^^target) (2^pairs.length - 1) (f4 lanes.length) k ls pz ws=true:=by
 intro k;induction k with
 | zero =>
  intro ls pz zs ws hnd _ _ hpor hle
  have hz0:zs=[]:=List.eq_nil_of_length_eq_zero (by omega)
  subst hz0
  obtain ⟨x,rfl,hx⟩:=y5 hnd hpor
  simp [Y,L9,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro ls pz zs ws hnd _ _ hpor hle
   exact J1 hnd (q9 hpor) hle
  | succ k =>
   cases k with
   | zero =>
    intro ls pz zs ws hnd hwf _ hpor hle
    exact Eo hnd (fun w hw=>(hwf w hw).sub) ht0 ht1 (q9 hpor) hle
   | succ k =>
    intro ls pz zs ws hnd hwf hinv hpor hle
    change x2 M target (2^pairs.length - 1) (f4 lanes.length) (k+2)
     (Y M target (M^^^target) (2^pairs.length - 1) (f4 lanes.length) (k+2)) ls pz ws=true
    have hst:=N2 M target (2^pairs.length - 1) (f4 lanes.length) (k+2)
     (Y M target (M^^^target) (2^pairs.length - 1) (f4 lanes.length) (k+2)) ⟨ls,pz,ws⟩
    rw [hst,Bool.or_eq_true]
    by_cases hg:ws.map E.tt=[target]
    . left;simp [L9,hg]
    . right;rw [List.any_eq_true]
      obtain ⟨c,hc,zs',hle',hnc,hwfc,hinvc,hporc⟩:=Om hp hL_ok hnd hwf hinv hpor hle hg
      exact ⟨c,hc,ih c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
def h9 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if Nat.beq (Nat.land tt m) 0 then 1 else 0)+64*h9 tt rest
def i0 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if Nat.beq (Nat.land tt m) m then 1 else 0)+64*i0 tt rest
lemma Ed (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  x0 (h9 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=0):=by
 induction lanes with
 | nil=>exact ⟨by simp [h9],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  unfold h9
  have hbit:(if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) ≤ 1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [g9];simp only [List.getD_cons_zero]
     have hm:((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)+64*h9 tt rest) % 64 =
       (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0):=by omega
     rw [hm];refine ⟨hbit,fun he=>?_⟩
     simpa [Nat.beq_eq,e2] using he
    | succ l =>
     rw [g8]
     have hd:((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)+64*h9 tt rest)/64 =
       h9 tt rest:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma Ee (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  x0 (i0 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1):=by
 induction lanes with
 | nil=>exact ⟨by simp [i0],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  unfold i0
  have hbit:(if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) ≤ 1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [g9];simp only [List.getD_cons_zero]
     have hm:((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)+64*i0 tt rest) % 64 =
       (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0):=by omega
     rw [hm];refine ⟨hbit,fun he=>?_⟩
     simpa [Nat.beq_eq,e2] using he
    | succ l =>
     rw [g8]
     have hd:((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)+64*i0 tt rest)/64 =
       i0 tt rest:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma M1 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List E} (hwf:∀ w ∈ ws,b9 M pairs lanes w) (hlen:ws.length ≤ 63) :
  V ws < 64^lanes.length /\
  ∀ l < lanes.length,a7 (V ws) l=d2 ws l/\d2 ws l ≤ ws.length:=by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp [V,d2,z3],by simp [d2]⟩⟩
 | cons w rest ih =>
  have hwf_w:=hwf w (by simp)
  have hwf_r:∀ x ∈ rest,b9 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  have ⟨hlt_r,hl_r⟩:=ih hwf_r (by simp only [List.length_cons] at hlen;omega)
  have hc_bl:=k5 hwf_w
  have hadd:=I4 lanes.length w.c (V rest) hc_bl.1 hlt_r (fun l hl=>by
   have:=(hc_bl.2 l hl).1;have:=(hl_r l hl).1;have:=(hl_r l hl).2
   simp only [List.length_cons] at hlen;omega)
  refine ⟨hadd.1,fun l hl=>?_⟩
  change a7 (w.c+V rest) l=a7 w.c l+d2 rest l /\
   a7 w.c l+d2 rest l ≤ rest.length+1
  rw [hadd.2 l hl,(hl_r l hl).1]
  have:=(hc_bl.2 l hl).1;have:=(hl_r l hl).2
  exact ⟨rfl,by omega⟩
end Soundness
section CircP
def d4:ℕ:=36
def d1:ℕ:=68719476735
def e0:ℕ:=4635266451
lemma Pb:d1=2^d4 - 1:=by decide +kernel
lemma m2 (r:ℕ):d1.testBit r=decide (r < d4):=by
 rw [Pb,Nat.testBit_two_pow_sub_one]
def M9:List (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def Zm (p:Fin 6×Fin 6):List Bool:=PEqualNP.Represents.oneEach p.1 p.2
def k9:List (List Bool):=M9.map Zm
def F:List ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def G4 (M:ℕ):Finset ℕ:=(F.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def z5 (M k:ℕ):Prop:=¬ e3 (b7 M) (d3 M) (e0&&&M) k (G4 M)
def v3 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:E):Bool :=
 Nat.beq (Nat.land w.tt M) w.tt&&!Nat.beq w.tt 0&&!Nat.beq w.tt M &&
 Nat.beq w.lo (e9 pairs w.tt)&&Nat.beq w.hi (f6 pairs w.tt) &&
 Nat.beq w.s1 (Nat.xor w.lo w.hi)&&Nat.beq w.s0 (Nat.land w.lo w.s1) &&
 Nat.beq w.a (h9 w.tt lanes)&&Nat.beq w.b (i0 w.tt lanes) &&
 Nat.beq w.c (Nat.lor w.a w.b)
def v5 (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:ℕ):E :=
 let lo:=e9 pairs w
 let hi:=f6 pairs w
 let s1:=Nat.xor lo hi
 let s0:=Nat.land lo s1
 let a:=h9 w lanes
 let b:=i0 w lanes
 ⟨w,lo,hi,s0,s1,a,b,Nat.lor a b⟩
def i6:List ℕ->List ℕ->List ℕ
 | [],acc=>acc.reverse
 | x::xs,acc=>if acc.contains x then i6 xs acc else i6 xs (x::acc)
lemma L8 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:E}
  (h:v3 M pairs lanes w=true):b9 M pairs lanes w:=by
 unfold v3 at h
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,e2,d5,t4] at h
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,ha⟩,hb⟩,hc⟩:=h
 refine ⟨hsub,hlo,hhi,hs1,hs0,?_,?_,hc⟩
 . rw [ha];exact Ed w.tt lanes
 . rw [hb];exact Ee w.tt lanes
def f9 (w:List Bool) (g:Gate):List Bool :=
 w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def c4 (E:List (List Bool)) (i:ℕ):ℕ:=l4 (E.map fun w=>w.getD i false)
theorem Fj (E:List (List Bool)) (i r:ℕ) :
  (E.map fun w=>w.getD i false).getD r false=(E.getD r []).getD i false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map];cases E[r]? <;> simp
theorem i9 (E:List (List Bool)) (i r:ℕ) :
  (c4 E i).testBit r=(E.getD r []).getD i false:=by
 rw [c4,D7,Fj]
theorem E0 {E:List (List Bool)} {r:ℕ} (h:r < E.length):E.getD r [] ∈ E:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some]
 exact List.getElem_mem h
theorem D9 {E:List (List Bool)} {r:ℕ} (h:E.length ≤ r):E.getD r []=[]:=by
 simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none h]
theorem Fl {w:List Bool} {g:Gate} {i:ℕ} (hi:i≠w.length) :
  (f9 w g).getD i false=w.getD i false:=by
 simp only [f9,List.getD_eq_getElem?_getD]
 rcases Nat.lt_or_gt_of_ne hi with h | h
 . rw [List.getElem?_append_left h]
 . rw [List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by omega)]
theorem Fk {w:List Bool} {g:Gate} :
  (f9 w g).getD w.length false=g.op.eval (g.inputs.map fun i=>w.getD i false):=by
 simp [f9,List.getD_eq_getElem?_getD]
theorem K7 (E:List (List Bool)) (g:Gate) (r:ℕ) :
  (E.map (fun w=>f9 w g)).getD r []=if r < E.length then f9 (E.getD r []) g else []:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 by_cases h:r < E.length
 . simp [h]
 . simp [h]
theorem E4 {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L) (g:Gate) {i:ℕ}
  (hi:i≠L):c4 (E.map (fun w=>f9 w g)) i=c4 E i:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [i9,i9,K7]
 by_cases h:r < E.length
 . simp only [h,↓reduceIte];rw [Fl (by rw [hl _ (E0 h)];exact hi)]
 . simp only [h,↓reduceIte];rw [D9 (Nat.le_of_not_lt h)]
theorem Og {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L) {i:ℕ}
  (hi:L ≤ i):c4 E i=0:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [i9,Nat.zero_testBit]
 by_cases h:r < E.length
 . exact List.getD_eq_default _ _ (by rw [hl _ (E0 h)];exact hi)
 . rw [D9 (Nat.le_of_not_lt h)];rfl
theorem Pr {E:List (List Bool)} (hN:E.length=d4) (i r:ℕ) (hr:d4 ≤ r) :
  (c4 E i).testBit r=false:=by
 rw [i9,D9 (by omega)];rfl
lemma M5 {x:ℕ} (hx:∀ r,d4 ≤ r->x.testBit r=false):x&&&d1=x:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_land,m2]
 by_cases h:r < d4 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
lemma N1 {x:ℕ} (hx:∀ r,d4 ≤ r->x.testBit r=false):x|||d1=d1:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_lor,m2]
 by_cases h:r < d4 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
def E5 (g:Gate):Prop :=
 g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length ≤ 2
theorem k7 {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L)
  (hN:E.length=d4) (g:Gate) (z:ℕ)
  (hz:∀ r,(r < d4->z.testBit r =
    g.op.eval (g.inputs.map fun i=>(E.getD r []).getD i false)) /\
   (d4 ≤ r->z.testBit r=false)) :
  c4 (E.map (fun w=>f9 w g)) L=z:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [i9,K7]
 by_cases h:r < E.length
 . simp only [h,↓reduceIte]
   have:=Fk (w:=E.getD r []) (g:=g)
   rw [hl _ (E0 h)] at this
   rw [this,(hz r).1 (hN ▸ h)]
 . simp only [h,↓reduceIte];rw [(hz r).2 (by omega)];rfl
theorem Oj {E:List (List Bool)} {L:ℕ} (hl:∀ w ∈ E,w.length=L)
  (hN:E.length=d4) (av:Finset ℕ) (hinv:∀ i,d7 d1 av (c4 E i))
  (g:Gate) (hg:E5 g) :
  ∃ z,(d7 d1 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ b7 d1 a b) \/
    (∃ a ∈ av,z ∈ d3 d1 a)) /\
   c4 (E.map (fun w=>f9 w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g
 obtain ⟨hop,hlen⟩:=hg
 simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hop
 simp only at hlen
 have hi:=Pr hN
 have hmk:∀ r,d4 ≤ r->d1.testBit r=false:=fun r hr=>by rw [m2];simp;omega
 have hmk':∀ r,r < d4->d1.testBit r=true:=fun r hr=>by rw [m2];simp;omega
 match inputs,hlen with
 | [],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨d1,Or.inl (Or.inr (Or.inl rfl)),k7 hl hN _ _ ?_⟩
    intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],hmk r⟩
  . refine ⟨0,Or.inl (Or.inl rfl),k7 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [GateOp.eval],fun _=>by simp⟩
  . refine ⟨d1,Or.inl (Or.inr (Or.inl rfl)),k7 hl hN _ _ ?_⟩
    intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],hmk r⟩
 | [i],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨c4 E i,Or.inl (hinv i),k7 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [i9,GateOp.eval],hi i r⟩
  . refine ⟨c4 E i,Or.inl (hinv i),k7 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [i9,GateOp.eval],hi i r⟩
  . refine ⟨d1^^^c4 E i,?_,k7 hl hN _ _ ?_⟩
    . rcases hinv i with h0 | h1 | hmem
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases hz0:d1^^^c4 E i=0
        . exact Or.inl (Or.inl hz0)
        . by_cases hz1:d1^^^c4 E i=d1
          . exact Or.inl (Or.inr (Or.inl hz1))
          . exact Or.inr (Or.inr ⟨c4 E i,hmem,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,i9,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,hmk r hr,hi i r hr]⟩
 | [i,j],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨c4 E i&&&c4 E j,?_,k7 hl hN _ _ ?_⟩
    . by_cases hz0:c4 E i&&&c4 E j=0
      . exact Or.inl (Or.inl hz0)
      . by_cases hz1:c4 E i&&&c4 E j=d1
        . exact Or.inl (Or.inr (Or.inl hz1))
        . rcases hinv i with hi0 | hi1 | him
          . simp [hi0] at hz0
          . left;rw [hi1,Nat.and_comm,M5 (hi j)];exact hinv j
          . rcases hinv j with hj0 | hj1 | hjm
            . simp [hj0] at hz0
            . left;rw [hj1,M5 (hi i)];exact hinv i
            . by_cases he:c4 E i=c4 E j
              . left;rw [he,Nat.and_self];exact hinv j
              . exact Or.inr (Or.inl ⟨_,him,_,hjm,he,Finset.mem_filter.mpr ⟨by simp,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun _=>by simp [i9,GateOp.eval],fun hr=>by simp [hi i r hr]⟩
  . refine ⟨c4 E i|||c4 E j,?_,k7 hl hN _ _ ?_⟩
    . by_cases hz0:c4 E i|||c4 E j=0
      . exact Or.inl (Or.inl hz0)
      . by_cases hz1:c4 E i|||c4 E j=d1
        . exact Or.inl (Or.inr (Or.inl hz1))
        . rcases hinv i with hi0 | hi1 | him
          . left;rw [hi0,Nat.zero_or];exact hinv j
          . rw [hi1,Nat.or_comm,N1 (hi j)] at hz1;exact absurd rfl hz1
          . rcases hinv j with hj0 | hj1 | hjm
            . left;rw [hj0,Nat.or_zero];exact hinv i
            . rw [hj1,N1 (hi i)] at hz1;exact absurd rfl hz1
            . by_cases he:c4 E i=c4 E j
              . left;rw [he,Nat.or_self];exact hinv j
              . exact Or.inr (Or.inl ⟨_,him,_,hjm,he,Finset.mem_filter.mpr ⟨by simp,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun _=>by simp [i9,GateOp.eval],fun hr=>by simp [hi i r hr,hi j r hr]⟩
  . refine ⟨d1^^^c4 E i,?_,k7 hl hN _ _ ?_⟩
    . rcases hinv i with h0 | h1 | hmem
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases hz0:d1^^^c4 E i=0
        . exact Or.inl (Or.inl hz0)
        . by_cases hz1:d1^^^c4 E i=d1
          . exact Or.inl (Or.inr (Or.inl hz1))
          . exact Or.inr (Or.inr ⟨c4 E i,hmem,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,i9,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,hmk r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
def x1 (gs:List Gate) (E:List (List Bool)):List (List Bool) :=
 gs.foldl (fun E g=>E.map (fun w=>f9 w g)) E
theorem Ol (gs:List Gate) :
  ∀ E,x1 gs E=E.map (fun w=>gs.foldl f9 w):=by
 induction gs with
 | nil=>intro E;simp [x1]
 | cons g gs ih=>intro E;show x1 gs (E.map (fun w=>f9 w g))=_;rw [ih,List.map_map];rfl
theorem Pf (gs:List Gate) (hg:∀ g ∈ gs,E5 g)
  (ht0:e0≠0) (ht1:e0≠d1) :
  ∀ (L:ℕ) (E:List (List Bool)) (av:Finset ℕ),(∀ w ∈ E,w.length=L)->E.length=d4 ->
   (∀ i,d7 d1 av (c4 E i))->∀ o,c4 (x1 gs E) o=e0 ->
   e3 (b7 d1) (d3 d1) e0 gs.length av:=by
 induction gs with
 | nil =>
  intro L E av _ _ hinv o ho
  rcases (ho ▸ hinv o) with h0 | h1 | hmem
  . exact absurd h0 ht0
  . exact absurd h1 ht1
  . exact hmem
 | cons g gs ih =>
  intro L E av hl hN hinv o ho
  obtain ⟨z,hz,hbz⟩:=Oj hl hN av hinv g (hg g (by simp))
  have hl':∀ w ∈ E.map (fun w=>f9 w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,hw0,rfl⟩:=List.mem_map.mp hw;simp [f9,hl w0 hw0]
  have hN':(E.map (fun w=>f9 w g)).length=d4:=by simp [hN]
  rw [List.length_cons]
  rcases hz with hin | ⟨a,ha,b,hb,hab,hz⟩ | ⟨a,ha,hz⟩
  . have hinv':∀ i,d7 d1 av (c4 (E.map (fun w=>f9 w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact hin
     . rw [E4 hl g hi];exact hinv i
    exact Or.inl (ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ av hl' hN' hinv' o ho)
  . have hinv':∀ i,d7 d1 (insert z av) (c4 (E.map (fun w=>f9 w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [E4 hl g hi]
       rcases hinv i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,
     ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
  . have hinv':∀ i,d7 d1 (insert z av) (c4 (E.map (fun w=>f9 w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [E4 hl g hi]
       rcases hinv i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    exact Or.inr (Or.inr ⟨a,ha,z,hz,
     ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma Yu:k9.length=d4:=by decide +kernel
lemma Q3:∀ w ∈ k9,w.length=12:=by decide +kernel
lemma D0:e0≠0/\e0≠d1/\e0&&&d1=e0:=by decide +kernel
lemma Pu:(List.range 12).all (fun i =>
  let x:=c4 k9 i
  Nat.beq x 0||Nat.beq x d1||(F.map (fun u=>Nat.land u d1)).contains x)=true:=by decide +kernel
lemma Pt:l4 (M9.map (fun p=>(4635266451:ℕ).testBit (6*p.1.val+p.2.val)))=e0:=by decide +kernel
def m1 (i j w:Nat):Nat :=
 if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j))
theorem Ep (i j w k:Nat) :
  (m1 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 by_cases eqij:i=j
 . subst j
   simp [m1]
 by_cases ki:k=i
 . subst k
   simp only [Equiv.swap_apply_left]
   by_cases h:w.testBit i=w.testBit j
   . simpa only [m1,if_pos h] using h
   . simp only [m1,if_neg h,Nat.testBit_xor,Nat.testBit_lor,
      Nat.testBit_two_pow_self,Bool.true_or]
     cases a:w.testBit i <;> cases b:w.testBit j <;> simp_all
 by_cases kj:k=j
 . subst k
   simp only [Equiv.swap_apply_right]
   by_cases h:w.testBit i=w.testBit j
   . simpa only [m1,if_pos h] using h.symm
   . simp only [m1,if_neg h,Nat.testBit_xor,Nat.testBit_lor,
      Nat.testBit_two_pow_self,Bool.or_true]
     cases a:w.testBit i <;> cases b:w.testBit j <;> simp_all
 . rw [Equiv.swap_apply_of_ne_of_ne ki kj]
   unfold m1
   split
   . rfl
   . simp [Nat.testBit_xor,Nat.testBit_lor,Nat.testBit_two_pow_of_ne (Ne.symm ki),
      Nat.testBit_two_pow_of_ne (Ne.symm kj)]
def e8:List (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>m1 i j (e8 xs w)
def D2:List (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (D2 xs)
theorem w3 (xs:List (Nat×Nat)) (w k:Nat) :
  (e8 xs w).testBit k=w.testBit (D2 xs k):=by
 induction xs generalizing k with
 | nil=>rfl
 | cons p tail ih =>
  rcases p with ⟨i,j⟩
  exact (Ep i j _ k).trans (ih _)
theorem Em (xs:List (Nat×Nat)):Function.Injective (e8 xs):=by
 intro x y eq
 apply Nat.eq_of_testBit_eq
 intro k
 obtain ⟨j,rfl⟩:=(D2 xs).surjective k
 simpa only [w3] using congrArg (fun z:Nat=>z.testBit j) eq
theorem El (xs:List (Nat×Nat)) (a b:Nat) :
  e8 xs (a&&&b)=e8 xs a&&&e8 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [w3,Nat.testBit_land]
theorem Es (xs:List (Nat×Nat)) (a b:Nat) :
  e8 xs (a|||b)=e8 xs a|||e8 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [w3,Nat.testBit_lor]
theorem En (xs:List (Nat×Nat)) (a b:Nat) :
  e8 xs (a^^^b)=e8 xs a^^^e8 xs b:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp only [w3,Nat.testBit_xor]
theorem Ef (xs:List (Nat×Nat)):e8 xs 0=0:=by
 apply Nat.eq_of_testBit_eq
 intro j
 simp [w3]
theorem Ea (xs:List (Nat×Nat)) (m g:Nat) (k:Nat) (s:Finset Nat) :
  e3 (b7 m) (d3 m) g k s ->
  e3 (b7 (e8 xs m)) (d3 (e8 xs m))
   (e8 xs g) k (s.image (e8 xs)):=by
 let f:=e8 xs
 have fi:Function.Injective f:=Em xs
 have z0:f 0=0:=Ef xs
 have proper {x:Nat} (hn:x≠0/\x≠m):f x≠0/\f x≠f m :=
  ⟨fun eq=>hn.1 (fi (eq.trans z0.symm)),fun eq=>hn.2 (fi eq)⟩
 induction k generalizing s with
 | zero =>
  intro h
  exact Finset.mem_image_of_mem f h
 | succ k ih =>
  rintro (skip | ⟨a,ha,b,hb,ne,z,hz,next⟩ | ⟨a,ha,z,hz,next⟩)
  . exact Or.inl (ih s skip)
  . obtain ⟨member,pr⟩:=Finset.mem_filter.mp hz
    refine Or.inr (Or.inl ⟨f a,Finset.mem_image_of_mem f ha,f b,Finset.mem_image_of_mem f hb,
     fun e=>ne (fi e),f z,Finset.mem_filter.mpr ⟨?_,proper pr⟩,?_⟩)
    . rcases Finset.mem_insert.mp member with rfl | h
      . exact Finset.mem_insert.mpr (Or.inl (El xs a b))
      . rcases Finset.mem_singleton.mp h with rfl
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Es xs a b)))
    . simpa only [Finset.image_insert] using ih _ next
  . obtain ⟨member,pr⟩:=Finset.mem_filter.mp hz
    refine Or.inr (Or.inr ⟨f a,Finset.mem_image_of_mem f ha,f z,Finset.mem_filter.mpr
     ⟨?_,proper pr⟩,?_⟩)
    . rcases Finset.mem_singleton.mp member with rfl
      exact Finset.mem_singleton.mpr (En xs m a)
    . simpa only [Finset.image_insert] using ih _ next
def d9 (M:ℕ) (A:List ℕ):Finset ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def H (M:ℕ) (A:List ℕ) (k:ℕ):Prop :=
 ¬ e3 (b7 M) (d3 M) (e0&&&M) k (d9 M A)
def u8:List ℕ->ℕ->List ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::u8 xs (am/2) else u8 xs (am/2)
def B (am:ℕ):List ℕ:=u8 F am
theorem a5 {M k:ℕ} (h:H M F k):z5 M k:=h
theorem Oy {M:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A'):d9 M A ⊆ d9 M A':=by
 intro x hx
 simp only [d9,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx ⊢
 obtain ⟨⟨a,ha,rfl⟩,h0,h1⟩:=hx
 exact ⟨⟨a,h a ha,rfl⟩,h0,h1⟩
theorem I2 {M k:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A')
  (h':H M A' k):H M A k :=
 fun hb=>h' (w6 hb (Oy h))
theorem b6 {M k:ℕ} {A A':List ℕ} (h:A.all (fun a=>A'.contains a)=true)
  (h':H M A' k):H M A k :=
 I2 (fun a ha=>List.contains_iff_mem.mp (List.all_eq_true.mp h a ha)) h'
theorem K2 (L:List ℕ):∀ (am a:ℕ),a ∈ u8 L am->a ∈ L:=by
 induction L with
 | nil=>intro am a ha;simp [u8] at ha
 | cons x xs ih =>
  intro am a ha
  simp only [u8] at ha
  split_ifs at ha
  . rcases List.mem_cons.mp ha with rfl | h'
    . exact List.mem_cons.mpr (Or.inl rfl)
    . exact List.mem_cons.mpr (Or.inr (ih _ _ h'))
  . exact List.mem_cons.mpr (Or.inr (ih _ _ ha))
theorem a6 (am:ℕ) {M k:ℕ} (h:z5 M k):H M (B am) k :=
 I2 (fun a ha=>K2 F am a ha) h
def U (M:ℕ) (A:List ℕ) (K:ℕ) (req:List ℕ):Prop :=
 ∀ (zs:List ℕ) (S:Finset ℕ),zs.length ≤ K->S ⊆ d9 M A->(∀ r ∈ req,r&&&M ∈ S) ->
  ¬ i1 (b7 M) (d3 M) (e0&&&M) 0 zs S
theorem j8 {M K:ℕ} {A:List ℕ} (h:U M A K []) :
  H M A K:=by
 intro hb
 obtain ⟨zs,hle,S,hS,hpor⟩:=Fa hb
 exact h zs S hle hS (fun _ hr=>nomatch hr) hpor
theorem e5 (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
  (hA:A.all (fun a=>a==w||A'.contains a)=true)
  (h1:U M A' K req) (h2:U M A K (w::req)):U M A K req:=by
 intro zs S hle hS hreq hpor
 by_cases hw:w&&&M ∈ S
 . refine h2 zs S hle hS ?_ hpor
   intro r hr
   rcases List.mem_cons.mp hr with rfl | hr'
   . exact hw
   . exact hreq r hr'
 . refine h1 zs S hle ?_ hreq hpor
   intro x hx
   have hxA:=hS hx
   simp only [d9,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hxA ⊢
   obtain ⟨⟨a,ha,rfl⟩,h0,h1'⟩:=hxA
   refine ⟨⟨a,?_,rfl⟩,h0,h1'⟩
   have hb:=List.all_eq_true.mp hA a ha
   simp only [Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at hb
   rcases hb with rfl | hmem
   . exact absurd hx hw
   . exact hmem
def c2 (M:ℕ) (req:List ℕ) (l:List E):Bool :=
 req.all (fun r=>(l.map E.tt).contains (Nat.land r M))
def X (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ):List E :=
 let pairs:=j4 M target (List.range d4)
 let raw:=(A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)
 (i6 raw []).map (v5 pairs lanes)
def k0 (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)) (inpw:List E)
  (A:List ℕ):Bool :=
 let pairs:=j4 M target (List.range d4)
 Nat.beq (Nat.land M d1) M &&
 Nat.beq target (Nat.land e0 M)&&!Nat.beq target 0&&!Nat.beq target M &&
 Nat.beq ngoal (Nat.xor M target) &&
 Nat.beq m60 (2^pairs.length - 1) &&
 Nat.beq guard (f4 lanes.length) &&
 Nat.beq binit (j0 K lanes) &&
 Nat.ble K 18 &&
 lanes.all (fun p=>Nat.beq (Nat.land p.1 M) p.1 &&
  !Nat.beq (Nat.land e0 p.1) 0&&!Nat.beq (Nat.land e0 p.1) p.1 &&
  Nat.ble 1 p.2&&Nat.ble p.2 (13+K)) &&
 decide (inpw.map E.tt).Nodup &&
 inpw.all (v3 M pairs lanes) &&
 A.all (fun x=>let y:=Nat.land x M;Nat.beq y 0||Nat.beq y M||(inpw.map E.tt).contains y) &&
 inpw.all (fun w=>(A.map (fun x=>Nat.land x M)).contains w.tt)
theorem D1 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List E}
  {A req:List ℕ}
  (hchk:k0 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (hRoots:((inpw.sublists.filter (fun l=>c2 M req l&&a2 m60 guard binit K l)).map
   (fun l=>(⟨0,Nat.sub binit (V l),l⟩:J))).all
   (fun s=>!Y M target ngoal m60 guard K s.ls s.pz s.ws)=true) :
  U M A K req:=by
 unfold k0 at hchk
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,e2,t4,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ht_eq⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK13⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=hchk
 have ht0:target≠0:=fun he=>by simp [he] at ht0_b
 have ht1:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=j4 M target (List.range d4)
 have hpairs:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=J9 M target (List.range d4)
 have hL_props:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ e3 (b7 p.1) (d3 p.1) (target&&&p.1) (p.2 - 1) (d9 p.1 A):=by
  intro p hp
  obtain ⟨⟨⟨⟨hp_sub,htp0⟩,htp1⟩,hp1⟩,_⟩:=hL_chk p hp
  have htp_eq:target&&&p.1=e0&&&p.1:=by
   rw [ht_eq,Nat.and_assoc,Nat.and_comm M p.1,hp_sub]
  refine ⟨hp_sub,?_,?_,hp1,?_⟩
  . rw [htp_eq];intro he;simp [he] at htp0
  . rw [htp_eq];intro he;simp [he] at htp1
  . rw [htp_eq];exact hL p hp
 have hL_bnd:∀ p ∈ lanes,1 ≤ p.2/\p.2 ≤ 13+K:=by
  intro p hp
  have hc:=hL_chk p hp
  exact ⟨hc.1.2,hc.2⟩
 intro zs S hzs_le hS_sub hreq hpor
 rw [← ht_eq] at hpor
 let l:=inpw.filter (fun w=>decide (w.tt ∈ S))
 have hl_sub:l ∈ inpw.sublists:=List.mem_sublists.mpr List.filter_sublist
 have hl_nd:(l.map E.tt).Nodup:=by
  have hsubl:(l.map E.tt).Sublist (inpw.map E.tt):=List.Sublist.map E.tt List.filter_sublist
  exact hnd_inpw.sublist hsubl
 have hwf_l:∀ w ∈ l,b9 M pairs lanes w:=fun w hw =>
  L8 (hwf_inpw w (List.mem_filter.mp hw).1)
 have hl_fs:(l.map E.tt).toFinset=S:=by
  ext x;simp only [l,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  . rintro ⟨w,⟨_,hwS⟩,rfl⟩;exact hwS
  . intro hxS
    have hx_av:=hS_sub hxS
    simp only [d9,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx_av
    rcases hx_av with ⟨⟨u,hu_in,rfl⟩,hx0,hx1⟩
    rcases hcov_inpw u hu_in with (h0 | h1) | hmem
    . exact absurd h0 hx0
    . exact absurd h1 hx1
    . obtain ⟨w,hw_in,hw_tt⟩:=List.mem_map.mp hmem
      exact ⟨w,⟨hw_in,hw_tt.symm ▸ hxS⟩,hw_tt⟩
 have hpor':i1 (b7 M) (d3 M) target 0 zs (l.map E.tt).toFinset:=hl_fs ▸ hpor
 have htr':=q9 hpor'
 have hcard_l:l.length ≤ K+1:=by
  have:=l8 htr'
  rw [List.toFinset_card_of_nodup hl_nd,List.length_map] at this;omega
 have hbi:=I6 K lanes (by omega)
  (fun p hp=>⟨(hL_bnd p hp).1,by have:=(hL_bnd p hp).2;omega⟩)
 have hsc:=M1 hwf_l (by omega)
 have hsub_bi:=g7 lanes.length (j0 K lanes) (V l) hbi.1 hsc.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc.2 idx hidx).1];have:=(hsc.2 idx hidx).2;omega)
 have hinv_l:i8 (fun M'=>d9 M' A) lanes K (binit - V l) l:=by
  rw [hbinit]
  refine ⟨hsub_bi.1,fun idx hidx=>?_⟩
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have hlp:=hL_props _ hmem
  have hlb:=hL_bnd _ hmem
  rw [hsub_bi.2 idx hidx,hbi.2 idx hidx,(hsc.2 idx hidx).1]
  have hsl:=(hsc.2 idx hidx).2
  refine ⟨by omega,0,d9 (lanes.getD idx (0,0)).1 A,Finset.Subset.refl _,?_,by omega⟩
  intro w hw
  have hw_inpw:w ∈ inpw:=(List.mem_filter.mp hw).1
  obtain ⟨u,hu_in,hu_eq⟩:=List.mem_map.mp (hsub_inpw w hw_inpw)
  have hwm:w.tt&&&(lanes.getD idx (0,0)).1=u&&&(lanes.getD idx (0,0)).1:=by
   rw [← hu_eq,Nat.and_assoc,Nat.and_comm M _,hlp.1]
  rw [hwm]
  by_cases h0:u&&&(lanes.getD idx (0,0)).1=0
  . exact Or.inl h0
  . by_cases h1:u&&&(lanes.getD idx (0,0)).1=(lanes.getD idx (0,0)).1
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu_in,rfl⟩),h0,h1⟩))
 have hgd_l:(binit - V l)&&&guard=guard:=by
  rw [hguard]
  exact w5 (avM_fn:=fun M'=>d9 M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
 have hne:l.isEmpty=false:=by
  cases hl:l
  . exfalso
    have h1:=r4 hpairs hwf_l htr'
    rw [hl,r8] at h1
    have hp_pos:0 < pairs.length:=by
     have hpos:∃ b < d4,M.testBit b=true/\target.testBit b=true:=by
      by_contra hall;push Not at hall
      apply ht0;apply Nat.eq_of_testBit_eq;intro b
      rw [Nat.zero_testBit]
      by_cases hb':b < d4
      . by_cases hMb:M.testBit b=true
        . exact Bool.eq_false_iff.mpr (hall b hb' hMb)
        . have hm0:M.testBit b=false:=Bool.eq_false_iff.mpr hMb
          rw [ht_eq,Nat.testBit_land,hm0,Bool.and_false]
      . have hMb:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) hM_sub
         rw [Nat.testBit_land,m2] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     have hneg:∃ b < d4,M.testBit b=true/\target.testBit b=false:=by
      by_contra hall;push Not at hall
      apply ht1;apply Nat.eq_of_testBit_eq;intro b
      by_cases hb':b < d4
      . by_cases hMb:M.testBit b=true
        . have htb:target.testBit b=true:=by
           cases h:target.testBit b
           . exact absurd h (hall b hb' hMb)
           . rfl
          rw [htb,hMb]
        . have hm0:M.testBit b=false:=Bool.eq_false_iff.mpr hMb
          rw [ht_eq,Nat.testBit_land,hm0,Bool.and_false]
      . have hMb:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) hM_sub
         rw [Nat.testBit_land,m2] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     obtain ⟨p,hp1,hp2,hp3⟩:=hpos
     obtain ⟨q,hq1,hq2,hq3⟩:=hneg
     have hmem:(p,q) ∈ pairs:=by
      simp only [pairs,j4,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
       Bool.and_eq_true,Bool.not_eq_true']
      exact ⟨p,⟨hp1,hp2,hp3⟩,q,⟨hq1,hq2,hq3⟩,rfl⟩
     exact List.length_pos_of_mem hmem
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
    omega
  . rfl
 have hok:a2 m60 guard binit K l=true:=by
  unfold a2
  simp only [hne,Bool.not_false,Bool.true_and,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,e2]
  refine ⟨⟨⟨hcard_l,hgd_l⟩,?_⟩,?_⟩
  . rw [hm60]
    cases hlen:Nat.beq l.length (K+1)
    . simp only [Bool.not_false];exact r4 hpairs hwf_l htr'
    . simp only [Bool.not_true];exact u4 hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
  . split_ifs with h
    . rw [hm60];exact C8 hpairs hl_nd hwf_l htr' hzs_le h
    . rfl
 have hreq_l:c2 M req l=true:=by
  simp only [c2,List.all_eq_true,e2,List.contains_iff_mem]
  intro r hr
  have hrS:=hreq r hr
  rw [← hl_fs] at hrS
  exact List.mem_toFinset.mp hrS
 have hl_root:l ∈ inpw.sublists.filter (fun l=>c2 M req l&&a2 m60 guard binit K l) :=
  List.mem_filter.mpr ⟨hl_sub,by simp [hreq_l,hok]⟩
 have h1:=Fb (avM_fn:=fun M'=>d9 M' A) ht0 ht1 hpairs hL_props K 0
  (binit - V l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
 rw [← hngoal,← hm60,← hguard] at h1
 have h2:=List.all_eq_true.mp hRoots ⟨0,Nat.sub binit (V l),l⟩ (List.mem_map.mpr ⟨l,hl_root,rfl⟩)
 change !Y M target ngoal m60 guard K 0 (binit - V l) l=true at h2
 rw [h1] at h2;exact Bool.noConfusion h2
theorem Ej (M:ℕ) (p:List E->Bool) (L:List (List E)) :
  L.filter (fun l=>c2 M [] l&&p l)=L.filter p:=by
 have h:(fun l=>c2 M [] l&&p l)=p:=by
  funext l;simp [c2]
 rw [h]
theorem Fg {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List E}
  {A:List ℕ}
  (hchk:k0 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (hRoots:((inpw.sublists.filter (a2 m60 guard binit K)).map
   (fun l=>(⟨0,Nat.sub binit (V l),l⟩:J))).all
   (fun s=>!Y M target ngoal m60 guard K s.ls s.pz s.ws)=true) :
  H M A K:=by
 refine j8 (D1 (req:=[]) hchk hL ?_)
 rw [Ej];exact hRoots
def a3 (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)):Bool :=
 let pairs:=j4 M target (List.range d4)
 Nat.beq (Nat.land M d1) M &&
 Nat.beq target (Nat.land e0 M)&&!Nat.beq target 0&&!Nat.beq target M &&
 Nat.beq ngoal (Nat.xor M target) &&
 Nat.beq m60 (2^pairs.length - 1) &&
 Nat.beq guard (f4 lanes.length) &&
 Nat.beq binit (j0 K lanes) &&
 Nat.ble K 18 &&
 lanes.all (fun p=>Nat.beq (Nat.land p.1 M) p.1 &&
  !Nat.beq (Nat.land e0 p.1) 0&&!Nat.beq (Nat.land e0 p.1) p.1 &&
  Nat.ble 1 p.2&&Nat.ble p.2 (13+K))
theorem Ex (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)) (inpw:List E)
  (A:List ℕ) :
  k0 M target ngoal m60 guard binit K lanes inpw A =
   (a3 M target ngoal m60 guard binit K lanes &&
   decide (inpw.map E.tt).Nodup &&
   inpw.all (v3 M (j4 M target (List.range d4)) lanes) &&
   A.all (fun x=>let y:=Nat.land x M;Nat.beq y 0||Nat.beq y M||(inpw.map E.tt).contains y) &&
   inpw.all (fun w=>(A.map (fun x=>Nat.land x M)).contains w.tt)):=rfl
theorem K1:∀ (xs acc:List ℕ) (y:ℕ),y ∈ i6 xs acc<->y ∈ xs\/y ∈ acc:=by
 intro xs
 induction xs with
 | nil=>intro acc y;simp [i6]
 | cons x xs ih =>
  intro acc y
  by_cases hc:acc.contains x=true
  . have hx:x ∈ acc:=List.contains_iff_mem.mp hc
    rw [i6,if_pos hc,ih,List.mem_cons]
    constructor
    . rintro (h | h)
      . exact Or.inl (Or.inr h)
      . exact Or.inr h
    . rintro ((rfl | h) | h)
      . exact Or.inr hx
      . exact Or.inl h
      . exact Or.inr h
  . rw [i6,if_neg hc,ih,List.mem_cons,List.mem_cons]
    tauto
theorem Ey:∀ (xs acc:List ℕ),acc.Nodup->(i6 xs acc).Nodup:=by
 intro xs
 induction xs with
 | nil=>intro acc h;rw [i6];exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro acc h
  by_cases hc:acc.contains x=true
  . rw [i6,if_pos hc];exact ih acc h
  . rw [i6,if_neg hc]
    exact ih _ (List.nodup_cons.mpr ⟨fun hx=>hc (List.contains_iff_mem.mpr hx),h⟩)
theorem Yv (pairs lanes:List (ℕ×ℕ)) (w:ℕ):(v5 pairs lanes w).tt=w:=rfl
theorem Ok (pairs lanes:List (ℕ×ℕ)) :
  ∀ L:List ℕ,(L.map (v5 pairs lanes)).map E.tt=L:=by
 intro L
 induction L with
 | nil=>rfl
 | cons x L ih=>simp only [List.map_cons,ih,Yv]
theorem M0 (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ) :
  (X M target lanes A).map E.tt =
   i6 ((A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)) [] :=
 Ok _ _ _
theorem Oh {M:ℕ} {pairs lanes:List (ℕ×ℕ)} {y:ℕ} (hy:Nat.land y M=y)
  (h0:Nat.beq y 0=false) (h1:Nat.beq y M=false) :
  v3 M pairs lanes (v5 pairs lanes y)=true:=by
 have e:v3 M pairs lanes (v5 pairs lanes y) =
   (Nat.beq (Nat.land y M) y&&!Nat.beq y 0&&!Nat.beq y M &&
   Nat.beq (e9 pairs y) (e9 pairs y)&&Nat.beq (f6 pairs y) (f6 pairs y) &&
   Nat.beq (Nat.xor (e9 pairs y) (f6 pairs y)) (Nat.xor (e9 pairs y) (f6 pairs y)) &&
   Nat.beq (Nat.land (e9 pairs y) (Nat.xor (e9 pairs y) (f6 pairs y)))
    (Nat.land (e9 pairs y) (Nat.xor (e9 pairs y) (f6 pairs y))) &&
   Nat.beq (h9 y lanes) (h9 y lanes)&&Nat.beq (i0 y lanes) (i0 y lanes) &&
   Nat.beq (Nat.lor (h9 y lanes) (i0 y lanes))
    (Nat.lor (h9 y lanes) (i0 y lanes))):=rfl
 rw [e,hy,h0,h1]
 simp [Nat.beq_refl]
theorem K8 {M target:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {w:E}
  (hw:w ∈ X M target lanes A) :
  ∃ x ∈ A,w=v5 (j4 M target (List.range d4)) lanes (Nat.land x M) /\
   Nat.beq (Nat.land x M) 0=false/\Nat.beq (Nat.land x M) M=false:=by
 simp only [X,List.mem_map] at hw
 obtain ⟨y,hy,rfl⟩:=hw
 have h:=(K1 _ [] y).mp hy
 simp only [List.not_mem_nil,or_false,List.mem_filter,List.mem_map,Bool.and_eq_true,
  Bool.not_eq_true'] at h
 obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h
 exact ⟨x,hx,rfl,h0,h1⟩
theorem y7 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (h:a3 M target ngoal m60 guard binit K lanes=true) :
  k0 M target ngoal m60 guard binit K lanes (X M target lanes A) A=true:=by
 rw [Ex,h,Bool.true_and]
 simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
 refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw [M0];exact Ey _ _ List.nodup_nil
 . intro w hw
   obtain ⟨x,_,rfl,h0,h1⟩:=K8 hw
   exact Oh (by rw [e2,e2,Nat.and_assoc,Nat.and_self]) h0 h1
 . intro x hx
   show (Nat.beq (Nat.land x M) 0||Nat.beq (Nat.land x M) M ||
    ((X M target lanes A).map E.tt).contains (Nat.land x M))=true
   rw [M0]
   cases h0:Nat.beq (Nat.land x M) 0
   . cases h1:Nat.beq (Nat.land x M) M
     . simp only [Bool.false_or]
       apply List.contains_iff_mem.mpr
       apply (K1 _ _ _).mpr
       left
       simp only [List.mem_filter,List.mem_map,Bool.and_eq_true,Bool.not_eq_true']
       exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
     . simp
   . simp
 . intro w hw
   obtain ⟨x,hx,rfl,_,_⟩:=K8 hw
   exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩)
theorem k4 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (hchk:a3 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (hRoots:(((X M target lanes A).sublists.filter (a2 m60 guard binit K)).map
   (fun l=>(⟨0,Nat.sub binit (V l),l⟩:J))).all
   (fun s=>!Y M target ngoal m60 guard K s.ls s.pz s.ws)=true) :
  H M A K :=
 Fg (y7 hchk) hL hRoots
def a4 (M:ℕ) (req:List ℕ):List E->List (List E)
 | []=>[[]]
 | w::ws =>
  let rest:=a4 M req ws
  if req.any (fun r=>Nat.land r M==w.tt) then
   rest.map (w::·)
  else
   rest++rest.map (w::·)
theorem Dt {M:ℕ} {req:List ℕ} {I l:List E}
  (hsub:List.Sublist l I) (hnd:(I.map E.tt).Nodup)
  (hreq:∀ r ∈ req,Nat.land r M ∈ I.map E.tt->Nat.land r M ∈ l.map E.tt) :
  l ∈ a4 M req I:=by
 induction hsub with
 | slnil=>simp [a4]
 | @cons l ws w hsub' ih =>
  simp only [List.map_cons,List.nodup_cons] at hnd
  have hfalse:req.any (fun r=>Nat.land r M==w.tt)=false:=by
   rw [List.any_eq_false]
   intro r hr hbeq
   have heq:Nat.land r M=w.tt:=beq_iff_eq.mp hbeq
   have hmem:w.tt ∈ l.map E.tt:=heq ▸ hreq r hr (by rw [heq];exact List.mem_cons_self)
   exact hnd.1 ((hsub'.map E.tt).subset hmem)
  simp only [a4,hfalse,Bool.false_eq_true,↓reduceIte]
  exact List.mem_append_left _ (ih hnd.2 (fun r hr hws=>hreq r hr (List.mem_cons_of_mem _ hws)))
 | @cons_cons l ws w hsub' ih =>
  simp only [List.map_cons,List.nodup_cons] at hnd
  have hih:l ∈ a4 M req ws:=ih hnd.2 (fun r hr hws=>by
   have hne:Nat.land r M≠w.tt:=fun h=>hnd.1 (h ▸ hws)
   have hmem:=hreq r hr (List.mem_cons_of_mem _ hws)
   simp only [List.map_cons,List.mem_cons] at hmem
   exact hmem.resolve_left hne)
  simp only [a4]
  split
  . exact List.mem_map_of_mem hih
  . exact List.mem_append_right _ (List.mem_map_of_mem hih)
theorem e4 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)}
  {A req:List ℕ}
  (hchk:a3 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (hRoots:(((a4 M req (X M target lanes A)).filter
   (fun l=>c2 M req l&&a2 m60 guard binit K l)).map
   (fun l=>(⟨0,Nat.sub binit (V l),l⟩:J))).all
   (fun s=>!Y M target ngoal m60 guard K s.ls s.pz s.ws)=true) :
  U M A K req:=by
 have hchkA:=y7 (A:=A) hchk
 apply D1 hchkA hL
 rw [List.all_eq_true]
 intro s hs
 obtain ⟨l,hl,rfl⟩:=List.mem_map.mp hs
 rw [List.mem_filter,List.mem_sublists,Bool.and_eq_true] at hl
 obtain ⟨hsub,hreq,hok⟩:=hl
 have hnd:((X M target lanes A).map E.tt).Nodup:=by
  unfold k0 at hchkA
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hchkA
  exact hchkA.1.1.1.2
 have hreq':∀ r ∈ req,Nat.land r M ∈ (X M target lanes A).map E.tt->Nat.land r M ∈ l.map E.tt:=by
  simp only [c2,List.all_eq_true,List.contains_iff_mem] at hreq
  exact fun r hr _=>hreq r hr
 have hmem:l ∈ a4 M req (X M target lanes A):=Dt hsub hnd hreq'
 rw [List.all_eq_true] at hRoots
 exact hRoots _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨hmem,(Bool.and_eq_true _ _).mpr ⟨hreq,hok⟩⟩))
theorem a8 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (hchk:a3 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (hRoots:(((a4 M [] (X M target lanes A)).filter
   (a2 m60 guard binit K)).map
   (fun l=>(⟨0,Nat.sub binit (V l),l⟩:J))).all
   (fun s=>!Y M target ngoal m60 guard K s.ls s.pz s.ws)=true) :
  H M A K:=by
 refine j8 (e4 (req:=[]) hchk hL ?_)
 simpa [c2] using hRoots
theorem G {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
  ∀ x ∈ a::l,P x:=Oz ha hl
theorem Fi {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List E}
  {A req:List ℕ}
  (hchk:k0 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (hRoots:∀ l ∈ inpw.sublists.filter (fun l=>c2 M req l&&a2 m60 guard binit K l),
   ∀ zs:List ℕ,zs.length ≤ K->¬ i1 (b7 M) (d3 M) target 0 zs (l.map E.tt).toFinset) :
  U M A K req:=by
 unfold k0 at hchk
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,e2,t4,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ht_eq⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK13⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=hchk
 have ht0:target≠0:=fun he=>by simp [he] at ht0_b
 have ht1:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=j4 M target (List.range d4)
 have hpairs:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=J9 M target (List.range d4)
 have hL_props:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ e3 (b7 p.1) (d3 p.1) (target&&&p.1) (p.2 - 1) (d9 p.1 A):=by
  intro p hp
  obtain ⟨⟨⟨⟨hp_sub,htp0⟩,htp1⟩,hp1⟩,_⟩:=hL_chk p hp
  have htp_eq:target&&&p.1=e0&&&p.1:=by
   rw [ht_eq,Nat.and_assoc,Nat.and_comm M p.1,hp_sub]
  refine ⟨hp_sub,?_,?_,hp1,?_⟩
  . rw [htp_eq];intro he;simp [he] at htp0
  . rw [htp_eq];intro he;simp [he] at htp1
  . rw [htp_eq];exact hL p hp
 have hL_bnd:∀ p ∈ lanes,1 ≤ p.2/\p.2 ≤ 13+K:=by
  intro p hp
  have hc:=hL_chk p hp
  exact ⟨hc.1.2,hc.2⟩
 intro zs S hzs_le hS_sub hreq hpor
 rw [← ht_eq] at hpor
 let l:=inpw.filter (fun w=>decide (w.tt ∈ S))
 have hl_sub:l ∈ inpw.sublists:=List.mem_sublists.mpr List.filter_sublist
 have hl_nd:(l.map E.tt).Nodup:=by
  have hsubl:(l.map E.tt).Sublist (inpw.map E.tt):=List.Sublist.map E.tt List.filter_sublist
  exact hnd_inpw.sublist hsubl
 have hwf_l:∀ w ∈ l,b9 M pairs lanes w:=fun w hw =>
  L8 (hwf_inpw w (List.mem_filter.mp hw).1)
 have hl_fs:(l.map E.tt).toFinset=S:=by
  ext x;simp only [l,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  . rintro ⟨w,⟨_,hwS⟩,rfl⟩;exact hwS
  . intro hxS
    have hx_av:=hS_sub hxS
    simp only [d9,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx_av
    rcases hx_av with ⟨⟨u,hu_in,rfl⟩,hx0,hx1⟩
    rcases hcov_inpw u hu_in with (h0 | h1) | hmem
    . exact absurd h0 hx0
    . exact absurd h1 hx1
    . obtain ⟨w,hw_in,hw_tt⟩:=List.mem_map.mp hmem
      exact ⟨w,⟨hw_in,hw_tt.symm ▸ hxS⟩,hw_tt⟩
 have hpor':i1 (b7 M) (d3 M) target 0 zs (l.map E.tt).toFinset:=hl_fs ▸ hpor
 have htr':=q9 hpor'
 have hcard_l:l.length ≤ K+1:=by
  have:=l8 htr'
  rw [List.toFinset_card_of_nodup hl_nd,List.length_map] at this;omega
 have hbi:=I6 K lanes (by omega)
  (fun p hp=>⟨(hL_bnd p hp).1,by have:=(hL_bnd p hp).2;omega⟩)
 have hsc:=M1 hwf_l (by omega)
 have hsub_bi:=g7 lanes.length (j0 K lanes) (V l) hbi.1 hsc.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc.2 idx hidx).1];have:=(hsc.2 idx hidx).2;omega)
 have hinv_l:i8 (fun M'=>d9 M' A) lanes K (binit - V l) l:=by
  rw [hbinit]
  refine ⟨hsub_bi.1,fun idx hidx=>?_⟩
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have hlp:=hL_props _ hmem
  have hlb:=hL_bnd _ hmem
  rw [hsub_bi.2 idx hidx,hbi.2 idx hidx,(hsc.2 idx hidx).1]
  have hsl:=(hsc.2 idx hidx).2
  refine ⟨by omega,0,d9 (lanes.getD idx (0,0)).1 A,Finset.Subset.refl _,?_,by omega⟩
  intro w hw
  have hw_inpw:w ∈ inpw:=(List.mem_filter.mp hw).1
  obtain ⟨u,hu_in,hu_eq⟩:=List.mem_map.mp (hsub_inpw w hw_inpw)
  have hwm:w.tt&&&(lanes.getD idx (0,0)).1=u&&&(lanes.getD idx (0,0)).1:=by
   rw [← hu_eq,Nat.and_assoc,Nat.and_comm M _,hlp.1]
  rw [hwm]
  by_cases h0:u&&&(lanes.getD idx (0,0)).1=0
  . exact Or.inl h0
  . by_cases h1:u&&&(lanes.getD idx (0,0)).1=(lanes.getD idx (0,0)).1
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu_in,rfl⟩),h0,h1⟩))
 have hgd_l:(binit - V l)&&&guard=guard:=by
  rw [hguard]
  exact w5 (avM_fn:=fun M'=>d9 M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
 have hne:l.isEmpty=false:=by
  cases hl:l
  . exfalso
    have h1:=r4 hpairs hwf_l htr'
    rw [hl,r8] at h1
    have hp_pos:0 < pairs.length:=by
     have hpos:∃ b < d4,M.testBit b=true/\target.testBit b=true:=by
      by_contra hall;push Not at hall
      apply ht0;apply Nat.eq_of_testBit_eq;intro b
      rw [Nat.zero_testBit]
      by_cases hb':b < d4
      . by_cases hMb:M.testBit b=true
        . exact Bool.eq_false_iff.mpr (hall b hb' hMb)
        . have hm0:M.testBit b=false:=Bool.eq_false_iff.mpr hMb
          rw [ht_eq,Nat.testBit_land,hm0,Bool.and_false]
      . have hMb:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) hM_sub
         rw [Nat.testBit_land,m2] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     have hneg:∃ b < d4,M.testBit b=true/\target.testBit b=false:=by
      by_contra hall;push Not at hall
      apply ht1;apply Nat.eq_of_testBit_eq;intro b
      by_cases hb':b < d4
      . by_cases hMb:M.testBit b=true
        . have htb:target.testBit b=true:=by
           cases h:target.testBit b
           . exact absurd h (hall b hb' hMb)
           . rfl
          rw [htb,hMb]
        . have hm0:M.testBit b=false:=Bool.eq_false_iff.mpr hMb
          rw [ht_eq,Nat.testBit_land,hm0,Bool.and_false]
      . have hMb:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) hM_sub
         rw [Nat.testBit_land,m2] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     obtain ⟨p,hp1,hp2,hp3⟩:=hpos
     obtain ⟨q,hq1,hq2,hq3⟩:=hneg
     have hmem:(p,q) ∈ pairs:=by
      simp only [pairs,j4,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
       Bool.and_eq_true,Bool.not_eq_true']
      exact ⟨p,⟨hp1,hp2,hp3⟩,q,⟨hq1,hq2,hq3⟩,rfl⟩
     exact List.length_pos_of_mem hmem
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
    omega
  . rfl
 have hok:a2 m60 guard binit K l=true:=by
  unfold a2
  simp only [hne,Bool.not_false,Bool.true_and,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,e2]
  refine ⟨⟨⟨hcard_l,hgd_l⟩,?_⟩,?_⟩
  . rw [hm60]
    cases hlen:Nat.beq l.length (K+1)
    . simp only [Bool.not_false];exact r4 hpairs hwf_l htr'
    . simp only [Bool.not_true];exact u4 hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
  . split_ifs with h
    . rw [hm60];exact C8 hpairs hl_nd hwf_l htr' hzs_le h
    . rfl
 have hreq_l:c2 M req l=true:=by
  simp only [c2,List.all_eq_true,e2,List.contains_iff_mem]
  intro r hr
  have hrS:=hreq r hr
  rw [← hl_fs] at hrS
  exact List.mem_toFinset.mp hrS
 have hl_root:l ∈ inpw.sublists.filter (fun l=>c2 M req l&&a2 m60 guard binit K l) :=
  List.mem_filter.mpr ⟨hl_sub,by simp [hreq_l,hok]⟩
 exact hRoots l hl_root zs hzs_le hpor'
theorem Z {a b:Bool} (h:(a&&b)=true):a=true:=((Bool.and_eq_true _ _).mp h).1
theorem a1 {a b:Bool} (h:(a&&b)=true):b=true:=((Bool.and_eq_true _ _).mp h).2
theorem a9 {a b c d:Bool} (h:((a&&b)&&(c&&d))=true):a=true:=Z (Z h)
theorem b3 {a b c d:Bool} (h:((a&&b)&&(c&&d))=true):b=true:=a1 (Z h)
theorem b4 {a b c d:Bool} (h:((a&&b)&&(c&&d))=true):c=true:=Z (a1 h)
theorem b2 {a b c d:Bool} (h:((a&&b)&&(c&&d))=true):d=true:=a1 (a1 h)
def A7 (M:ℕ) (A:List ℕ):List ℕ :=
 (A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)
theorem H8 {M:ℕ} {A:List ℕ} {x:ℕ} :
  x ∈ A7 M A<->x ∈ d9 M A:=by
 simp only [A7,d9,List.mem_filter,List.mem_map,Finset.mem_filter,List.mem_toFinset,
  Bool.and_eq_true,Bool.not_eq_true',e2]
 have hne:∀ a b:ℕ,a.beq b=false<->a≠b:=fun a b=>by
  constructor
  . intro h he;subst he;simp at h
  . intro h;cases hb:a.beq b
    . rfl
    . exact absurd (Nat.beq_eq.mp hb) h
 simp only [hne]
theorem Do {l inpw:List E}
  (hsub:l.Sublist inpw) (hnd:(inpw.map E.tt).Nodup)
  (hcov:∀ x ∈ inpw,x.tt ∈ l.map E.tt):l=inpw:=by
 have hle:inpw.length ≤ l.length:=by
  have hcard:(inpw.map E.tt).toFinset.card ≤ (l.map E.tt).toFinset.card :=
   Finset.card_le_card (fun y hy=>List.mem_toFinset.mpr (by
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hy)
    exact hcov x hx))
  rw [List.toFinset_card_of_nodup hnd,List.length_map] at hcard
  exact hcard.trans ((List.toFinset_card_le _).trans (by simp))
 exact List.Sublist.eq_of_length hsub (Nat.le_antisymm hsub.length_le hle)
theorem w2 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (hchk:a3 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (hOne:(let inpw:=X M target lanes A
       if a2 m60 guard binit K inpw then
        !Y M target ngoal m60 guard K 0 (Nat.sub binit (V inpw)) inpw
       else true)=true) :
  U M A K A:=by
 have hchkA:=y7 (A:=A) hchk
 apply D1 hchkA hL
 rw [List.all_eq_true]
 intro s hs
 obtain ⟨l,hl,rfl⟩:=List.mem_map.mp hs
 rw [List.mem_filter,List.mem_sublists,Bool.and_eq_true] at hl
 obtain ⟨hsub,hreq,hok⟩:=hl
 have hnd:((X M target lanes A).map E.tt).Nodup:=by
  unfold k0 at hchkA
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hchkA
  exact hchkA.1.1.1.2
 have hsubA:∀ w ∈ X M target lanes A,w.tt ∈ A.map (fun x=>Nat.land x M):=by
  unfold k0 at hchkA
  simp only [Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at hchkA
  exact hchkA.2
 have hreq':∀ r ∈ A,Nat.land r M ∈ l.map E.tt:=by
  simp only [c2,List.all_eq_true,List.contains_iff_mem] at hreq
  exact hreq
 have hcov:∀ w ∈ X M target lanes A,w.tt ∈ l.map E.tt:=fun w hw=>by
  obtain ⟨r,hr,heq⟩:=List.mem_map.mp (hsubA w hw)
  exact heq ▸ hreq' r hr
 have hleq:l=X M target lanes A:=Do hsub hnd hcov
 subst hleq
 simpa [hok] using hOne
theorem Kl (cell target ngoal m60 guard k:ℕ) (st0:J)
  (h1:!g4 target st0.ws=true)
  (h2:(g5 cell m60 guard (k+2) st0).all
   (fun s=>!Y cell target ngoal m60 guard (k+2) s.ls s.pz s.ws)=true) :
  !Y cell target ngoal m60 guard (k+3) st0.ls st0.pz st0.ws=true:=by
 have h:=Fe cell target ngoal m60 guard k [st0] (by simpa using h1) (by simpa using h2)
 simpa using h
theorem Dl {M target ngoal m60 guard binit k:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (hchk:a3 M target ngoal m60 guard binit (k+3) lanes=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (h1:!g4 target (X M target lanes A)=true)
  (h2:(g5 M m60 guard (k+2) ⟨0,Nat.sub binit (V (X M target lanes A)),X M target lanes A⟩).all
   (fun s=>!Y M target ngoal m60 guard (k+2) s.ls s.pz s.ws)=true) :
  U M A (k+3) A:=by
 apply w2 hchk hL
 dsimp only
 split_ifs
 . exact Kl M target ngoal m60 guard k _ h1 h2
 . rfl
def N (xs:List (ℕ×ℕ)) (M M':ℕ) (A A':List ℕ):Bool :=
 Nat.beq (e8 xs M) M' &&
 Nat.beq (e8 xs (Nat.land e0 M)) (Nat.land e0 M') &&
 ((A7 M A).map (e8 xs)).all (fun x=>(A7 M' A').contains x)
theorem O (xs:List (ℕ×ℕ)) {M M' k k':ℕ} {A A':List ℕ}
  (chk:N xs M M' A A'=true)
  (hk:k ≤ k') (known:H M' A' k'):H M A k:=by
 unfold N at chk
 simp only [Bool.and_eq_true,Nat.beq_eq,e2,List.all_eq_true,List.contains_iff_mem] at chk
 obtain ⟨⟨hm,ht⟩,hs⟩:=chk
 intro hb
 have hp:=Ea xs M (e0&&&M) k (d9 M A) hb
 rw [hm,ht] at hp
 apply known
 apply y9 (w6 hp ?_) hk
 intro y hy
 obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy
 exact H8.mp (hs _ (List.mem_map.mpr ⟨x,H8.mpr hx,rfl⟩))
theorem d0 {M D K k:ℕ} {A:List ℕ} {lanes:List (ℕ×ℕ)}
  (hsub:D&&&M=D)
  (h0:(e0&&&M)&&&D≠0)
  (h1:(e0&&&M)&&&D≠D)
  (hc:K ≤ k+((d9 M A).filter (fun w=>c6 D w=true)).card)
  (hp:(D,k+1) ∈ lanes)
  (hl:∀ p ∈ lanes,H p.1 A (p.2 - 1)):U M A K A:=by
 intro zs S hlen hs hreq hpor
 have heq:S=d9 M A:=Finset.Subset.antisymm hs (by
  intro w hw
  obtain ⟨⟨u,hu,rfl⟩,_⟩:=(show (∃ u ∈ A,u&&&M=w)/\w≠0/\w≠M by
   simpa only [d9,Finset.mem_filter,List.mem_toFinset,List.mem_map] using hw)
  exact hreq u hu)
 subst S
 have hav:∀ w ∈ d9 M A,d7 D (d9 D A) (w&&&D):=by
  intro w hw
  obtain ⟨⟨a,ha,rfl⟩,_⟩:=(show (∃ a ∈ A,a&&&M=w)/\w≠0/\w≠M by
   simpa only [d9,Finset.mem_filter,List.mem_toFinset,List.mem_map] using hw)
  rw [Nat.and_assoc,Nat.and_comm M D,hsub]
  by_cases hz:a&&&D=0
  . exact Or.inl hz
  by_cases ho:a&&&D=D
  . exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr
   (List.mem_map.mpr ⟨a,ha,rfl⟩),hz,ho⟩))
 obtain ⟨m,hc',hb⟩:=H9 hsub h0 h1 zs (d9 M A) (d9 D A) (q9 hpor) hav
 rw [Nat.and_assoc,Nat.and_comm M D,hsub] at hb
 have href:H D A k:=by simpa using hl (D,k+1) hp
 exact href (y9 hb (by omega))
theorem H7 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  {wires:List E} (he:X M target lanes A=wires)
  (hchk:a3 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (hOne:(let inpw:=wires
       if a2 m60 guard binit K inpw then
        !Y M target ngoal m60 guard K 0 (Nat.sub binit (V inpw)) inpw
       else true)=true) :
  U M A K A:=by
 subst wires
 exact w2 hchk hL hOne
theorem y3 {M target ngoal m60 guard binit k:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  {wires:List E} (he:X M target lanes A=wires)
  (hchk:a3 M target ngoal m60 guard binit (k+3) lanes=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (h1:!g4 target wires=true)
  (h2:(g5 M m60 guard (k+2) ⟨0,Nat.sub binit (V wires),wires⟩).all
   (fun s=>!Y M target ngoal m60 guard (k+2) s.ls s.pz s.ws)=true) :
  U M A (k+3) A:=by
 subst wires
 exact Dl hchk hL h1 h2
theorem l6 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)}
  {A req:List ℕ}
  {wires:List E} (he:X M target lanes A=wires)
  (hchk:a3 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (hRoots:(((a4 M req wires).filter
   (fun l=>c2 M req l&&a2 m60 guard binit K l)).map
   (fun l=>(⟨0,Nat.sub binit (V l),l⟩:J))).all
   (fun s=>!Y M target ngoal m60 guard K s.ls s.pz s.ws)=true) :
  U M A K req:=by
 subst wires
 exact e4 hchk hL hRoots
theorem C6 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  {wires:List E} (he:X M target lanes A=wires)
  (hchk:a3 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (hRoots:((wires.sublists.filter (a2 m60 guard binit K)).map
   (fun l=>(⟨0,Nat.sub binit (V l),l⟩:J))).all
   (fun s=>!Y M target ngoal m60 guard K s.ls s.pz s.ws)=true) :
  H M A K:=by
 subst wires
 exact k4 hchk hL hRoots
theorem j9 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  {wires:List E} (he:X M target lanes A=wires)
  (hchk:a3 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,H p.1 A (p.2 - 1))
  (hRoots:(((a4 M [] wires).filter
   (a2 m60 guard binit K)).map
   (fun l=>(⟨0,Nat.sub binit (V l),l⟩:J))).all
   (fun s=>!Y M target ngoal m60 guard K s.ls s.pz s.ws)=true) :
  H M A K:=by
 subst wires
 exact a8 hchk hL hRoots
def Oo:E:=⟨51,8589934591,0x10020040080100200400801,8585738238,0x100200400801003ffbff7fe,64,0,64⟩
def Op:E:=⟨3264,0x3fffffffe00000000,0x20040080100200400801002,0x3feffdffa00000000,0x200400bfeffdffa00801002,4096,0,4096⟩
def Oq:E:=⟨13369344,0xfffffc0000000000000000,0xc0180300600c0180300600c,0xfe7fcc0000000000000000,0xcfe7fcc0600c0180300600c,262144,0,262144⟩
def Os:E:=⟨855638016,0x7ff0000000000000000000000,0x700e01c0380700e01c038070,0x78f0000000000000000000000,0x78f0e01c0380700e01c038070,16777217,0,16777217⟩
def Ot:E:=⟨1090781249,2047,0x9612c2584b09612c2584b096,1897,0x9612c2584b09612c2584b769,0,0,0⟩
def Ou:E:=⟨2181562498,0x1ffc00000ffe003ff800,0x1202404809012024048090120,0x1b7c00000dbe0036f800,0x120241b7c90120dbe4836f920,17039360,0,17039360⟩
def Ov:E:=⟨17452499984,0x7ffffe000007ff001ffc00000,0x2004008010020040080100200,0x5ffbfe000005ff0017fc00000,0x5ffbfe801005ff4017fd00200,1,0,1⟩
def M2:E:=⟨55,549755813887,0x1800c006003001800c006003001800c006003,549554462716,0x1800c006003001800c006003001fff3ff9ffc,1073741824,0,1073741824⟩
def Ow:E:=⟨3520,0x7ffffffffffff8000000000,0x2001000800400200100080040020010008004,0x7fefff7ffbffd8000000000,0x200100080040027fefff7ffbffd8010008004,69793218624,0,69793218624⟩
def Ox:E:=⟨14417920,0x1ffffff80000000000000000000000,0x1c00e007003801c00e007003801c00e0070038,0x1fc7fe380000000000000000000000,0x1c00e0071fc7fe380e007003801c00e0070038,68719480832,0,68719480832⟩
def Ku:E:=⟨922746880,0x7fffffe00000000000000000000000000000,0xe007003801c00e007003801c00e007003801c0,0x78ffc7e00000000000000000000000000000,0xe078ffc7e1c00e007003801c00e007003801c0,17039360,0,17039360⟩
def Kv:E:=⟨1090781249,8191,0x126093049824c126093049824c126093049824c,7603,0x126093049824c126093049824c1260930499db3,69793218560,0,69793218560⟩
def Kw:E:=⟨2181562498,0xfff8000000000fff8003ffe000,0x240120090048024012009004802401200900480,0xdbf8000000000dbf80036fe000,0x2401200900480dbf9200900480dbf92036fe480,16777216,0,16777216⟩
def Kx:E:=⟨4363124996,0xfff8003ffe0000000000001fff0000000000000,0x8804402201100880440220110088044022011,0xff70003fdc0000000000001fee0000000000000,0xff70047fdc0110088044023fee0088044022011,1,0,1⟩
def K9:E:=⟨17452499984,0x7ffc001fff0000003ffe0000007ffc000000,0x400200100080040020010008004002001000800,0x5ffc0017ff0000002ffe0000005ffc000000,0x4005ffd0017ff4002002ffe8004005ffd000800,262144,0,262144⟩
def Ky:E:=⟨2880,8589932544,422418724208664,8489220096,422427112716312,266240,0,266240⟩
def Kz:E:=⟨184320,0xffe00000000,0xe01c0380700e0,0xe3e00000000,0xe0e3e380700e0,1,0,1⟩
def La:E:=⟨754974720,0x7ff00000000000,0x700e01c0380700,0xff00000000000,0xffe01c0380700,1090519104,0,1090519104⟩
def Lb:E:=⟨16781377,2047,5209830931906856,1751,5209830931908311,0,0,0⟩
def Lc:E:=⟨67125508,0x7ff000003ff800,0x4108210420841,0x7be000003df000,0x7be082107df041,1073741824,0,1073741824⟩
def Ld:E:=⟨134251016,0xffe00000000,9328413492941330,0xbda00000000,9336891758383634,1,0,1⟩
def Le:E:=⟨537004064,8585740288,0x48490921242484,3737124864,0x484908dee42484,4160,0,4160⟩
def Lf:E:=⟨62,4194303,0x700e01c0380700e01c03807,4179960,0x700e01c0380700e01ffc7f8,68719476800,0,68719476800⟩
def Lg:E:=⟨3968,0x3ffffffffffc00000,0x80100200400801002004008,0x3fbff7feffdc00000,0x8010023fbff7feffdc04008,4399120515072,0,4399120515072⟩
def Lh:E:=⟨253952,0x1ffc0000000000000000,0xf01e03c0780f01e03c0780f0,0x1c3c0000000000000000,0xf01e1c3c780f01e03c0780f0,0x40000001000000,0,0x40000001000000⟩
def Li:E:=⟨1040187392,0x7ffffe0000000000000000000,0x700e01c0380700e01c0380700,0xff1fe0000000000000000000,0xff1ffc0380700e01c0380700,281474976710657,0,281474976710657⟩
def Lj:E:=⟨33562754,8585742335,0x1102204408811022044088110,7444891375,0x11022044088110221bbc886ef,281474976972865,0,281474976972865⟩
def Lk:E:=⟨67125508,0xffe00000000ffe00000000,0x210420841082104208410821,0xfbc00000000fbc00000000,0x21fbc08410821fbc08410821,4466765987905,0,4466765987905⟩
def Ll:E:=⟨134251016,0x1ffc0000000000000000,0x20a4148290520a4148290520a,0x17d40000000000000000,0x20a4157d50520a4148290520a,1073741824,0,1073741824⟩
def Lm:E:=⟨268502032,0x7ff000000007ff000003ff800,0x400801002004008010020040,0x7bf000000007bf000003df800,0x7bf080100207bf080103df840,0x40000000001000,0,0x40000000001000⟩
def Ln:E:=⟨537004064,0x3ff80000000000000,0x4849092124248490921242484,0x1bd80000000000000,0x484909211bdc8490921242484,0x41041040040000,0,0x41041040040000⟩
def Lo:E:=⟨3776,549755813887,0xc006003001800c006003,549554462716,0xc006003001fff3ff9ffc,262144,0,262144⟩
def Lp:E:=⟨241664,0xfff8000000000,0xf007803c01e00f007803c,0xfe18000000000,0xf007803cfe180f007803c,0,0,0⟩
def Lq:E:=⟨15466496,0x3ffffff0000000000000,0x7003801c00e007003801c0,0x3c7fe3f0000000000000,0x703c7fe3f0e007003801c0,1073741824,0,1073741824⟩
def Lr:E:=⟨989855744,0x7ffc0000000000000000000,0x7803c01e00f007803c01e00,0x7fc0000000000000000000,0x7ffc01e00f007803c01e00,16781312,0,16781312⟩
def Ls:E:=⟨17043520,0,0x91448a245122891448a245,0,0x91448a245122891448a245,1090785281,0,1090785281⟩
def Lt:E:=⟨34087040,0x1fff0000000001fff,0x10208104082041020810408,0x1bf70000000001bf7,0x1020811bf72041020811bf7,16777216,0,16777216⟩
def Lu:E:=⟨136348160,0xfff8000000000,0x22091048824412209104882,0xbbe8000000000,0x2209104882bbea209104882,0,0,0⟩
def Lv:E:=⟨272696320,0x7fffffe0000000003ffe000,0x400200100080040020010,0x7fbffde0000000003fde000,0x7fbffde0100080043fde010,4096,0,4096⟩
def Lw:E:=⟨545392640,549688705024,0x44822411208904482241120,255483445248,0x44822411208903b7e241120,1074004032,0,1074004032⟩
def Lx:E:=⟨59,35184372088831,0x180030006000c00180030006000c0018003,35181150765052,0x180030006000c00180030007fff3ffe7ffc,69793218561,0,69793218561⟩
def Ly:E:=⟨3776,0x3ffffffffffe00000000000,0x6000c00180030006000c00180030006000c,0x3ff9fff3ffe600000000000,0x6000c00180033ff9fff3ffe60030006000c,16777280,0,16777280⟩
def Lz:E:=⟨241664,0x1fffc0000000000000000000000,0x7800f001e003c007800f001e003c007800f0,0x1fc3c0000000000000000000000,0x7800f001e1fc3c07800f001e003c007800f0,262144,0,262144⟩
def Ma:E:=⟨15466496,0x7ffffffe00000000000000000000000000,0x38007000e001c0038007000e001c003800700,0x78fff1fe00000000000000000000000000,0x38078fff1fe1c0038007000e001c003800700,69809995776,0,69809995776⟩
def Mb:E:=⟨17043521,32767,0x48a09141228245048a09141228245048a0914,30443,0x48a09141228245048a09141228245048a76eb,69793218560,0,69793218560⟩
def Mc:E:=⟨34087042,0xfffe00000000000fffe0003fff8000,0x8101020204040808101020204040808101020,0xdfbe00000000000dfbe00037ef8000,0x8101020dfbe40808101020dfbe40837ef9020,68736253952,0,68736253952⟩
def Md:E:=⟨136348168,0x1fffc0000000000000000000000,0x1104a20944128825104a20944128825104a209,0x177d80000000000000000000000,0x1104a209441377d9104a20944128825104a209,262144,0,262144⟩
def Me:E:=⟨272696336,0x3fffffff000000000007fff0001fffc0000000,0x200040008001000200040008001000200040,0x3fdfffbf000000000007fbf0001fefc0000000,0x3fdfffbf008001000207fbf0081fefc0200040,4096,0,4096⟩
def Mf:E:=⟨545392672,0x3fff8000000000000000000,0x224144828905120a24144828905120a2414482,0x1dbe8000000000000000000,0x2241448289051209dbec4828905120a2414482,1090519040,0,1090519040⟩
def Mg:E:=⟨59,35184372088831,0x180030006000c00180030006000c0018003,35181150765052,0x180030006000c00180030007fff3ffe7ffc,0x40040000000000041,0,0x40040000000000041⟩
def Mh:E:=⟨3776,0x3ffffffffffe00000000000,0x6000c00180030006000c00180030006000c,0x3ff9fff3ffe600000000000,0x6000c00180033ff9fff3ffe60030006000c,0x40000041000000,0,0x40000041000000⟩
def Mi:E:=⟨241664,0x1fffc0000000000000000000000,0x7800f001e003c007800f001e003c007800f0,0x1fc3c0000000000000000000000,0x7800f001e1fc3c07800f001e003c007800f0,0,0,0⟩
def Mj:E:=⟨15466496,0x7ffffffe00000000000000000000000000,0x38007000e001c0038007000e001c003800700,0x78fff1fe00000000000000000000000000,0x38078fff1fe1c0038007000e001c003800700,0x41001000000001000,0,0x41001000000001000⟩
def Mk:E:=⟨989855744,0x3fff8000000000000000000000000000000000,0x3c007800f001e003c007800f001e003c007800,0x3ff8000000000000000000000000000000000,0x3fff800f001e003c007800f001e003c007800,285874097229888,0,285874097229888⟩
def Ml:E:=⟨17043521,32767,0x48a09141228245048a09141228245048a0914,30443,0x48a09141228245048a09141228245048a76eb,0x40040000000000040,0,0x40040000000000040⟩
def Mm:E:=⟨34087042,0xfffe00000000000fffe0003fff8000,0x8101020204040808101020204040808101020,0xdfbe00000000000dfbe00037ef8000,0x8101020dfbe40808101020dfbe40837ef9020,0x40000000040001040,0,0x40000000040001040⟩
def Mn:E:=⟨136348168,0x1fffc0000000000000000000000,0x1104a20944128825104a20944128825104a209,0x177d80000000000000000000000,0x1104a209441377d9104a20944128825104a209,281543696187392,0,281543696187392⟩
def Mo:E:=⟨272696336,0x3fffffff000000000007fff0001fffc0000000,0x200040008001000200040008001000200040,0x3fdfffbf000000000007fbf0001fefc0000000,0x3fdfffbf008001000207fbf0081fefc0200040,281474976972800,0,281474976972800⟩
def Mp:E:=⟨545392672,0x3fff8000000000000000000,0x224144828905120a24144828905120a2414482,0x1dbe8000000000000000000,0x2241448289051209dbec4828905120a2414482,0x1040000040000000,0,0x1040000040000000⟩
def Mq:E:=⟨23,134217727,0x40201008040201,133955070,0x4020100ffbfdfe,0,0,0⟩
def Mr:E:=⟨94208,0,0x783c1e0f0783c1e,0,0x783c1e0f0783c1e,1,0,1⟩
def Ms:E:=⟨385875968,0x7fffe00000000000,0x6030180c06030180,0x1fcfe00000000000,0x1fcff80c06030180,0,0,0⟩
def Mt:E:=⟨34086914,68585520640,0x4120904824120904,33688778240,0x41209047dc11f704,0,0,0⟩
def Mu:E:=⟨68173828,0x3fe00000000000,0x1249249249249249,0x36c00000000000,0x1276c49249249249,0,0,0⟩
def Mv:E:=⟨272695312,0x7fc01ff007fc0000,0x402010080402010,0x7bc01ef007bc0000,0x7bc21ef087bc2010,1,0,1⟩
def Mw:E:=⟨253952,16383,0x3c00f003c00f003c00f,16368,0x3c00f003c00f003fff0,64,0,64⟩
def Mx:E:=⟨1040187392,0x3ffffffc0000000000,0xe003800e003800e00380,0x3c7ff1fc0000000000,0xe03c7ff1fc3800e00380,266240,0,266240⟩
def My:E:=⟨66571993088,0xfffc00000000000000000,0xf003c00f003c00f003c00,0xffc00000000000000000,0xfffc00f003c00f003c00,1090519041,0,1090519041⟩
def Mz:E:=⟨2181570560,268419072,0x120448112044811204481,249528320,0x12044811204481edf8481,4096,0,4096⟩
def Na:E:=⟨4363141120,0xfffc000fffc0000000000,0x4801200480120048012,0xffb4000ffb40000000000,0xffb4012ffb40120048012,16777216,0,16777216⟩
def Nb:E:=⟨8726282240,16383,0x248092024809202480920,14047,0x2480920248092024836df,1073741888,0,1073741888⟩
def Nc:E:=⟨17452564480,0x3fff0003fff0000000,0x401100440110044011004,0x2ffb0002ffb0000000,0x4012ffb4012ffb4011004,262144,0,262144⟩
def Nd:E:=⟨52,255,847736400446211,252,847736400446460,0,0,0⟩
def Nf:E:=⟨212992,0,7912206404164636,0,7912206404164636,64,0,64⟩
def Ng:E:=⟨872415232,0xffff00000000,9042521604759584,0xdfdf00000000,9253348664418336,1,0,1⟩
def Nh:E:=⟨55834574848,0xff000000000000,0xc0c0c0c0c0c0c0,0x3f000000000000,0x3fc0c0c0c0c0c0,0,0,0⟩
def Ni:E:=⟨4362092804,0xff00ff0000ff00,0x5050505050505,0xfa00fa0000fa00,0xfa05fa0505fa05,0,0,0⟩
def Nj:E:=⟨17448371216,0xff0000ff00ff,0x48484848484848,0xb70000b700b7,0x48b74848b748b7,0,0,0⟩
def Nk:E:=⟨34896742432,4278190080,0xb2b2b2b2b2b2b2,1291845632,0xb2b2b24db2b2b2,0,0,0⟩
def Nl:E:=⟨54,16383,0x3060c183060c183,15996,0x3060c183060fe7c,0,0,0⟩
def Nm:E:=⟨905969664,0xfffc0000000000,0xc183060c183060c,0xe7cc0000000000,0xce7cc60c183060c,4096,0,4096⟩
def Nn:E:=⟨57982058496,0x7f00000000000000,0x70e1c3870e1c3870,0xf00000000000000,0xfe1c3870e1c3870,0,0,0⟩
def No:E:=⟨2181038210,2080895,0x142850a142850a14,1753195,0x142850a1429aca6b,64,0,64⟩
def Np:E:=⟨4362076420,0x7f01fc000fe00000,72624976668147841,0x7e01f8000fc00000,0x7e03f8081fc04081,0,0,0⟩
def Nq:E:=⟨17448305680,0xfe0007f0003f80,0x2040810204081020,0xbe0005f0002f80,0x20be8105f4082fa0,0,0,0⟩
def Nr:E:=⟨34896611360,4363686772736,0x4a952a54a952a54a,1821066133504,0x4a9529aca952a54a,4097,0,4097⟩
def Ns:E:=⟨47,17179869183,0x38001c000e000700038001c000e0007,17178951672,0x38001c000e000700038001ffff1fff8,17039361,0,17039361⟩
def Nt:E:=⟨3008,0x1ffffffffffffc00000000,0xc0006000300018000c0006000300018,0x1ffe7fff3fff9c00000000,0xc000600031ffe7fff3fff9c00300018,16777217,0,16777217⟩
def Nu:E:=⟨192512,0x3fffe000000000000000000000,0xf00078003c001e000f00078003c001e0,0x3fc3e000000000000000000000,0xf000783fc3e01e000f00078003c001e0,4096,0,4096⟩
def Nv:E:=⟨788529152,0xffff800000000000000000000000000000,0xf00078003c001e000f00078003c001e000,0xfff800000000000000000000000000000,0xffff8003c001e000f00078003c001e000,262208,0,262208⟩
def Nw:E:=⟨17043521,131071,0x1114088a0445022281114088a044502228,122327,0x1114088a0445022281114088a04451ddd7,262145,0,262145⟩
def Nx:E:=⟨34087042,0x7fffc0000000000007fffffffe0000,0x2020101008080404020201010080804040,0x6fefc0000000000006feff7f7e0000,0x20206fefc8080404020206feff7f7e4040,0,0,0⟩
def Ny:E:=⟨68174084,0xffff8000000000000ffff8000000000000,0x240812040902048102408120409020481,0xfdbf0000000000000fdbf0000000000000,0xfdbf0120409020481fdbf0120409020481,262144,0,262144⟩
def Nz:E:=⟨136348168,0x3fffe000000000000000000000,0x4409220491024881244092204910248812,0x2efda000000000000000000000,0x44092204aefda881244092204910248812,4096,0,4096⟩
def Oa:E:=⟨545392672,0x1ffff00000000000000000,0x8882444122209110488824441222091104,0xeefb00000000000000000,0x8882444122208eefb88824441222091104,16781376,0,16781376⟩
def Ob:E:=⟨23,16777215,72340172838076673,16711422,72340172854722302,262144,0,262144⟩
def Oc:E:=⟨6029312,0xffff000000,0x606060606060606,0xf9f9000000,0x60606f9f9060606,0x40000001001000000,0,0x40000001001000000⟩
def Od:E:=⟨385875968,0xffff0000000000,0x1818181818181818,0xe7e70000000000,0x18e7e71818181818,0x1001000040000000,0,0x1001000040000000⟩
def Oe:E:=⟨24696061952,0xff00000000000000,0xe0e0e0e0e0e0e0e0,0x1f00000000000000,0x1fe0e0e0e0e0e0e0,0x40040040000000040,0,0x40040040000000040⟩
def Of:E:=⟨1090781185,255,0x2a2a2a2a2a2a2a2a,213,0x2a2a2a2a2a2a2ad5,0x1040000001000001,0,0x1040000001000001⟩
def Ft:E:=⟨2181562370,4278255360,0x5050505050505050,2936057600,0x50505050af50af50,69793218560,0,69793218560⟩
def Fu:E:=⟨4363124740,0xff00ff0000000000,0x505050505050505,0xfa00fa0000000000,0xfa05fa0505050505,0,0,0⟩
def Fv:E:=⟨17452498960,0xff00ff00ff0000,0x8080808080808080,0x7f007f007f0000,0x807f807f807f8080,0x41001040000001000,0,0x41001040000001000⟩
def Fw:E:=⟨23,134217727,0x40201008040201008040201,133955070,0x4020100804020100ffbfdfe,64,0,64⟩
def Fx:E:=⟨1472,0x3ffffff8000000,0x80402010080402010080402,0x3fbfdfe8000000,0x804020100bfbfdfe8080402,1,0,1⟩
def Fy:E:=⟨6029312,0xffffc0000000000000,0x30180c06030180c06030180c,0xf9fcc0000000000000,0x30180cf9fcc180c06030180c,4467856773120,0,4467856773120⟩
def Fz:E:=⟨385875968,0x3ffff000000000000000000,0xc06030180c06030180c06030,0x39fcf000000000000000000,0xc39fcf180c06030180c06030,69809995776,0,69809995776⟩
def Ga:E:=⟨24696061952,0x7fc0000000000000000000000,0x70381c0e070381c0e070381c0,0xfc0000000000000000000000,0xff81c0e070381c0e070381c0,4398046515200,0,4398046515200⟩
def Gb:E:=⟨1090781249,511,0x158ac562b158ac562b158ac56,425,0x158ac562b158ac562b158ada9,68719738880,0,68719738880⟩
def Gc:E:=⟨2181562498,0x7fc0000ff803fe00,0x28140a05028140a05028140a0,0x57c0000af802be00,0x28140a05057d40a0afa82bea0,4398063288320,0,4398063288320⟩
def Gd:E:=⟨4363124996,0x7fc01ff0000001ff000000000,0x241209048241209048241209,0x7d801f60000001f6000000000,0x7d813f60482413f6048241209,0,0,0⟩
def Ge:E:=⟨17452499984,0x3fe00ff803fe00007fc0000,0x4020100804020100804020100,0x1fe007f801fe00003fc0000,0x401ff007fc01ff00803fe0100,1073741824,0,1073741824⟩
def Gf:E:=⟨3520,0x7ffffffffffff8000000000,0x2001000800400200100080040020010008004,0x7fefff7ffbffd8000000000,0x200100080040027fefff7ffbffd8010008004,68719476736,0,68719476736⟩
def Gg:E:=⟨14417920,0x1ffffff80000000000000000000000,0x1c00e007003801c00e007003801c00e0070038,0x1fc7fe380000000000000000000000,0x1c00e0071fc7fe380e007003801c00e0070038,68736520256,0,68736520256⟩
def Gh:E:=⟨922746880,0x7fffffe00000000000000000000000000000,0xe007003801c00e007003801c00e007003801c0,0x78ffc7e00000000000000000000000000000,0xe078ffc7e1c00e007003801c00e007003801c0,266240,0,266240⟩
def Gi:E:=⟨59055800320,0xfff800000000000000000000000000000000000,0xf007803c01e00f007803c01e00f007803c01e00,0xff800000000000000000000000000000000000,0xfff803c01e00f007803c01e00f007803c01e00,16777216,0,16777216⟩
def Gj:E:=⟨1090781249,8191,0x126093049824c126093049824c126093049824c,7603,0x126093049824c126093049824c1260930499db3,1073741888,0,1073741888⟩
def Gk:E:=⟨2181562498,0xfff8000000000fff8003ffe000,0x240120090048024012009004802401200900480,0xdbf8000000000dbf80036fe000,0x2401200900480dbf9200900480dbf92036fe480,68719480832,0,68719480832⟩
def Gl:E:=⟨4363124996,0xfff8003ffe0000000000001fff0000000000000,0x8804402201100880440220110088044022011,0xff70003fdc0000000000001fee0000000000000,0xff70047fdc0110088044023fee0088044022011,0,0,0⟩
def Gm:E:=⟨34904999968,0x7ffc0000000000000000000,0x891448a245122891448a245122891448a245122,0x3b740000000000000000000,0x891448a2451228913b76245122891448a245122,1,0,1⟩
def Gn:E:=⟨61,65535,0x7070707070707,63736,0x707070707f8f8,0,0,0⟩
def Go:E:=⟨3904,0xffffff0000,6781891203569688,996028121088,6782783748249624,0,0,0⟩
def Gp:E:=⟨1023410176,0xffff0000000000,0xe0e0e0e0e0e0e0,8759809138491392,8760774983999712,0,0,0⟩
def Gq:E:=⟨16777281,255,0x28282828282828,215,0x282828282828d7,0,0,0⟩
def Gr:E:=⟨67109124,0xff0000ff0000,282578800148737,0xfe0000fe0000,560755258556673,64,0,64⟩
def Gs:E:=⟨134218248,0,0x52525252525252,0,0x52525252525252,4097,0,4097⟩
def Gt:E:=⟨536872992,0xff00000000,0x84848484848484,528280977408,0x84847b84848484,4096,0,4096⟩
def Gu:E:=⟨2496,1073737728,4363141380,1005563904,5300531460,4096,0,4096⟩
def Gv:E:=⟨654311424,67645734912,61083979320,7516192768,8470629944,0,0,0⟩
def Gw:E:=⟨16777281,63,13089424140,51,13089424179,0,0,0⟩
def Gx:E:=⟨67109124,67662249984,1090785345,66588246016,66605027393,64,0,64⟩
def Gy:E:=⟨536872992,1056964608,37086701730,486539264,37002815650,4097,0,4097⟩
def K4:E:=⟨15,16383,811647363,15996,811662972,0,0,0⟩
def Gz:E:=⟨960,268419072,3246589452,243056640,3464283660,262144,0,262144⟩
def K5:E:=⟨4161,127,5410982420,107,5410982507,1,0,1⟩
def K6:E:=⟨8322,2097024,8657571872,1568640,8658612128,4096,0,4096⟩
def Ha:E:=⟨16644,266338304,17585692865,130023424,17579401409,262208,0,262208⟩
def Hb:E:=⟨33288,34091302912,2705491210,31406948352,31428085002,0,0,0⟩
def Hc:E:=⟨960,268419072,3246589452,243056640,3464283660,0,0,0⟩
def Hd:E:=⟨61440,34091302912,30301501552,4026531840,4263262320,0,0,0⟩
def He:E:=⟨16644,266338304,17585692865,130023424,17579401409,64,0,64⟩
def Hf:E:=⟨3520,0xfffffffffff,0x10020040080100200400801,0xffdffbff7fe,0x100200400801ffdffbff7fe,1073745920,0,1073745920⟩
def Hg:E:=⟨922746880,0xfffffc0000000000000000,0x700e01c0380700e01c038070,0xf1fe3c0000000000000000,0x70f1fe3c380700e01c038070,281474976972801,0,281474976972801⟩
def Hh:E:=⟨59055800320,0x7ff0000000000000000000000,0x780f01e03c0780f01e03c0780,0x7f0000000000000000000000,0x7ff01e03c0780f01e03c0780,4466782765120,0,4466782765120⟩
def Hi:E:=⟨1090781248,0,0x9312624c4989312624c49893,0,0x9312624c4989312624c49893,285941742702592,0,285941742702592⟩
def Hj:E:=⟨4363124992,0x7ff001ffc00000000003ff800,0x40080100200400801002004,0x7fb001fec00000000003fd800,0x7fb009fec02004008013fd804,0,0,0⟩
def Hk:E:=⟨17452499968,0xffe003ff800001ffc00000,0x2004008010020040080100200,0xbfe002ff8000017fc00000,0x200bfe802ffa004017fd00200,281544786968641,0,281544786968641⟩
def Hl:E:=⟨34904999936,0xffe00000000,0x4488911222444889112224448,8169027796992,0x4488911222444876f12224448,4399137296384,0,4399137296384⟩
def Hm:E:=⟨15,1048575,0xc0300c0300c03,1045500,0xc0300c03ff3fc,64,0,64⟩
def Hn:E:=⟨960,0xfffff00000,0x300c0300c0300c,0xfcff300000,0x300cfcff30300c,262144,0,262144⟩
def Ho:E:=⟨61440,0x3ff0000000000,0x1c0701c0701c070,0x38f0000000000,0x1c38f1c0701c070,68736253952,0,68736253952⟩
def Hp:E:=⟨251658240,0xffc000000000000,0xe0380e0380e0380,0x1fc000000000000,0x1ff80e0380e0380,1073745920,0,1073745920⟩
def Hq:E:=⟨16781377,1023,0x250942509425094,875,0x25094250942536b,1073741888,0,1073741888⟩
def Hr:E:=⟨33562754,1073740800,0x481204812048120,771456000,0x48120482dfb7d20,68719476736,0,68719476736⟩
def Hs:E:=⟨67125508,0xffc00ffc0000000,73255032062018625,0xef800ef80000000,0xef841ef84110441,4096,0,4096⟩
def Ht:E:=⟨134251016,0x3ff0000000000,0x82a0a82a0a82a0a,550855325515776,0x829f582a0a82a0a,68736253953,0,68736253953⟩
def Hu:E:=⟨63,0x1fffffffffffffffff,0x700000e00001c0000380000700000e00001c0000380000700000e00001c00003800007,0x1ffffe3ffffc7ffff8,0x700000e00001c0000380000700000e00001c0000380000700000fffffe3ffffc7ffff8,68719476800,0,68719476800⟩
def Hv:E:=⟨4032,0x1ffffffffffffffffffffffe00000000000000000,0x180000300000600000c0000180000300000600000c0000180000300000600000c000018,0x1ffff9fffff3ffffe7ffffce00000000000000000,0x180000300000600000c000018000031ffff9fffff3ffffe7ffffce0000600000c000018,4398046511105,0,4398046511105⟩
def Hw:E:=⟨258048,0xfffffe0000000000000000000000000000000000000000,0x3e00007c0000f80001f00003e00007c0000f80001f00003e00007c0000f80001f00003e0,0xfff83e0000000000000000000000000000000000000000,0x3e00007c0000f80001f00003e0fff83e000f80001f00003e00007c0000f80001f00003e0,285941742960640,0,285941742960640⟩
def Hx:E:=⟨16515072,0x3fffffffffff0000000000000000000000000000000000000000000000,0x3c0000780000f00001e00003c0000780000f00001e00003c0000780000f00001e00003c00,0x3fe1ffffc3ff0000000000000000000000000000000000000000000000,0x3c0000780000f003fe1ffffc3ff00780000f00001e00003c0000780000f00001e00003c00,281476050718720,0,281476050718720⟩
def Hy:E:=⟨67645734912,0x7fffff000000000000000000000000000000000000000000000000000000000000000000000,0x7c0000f80001f00003e00007c0000f80001f00003e00007c0000f80001f00003e00007c0000,0x3ffff000000000000000000000000000000000000000000000000000000000000000000000,0x3fffff80001f00003e00007c0000f80001f00003e00007c0000f80001f00003e00007c0000,1090523201,0,1090523201⟩
def Hz:E:=⟨1090785345,8388607,0x444280888501110a0222140444280888501110a0222140444280888501110a022214044428,8109015,0x444280888501110a0222140444280888501110a0222140444280888501110a0222147bbbd7,285941742702656,0,285941742702656⟩
def Ia:E:=⟨2181570690,0x7fffff00000000000000000000000fffffe000003fffff800000,0x88040110080220100440200880401100802201004402008804011008022010044020088040,0x777fbf00000000000000000000000eeff7e000003bbfdf800000,0x8804011008022010044020777fbf11008022010044020088040eeff7e220103bbfdf888040,1074003968,0,1074003968⟩
def Ib:E:=⟨4363141380,0x7fffff000001fffffc00000000000000000000000000007fffff00000000000000000000000,0x881001102002204004408008810011020022040044080088100110200220400440800881,0x7ff77e000001ffddf800000000000000000000000000007ff77e00000000000000000000000,0x7ff77e001103ffddf80044080088100110200220400440fff77e00110200220400440800881,16777216,0,16777216⟩
def Ic:E:=⟨8726282760,0xfffffe0000000000000000000000000000000000000000,0x111012222024444048888091110122220244440488880911101222202444404888809111012,0xdddfda0000000000000000000000000000000000000000,0x11101222202444404888809111012dddfda4440488880911101222202444404888809111012,285942816702464,0,285942816702464⟩
def Id:E:=⟨17452565520,0xfffffe000003fffff800000000000000003fffff800000000001fffffc00000000000,0x200100400200800401000802001004002008004010008020010040020080040100080200100,0xbffdfe000002fff7f800000000000000002fff7f8000000000017ffbfc00000000000,0x200100bffdfe800402fff7fa00100400200800402fff7fa001004002017ffbfd00080200100,1,0,1⟩
def Ie:E:=⟨63,0x1fffffffffffffffff,0x700000e00001c0000380000700000e00001c0000380000700000e00001c00003800007,0x1ffffe3ffffc7ffff8,0x700000e00001c0000380000700000e00001c0000380000700000fffffe3ffffc7ffff8,0x40041000000001000,0,0x40041000000001000⟩
def If:E:=⟨4032,0x1ffffffffffffffffffffffe00000000000000000,0x180000300000600000c0000180000300000600000c0000180000300000600000c000018,0x1ffff9fffff3ffffe7ffffce00000000000000000,0x180000300000600000c000018000031ffff9fffff3ffffe7ffffce0000600000c000018,0,0,0⟩
def Ig:E:=⟨258048,0xfffffe0000000000000000000000000000000000000000,0x3e00007c0000f80001f00003e00007c0000f80001f00003e00007c0000f80001f00003e0,0xfff83e0000000000000000000000000000000000000000,0x3e00007c0000f80001f00003e0fff83e000f80001f00003e00007c0000f80001f00003e0,0x1040041000000000,0,0x1040041000000000⟩
def Ih:E:=⟨16515072,0x3fffffffffff0000000000000000000000000000000000000000000000,0x3c0000780000f00001e00003c0000780000f00001e00003c0000780000f00001e00003c00,0x3fe1ffffc3ff0000000000000000000000000000000000000000000000,0x3c0000780000f003fe1ffffc3ff00780000f00001e00003c0000780000f00001e00003c00,0x1001040000000041,0,0x1001040000000041⟩
def Ii:E:=⟨1056964608,0xfffffffffffc000000000000000000000000000000000000000000000000000000000,0x3c0000780000f00001e00003c0000780000f00001e00003c0000780000f00001e00003c000,0xf87ffff0fffc000000000000000000000000000000000000000000000000000000000,0x3c000f87ffff0fffc1e00003c0000780000f00001e00003c0000780000f00001e00003c000,0x41000000001000000,0,0x41000000001000000⟩
def Ij:E:=⟨67645734912,0x7fffff000000000000000000000000000000000000000000000000000000000000000000000,0x7c0000f80001f00003e00007c0000f80001f00003e00007c0000f80001f00003e00007c0000,0x3ffff000000000000000000000000000000000000000000000000000000000000000000000,0x3fffff80001f00003e00007c0000f80001f00003e00007c0000f80001f00003e00007c0000,0x40001040040041041,0,0x40001040040041041⟩
def Ik:E:=⟨1090785345,8388607,0x444280888501110a0222140444280888501110a0222140444280888501110a022214044428,8109015,0x444280888501110a0222140444280888501110a0222140444280888501110a0222147bbbd7,0x40040000000001040,0,0x40040000000001040⟩
def Il:E:=⟨2181570690,0x7fffff00000000000000000000000fffffe000003fffff800000,0x88040110080220100440200880401100802201004402008804011008022010044020088040,0x777fbf00000000000000000000000eeff7e000003bbfdf800000,0x8804011008022010044020777fbf11008022010044020088040eeff7e220103bbfdf888040,0x1001040001000001,0,0x1001040001000001⟩
def Im:E:=⟨4363141380,0x7fffff000001fffffc00000000000000000000000000007fffff00000000000000000000000,0x881001102002204004408008810011020022040044080088100110200220400440800881,0x7ff77e000001ffddf800000000000000000000000000007ff77e00000000000000000000000,0x7ff77e001103ffddf80044080088100110200220400440fff77e00110200220400440800881,0x40001000000040000,0,0x40001000000040000⟩
def In:E:=⟨8726282760,0xfffffe0000000000000000000000000000000000000000,0x111012222024444048888091110122220244440488880911101222202444404888809111012,0xdddfda0000000000000000000000000000000000000000,0x11101222202444404888809111012dddfda4440488880911101222202444404888809111012,0x1040041000000000,0,0x1040041000000000⟩
def Io:E:=⟨17452565520,0xfffffe000003fffff800000000000000003fffff800000000001fffffc00000000000,0x200100400200800401000802001004002008004010008020010040020080040100080200100,0xbffdfe000002fff7f800000000000000002fff7f8000000000017ffbfc00000000000,0x200100bffdfe800402fff7fa00100400200800402fff7fa001004002017ffbfd00080200100,0x41000040040000000,0,0x41000040040000000⟩
def Ip:E:=⟨63,0x1fffffffffffffffff,0x700000e00001c0000380000700000e00001c0000380000700000e00001c00003800007,0x1ffffe3ffffc7ffff8,0x700000e00001c0000380000700000e00001c0000380000700000fffffe3ffffc7ffff8,1073741888,0,1073741888⟩
def Iq:E:=⟨4032,0x1ffffffffffffffffffffffe00000000000000000,0x180000300000600000c0000180000300000600000c0000180000300000600000c000018,0x1ffff9fffff3ffffe7ffffce00000000000000000,0x180000300000600000c000018000031ffff9fffff3ffffe7ffffce0000600000c000018,281543713226816,0,281543713226816⟩
def Ir:E:=⟨258048,0xfffffe0000000000000000000000000000000000000000,0x3e00007c0000f80001f00003e00007c0000f80001f00003e00007c0000f80001f00003e0,0xfff83e0000000000000000000000000000000000000000,0x3e00007c0000f80001f00003e0fff83e000f80001f00003e00007c0000f80001f00003e0,4466782769152,0,4466782769152⟩
def Is:E:=⟨16515072,0x3fffffffffff0000000000000000000000000000000000000000000000,0x3c0000780000f00001e00003c0000780000f00001e00003c0000780000f00001e00003c00,0x3fe1ffffc3ff0000000000000000000000000000000000000000000000,0x3c0000780000f003fe1ffffc3ff00780000f00001e00003c0000780000f00001e00003c00,4398046773249,0,4398046773249⟩
def It:E:=⟨1056964608,0xfffffffffffc000000000000000000000000000000000000000000000000000000000,0x3c0000780000f00001e00003c0000780000f00001e00003c0000780000f00001e00003c000,0xf87ffff0fffc000000000000000000000000000000000000000000000000000000000,0x3c000f87ffff0fffc1e00003c0000780000f00001e00003c0000780000f00001e00003c000,1073745921,0,1073745921⟩
def Iu:E:=⟨67645734912,0x7fffff000000000000000000000000000000000000000000000000000000000000000000000,0x7c0000f80001f00003e00007c0000f80001f00003e00007c0000f80001f00003e00007c0000,0x3ffff000000000000000000000000000000000000000000000000000000000000000000000,0x3fffff80001f00003e00007c0000f80001f00003e00007c0000f80001f00003e00007c0000,285941742960705,0,285941742960705⟩
def Iv:E:=⟨1090785345,8388607,0x444280888501110a0222140444280888501110a0222140444280888501110a022214044428,8109015,0x444280888501110a0222140444280888501110a0222140444280888501110a0222147bbbd7,1073741888,0,1073741888⟩
def Iw:E:=⟨2181570690,0x7fffff00000000000000000000000fffffe000003fffff800000,0x88040110080220100440200880401100802201004402008804011008022010044020088040,0x777fbf00000000000000000000000eeff7e000003bbfdf800000,0x8804011008022010044020777fbf11008022010044020088040eeff7e220103bbfdf888040,1074008065,0,1074008065⟩
def Ix:E:=⟨4363141380,0x7fffff000001fffffc00000000000000000000000000007fffff00000000000000000000000,0x881001102002204004408008810011020022040044080088100110200220400440800881,0x7ff77e000001ffddf800000000000000000000000000007ff77e00000000000000000000000,0x7ff77e001103ffddf80044080088100110200220400440fff77e00110200220400440800881,285873023221761,0,285873023221761⟩
def Iy:E:=⟨8726282760,0xfffffe0000000000000000000000000000000000000000,0x111012222024444048888091110122220244440488880911101222202444404888809111012,0xdddfda0000000000000000000000000000000000000000,0x11101222202444404888809111012dddfda4440488880911101222202444404888809111012,68736258048,0,68736258048⟩
def Iz:E:=⟨34905131040,0x1fffffc0000000000000000000000000000000000,0x422204844409088812111024222048444090888121110242220484440908881211102422204,0xf777ec0000000000000000000000000000000000,0x42220484440908881211102422204844408f777ee1110242220484440908881211102422204,17039424,0,17039424⟩
def Ja:E:=⟨63,0x1fffffffffffffffff,0x700000e00001c0000380000700000e00001c0000380000700000e00001c00003800007,0x1ffffe3ffffc7ffff8,0x700000e00001c0000380000700000e00001c0000380000700000fffffe3ffffc7ffff8,17039360,0,17039360⟩
def Jb:E:=⟨4032,0x1ffffffffffffffffffffffe00000000000000000,0x180000300000600000c0000180000300000600000c0000180000300000600000c000018,0x1ffff9fffff3ffffe7ffffce00000000000000000,0x180000300000600000c000018000031ffff9fffff3ffffe7ffffce0000600000c000018,281474976714752,0,281474976714752⟩
def Jc:E:=⟨258048,0xfffffe0000000000000000000000000000000000000000,0x3e00007c0000f80001f00003e00007c0000f80001f00003e00007c0000f80001f00003e0,0xfff83e0000000000000000000000000000000000000000,0x3e00007c0000f80001f00003e0fff83e000f80001f00003e00007c0000f80001f00003e0,285942816444416,0,285942816444416⟩
def Jd:E:=⟨16515072,0x3fffffffffff0000000000000000000000000000000000000000000000,0x3c0000780000f00001e00003c0000780000f00001e00003c0000780000f00001e00003c00,0x3fe1ffffc3ff0000000000000000000000000000000000000000000000,0x3c0000780000f003fe1ffffc3ff00780000f00001e00003c0000780000f00001e00003c00,4398046511169,0,4398046511169⟩
def Je:E:=⟨1056964608,0xfffffffffffc000000000000000000000000000000000000000000000000000000000,0x3c0000780000f00001e00003c0000780000f00001e00003c0000780000f00001e00003c000,0xf87ffff0fffc000000000000000000000000000000000000000000000000000000000,0x3c000f87ffff0fffc1e00003c0000780000f00001e00003c0000780000f00001e00003c000,1090519105,0,1090519105⟩
def Jf:E:=⟨67645734912,0x7fffff000000000000000000000000000000000000000000000000000000000000000000000,0x7c0000f80001f00003e00007c0000f80001f00003e00007c0000f80001f00003e00007c0000,0x3ffff000000000000000000000000000000000000000000000000000000000000000000000,0x3fffff80001f00003e00007c0000f80001f00003e00007c0000f80001f00003e00007c0000,68719738945,0,68719738945⟩
def Jg:E:=⟨1090785345,8388607,0x444280888501110a0222140444280888501110a0222140444280888501110a022214044428,8109015,0x444280888501110a0222140444280888501110a0222140444280888501110a0222147bbbd7,4398063550464,0,4398063550464⟩
def Jh:E:=⟨4363141380,0x7fffff000001fffffc00000000000000000000000000007fffff00000000000000000000000,0x881001102002204004408008810011020022040044080088100110200220400440800881,0x7ff77e000001ffddf800000000000000000000000000007ff77e00000000000000000000000,0x7ff77e001103ffddf80044080088100110200220400440fff77e00110200220400440800881,64,0,64⟩
def Ji:E:=⟨8726282760,0xfffffe0000000000000000000000000000000000000000,0x111012222024444048888091110122220244440488880911101222202444404888809111012,0xdddfda0000000000000000000000000000000000000000,0x11101222202444404888809111012dddfda4440488880911101222202444404888809111012,285942816444416,0,285942816444416⟩
def Jj:E:=⟨17452565520,0xfffffe000003fffff800000000000000003fffff800000000001fffffc00000000000,0x200100400200800401000802001004002008004010008020010040020080040100080200100,0xbffdfe000002fff7f800000000000000002fff7f8000000000017ffbfc00000000000,0x200100bffdfe800402fff7fa00100400200800402fff7fa001004002017ffbfd00080200100,281544786968641,0,281544786968641⟩
def Jk:E:=⟨34905131040,0x1fffffc0000000000000000000000000000000000,0x422204844409088812111024222048444090888121110242220484440908881211102422204,0xf777ec0000000000000000000000000000000000,0x42220484440908881211102422204844408f777ee1110242220484440908881211102422204,281474976714753,0,281474976714753⟩
def Jl:E:=⟨63,0x1fffffffffffffffff,0x700000e00001c0000380000700000e00001c0000380000700000e00001c00003800007,0x1ffffe3ffffc7ffff8,0x700000e00001c0000380000700000e00001c0000380000700000fffffe3ffffc7ffff8,285942816440385,0,285942816440385⟩
def Jm:E:=⟨4032,0x1ffffffffffffffffffffffe00000000000000000,0x180000300000600000c0000180000300000600000c0000180000300000600000c000018,0x1ffff9fffff3ffffe7ffffce00000000000000000,0x180000300000600000c000018000031ffff9fffff3ffffe7ffffce0000600000c000018,0x40041040000001,0,0x40041040000001⟩
def Jn:E:=⟨258048,0xfffffe0000000000000000000000000000000000000000,0x3e00007c0000f80001f00003e00007c0000f80001f00003e00007c0000f80001f00003e0,0xfff83e0000000000000000000000000000000000000000,0x3e00007c0000f80001f00003e0fff83e000f80001f00003e00007c0000f80001f00003e0,0x40000040000001,0,0x40000040000001⟩
def Jo:E:=⟨1056964608,0xfffffffffffc000000000000000000000000000000000000000000000000000000000,0x3c0000780000f00001e00003c0000780000f00001e00003c0000780000f00001e00003c000,0xf87ffff0fffc000000000000000000000000000000000000000000000000000000000,0x3c000f87ffff0fffc1e00003c0000780000f00001e00003c0000780000f00001e00003c000,0x40001000041000,0,0x40001000041000⟩
def Jp:E:=⟨67645734912,0x7fffff000000000000000000000000000000000000000000000000000000000000000000000,0x7c0000f80001f00003e00007c0000f80001f00003e00007c0000f80001f00003e00007c0000,0x3ffff000000000000000000000000000000000000000000000000000000000000000000000,0x3fffff80001f00003e00007c0000f80001f00003e00007c0000f80001f00003e00007c0000,285873039999040,0,285873039999040⟩
def Jq:E:=⟨1090785345,8388607,0x444280888501110a0222140444280888501110a0222140444280888501110a022214044428,8109015,0x444280888501110a0222140444280888501110a0222140444280888501110a0222147bbbd7,281543696187457,0,281543696187457⟩
def Jr:E:=⟨2181570690,0x7fffff00000000000000000000000fffffe000003fffff800000,0x88040110080220100440200880401100802201004402008804011008022010044020088040,0x777fbf00000000000000000000000eeff7e000003bbfdf800000,0x8804011008022010044020777fbf11008022010044020088040eeff7e220103bbfdf888040,0x40001000040000,0,0x40001000040000⟩
def Js:E:=⟨4363141380,0x7fffff000001fffffc00000000000000000000000000007fffff00000000000000000000000,0x881001102002204004408008810011020022040044080088100110200220400440800881,0x7ff77e000001ffddf800000000000000000000000000007ff77e00000000000000000000000,0x7ff77e001103ffddf80044080088100110200220400440fff77e00110200220400440800881,281474993487872,0,281474993487872⟩
def Jt:E:=⟨8726282760,0xfffffe0000000000000000000000000000000000000000,0x111012222024444048888091110122220244440488880911101222202444404888809111012,0xdddfda0000000000000000000000000000000000000000,0x11101222202444404888809111012dddfda4440488880911101222202444404888809111012,0x40000040000001,0,0x40000040000001⟩
def Ju:E:=⟨17452565520,0xfffffe000003fffff800000000000000003fffff800000000001fffffc00000000000,0x200100400200800401000802001004002008004010008020010040020080040100080200100,0xbffdfe000002fff7f800000000000000002fff7f8000000000017ffbfc00000000000,0x200100bffdfe800402fff7fa00100400200800402fff7fa001004002017ffbfd00080200100,285873023225856,0,285873023225856⟩
def Jv:E:=⟨34905131040,0x1fffffc0000000000000000000000000000000000,0x422204844409088812111024222048444090888121110242220484440908881211102422204,0xf777ec0000000000000000000000000000000000,0x42220484440908881211102422204844408f777ee1110242220484440908881211102422204,0x40040040000001,0,0x40040040000001⟩
def Jw:E:=⟨63,0x1fffffffffffffffff,0x700000e00001c0000380000700000e00001c0000380000700000e00001c00003800007,0x1ffffe3ffffc7ffff8,0x700000e00001c0000380000700000e00001c0000380000700000fffffe3ffffc7ffff8,0x1001001040000000000,0,0x1001001040000000000⟩
def Jx:E:=⟨4032,0x1ffffffffffffffffffffffe00000000000000000,0x180000300000600000c0000180000300000600000c0000180000300000600000c000018,0x1ffff9fffff3ffffe7ffffce00000000000000000,0x180000300000600000c000018000031ffff9fffff3ffffe7ffffce0000600000c000018,17039361,0,17039361⟩
def Jy:E:=⟨258048,0xfffffe0000000000000000000000000000000000000000,0x3e00007c0000f80001f00003e00007c0000f80001f00003e00007c0000f80001f00003e0,0xfff83e0000000000000000000000000000000000000000,0x3e00007c0000f80001f00003e0fff83e000f80001f00003e00007c0000f80001f00003e0,0x1040001000000001,0,0x1040001000000001⟩
def Jz:E:=⟨16515072,0x3fffffffffff0000000000000000000000000000000000000000000000,0x3c0000780000f00001e00003c0000780000f00001e00003c0000780000f00001e00003c00,0x3fe1ffffc3ff0000000000000000000000000000000000000000000000,0x3c0000780000f003fe1ffffc3ff00780000f00001e00003c0000780000f00001e00003c00,0x40040001001041040,0,0x40040001001041040⟩
def Ka:E:=⟨1056964608,0xfffffffffffc000000000000000000000000000000000000000000000000000000000,0x3c0000780000f00001e00003c0000780000f00001e00003c0000780000f00001e00003c000,0xf87ffff0fffc000000000000000000000000000000000000000000000000000000000,0x3c000f87ffff0fffc1e00003c0000780000f00001e00003c0000780000f00001e00003c000,0x40000000001000,0,0x40000000001000⟩
def Kb:E:=⟨67645734912,0x7fffff000000000000000000000000000000000000000000000000000000000000000000000,0x7c0000f80001f00003e00007c0000f80001f00003e00007c0000f80001f00003e00007c0000,0x3ffff000000000000000000000000000000000000000000000000000000000000000000000,0x3fffff80001f00003e00007c0000f80001f00003e00007c0000f80001f00003e00007c0000,0x1040001001040000040,0,0x1040001001040000040⟩
def Kc:E:=⟨1090785345,8388607,0x444280888501110a0222140444280888501110a0222140444280888501110a022214044428,8109015,0x444280888501110a0222140444280888501110a0222140444280888501110a0222147bbbd7,0x1001001040001000000,0,0x1001001040001000000⟩
def Kd:E:=⟨2181570690,0x7fffff00000000000000000000000fffffe000003fffff800000,0x88040110080220100440200880401100802201004402008804011008022010044020088040,0x777fbf00000000000000000000000eeff7e000003bbfdf800000,0x8804011008022010044020777fbf11008022010044020088040eeff7e220103bbfdf888040,0x40000001000041000,0,0x40000001000041000⟩
def Ke:E:=⟨4363141380,0x7fffff000001fffffc00000000000000000000000000007fffff00000000000000000000000,0x881001102002204004408008810011020022040044080088100110200220400440800881,0x7ff77e000001ffddf800000000000000000000000000007ff77e00000000000000000000000,0x7ff77e001103ffddf80044080088100110200220400440fff77e00110200220400440800881,0x40001000040000000,0,0x40001000040000000⟩
def Kf:E:=⟨8726282760,0xfffffe0000000000000000000000000000000000000000,0x111012222024444048888091110122220244440488880911101222202444404888809111012,0xdddfda0000000000000000000000000000000000000000,0x11101222202444404888809111012dddfda4440488880911101222202444404888809111012,0x1040041000000001,0,0x1040041000000001⟩
def Kg:E:=⟨17452565520,0xfffffe000003fffff800000000000000003fffff800000000001fffffc00000000000,0x200100400200800401000802001004002008004010008020010040020080040100080200100,0xbffdfe000002fff7f800000000000000002fff7f8000000000017ffbfc00000000000,0x200100bffdfe800402fff7fa00100400200800402fff7fa001004002017ffbfd00080200100,0x40000000000040,0,0x40000000000040⟩
def Kh:E:=⟨34905131040,0x1fffffc0000000000000000000000000000000000,0x422204844409088812111024222048444090888121110242220484440908881211102422204,0xf777ec0000000000000000000000000000000000,0x42220484440908881211102422204844408f777ee1110242220484440908881211102422204,4398063554625,0,4398063554625⟩
abbrev u0:J->Bool:=fun s=>!Y 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2398662340505216616480 12 s.ls s.pz s.ws
abbrev y4:J->Bool:=fun s=>!Y 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 12 s.ls s.pz s.ws
abbrev l7:J->Bool:=fun s=>!Y 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 153514389792333863454752 12 s.ls s.pz s.ws
abbrev Df:List (ℕ×ℕ):=[]
abbrev qd:List E:=X 455 387 Df F
abbrev qn (k:ℕ) (s:J):Bool:=!Y 455 387 68 0xff 0 k s.ls s.pz s.ws
abbrev b8:List J:=((a4 455 [] qd).filter (a2 0xff 0 0 3)).map (fun l=>⟨0,Nat.sub 0 (V l),l⟩)
abbrev Dg:List (ℕ×ℕ):=[(455,4)]
abbrev qe:List E:=X 29127 387 Dg F
abbrev qo (k:ℕ) (s:J):Bool:=!Y 29127 387 28740 0xfffff 32 k s.ls s.pz s.ws
abbrev f8:List J:=((a4 29127 [] qe).filter (a2 0xfffff 32 32 4)).map (fun l=>⟨0,Nat.sub 32 (V l),l⟩)
abbrev Dh:List (ℕ×ℕ):=[(587204835,5)]
abbrev qf:List E:=X 596379875 526467 Dh (B 4079)
abbrev qp (k:ℕ) (s:J):Bool:=!Y 596379875 526467 595853408 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev qx:List J:=((a4 596379875 [] qf).filter (a2 0x7ffffffff 32 33 6)).map (fun l=>⟨0,Nat.sub 33 (V l),l⟩)
abbrev Di:List (ℕ×ℕ):=[]
abbrev qg:List E:=X 869216307 273154067 Di (B 2031)
abbrev qq (k:ℕ) (s:J):Bool:=!Y 869216307 273154067 596062240 0xfffffffffffffff 0 k s.ls s.pz s.ws
abbrev qy:List J:=((a4 869216307 [] qg).filter (a2 0xfffffffffffffff 0 0 6)).map (fun l=>⟨0,Nat.sub 0 (V l),l⟩)
abbrev Dj:List (ℕ×ℕ):=[]
abbrev qh:List E:=X 55629840435 273154067 Dj (B 2015)
abbrev qr (k:ℕ) (s:J):Bool:=!Y 55629840435 273154067 55356686368 0xfffffffffffffff 0 k s.ls s.pz s.ws
abbrev qz:List J:=((a4 55629840435 [] qh).filter (a2 0xfffffffffffffff 0 0 6)).map (fun l=>⟨0,Nat.sub 0 (V l),l⟩)
abbrev Bf:List (ℕ×ℕ):=[(37590141155,7),(55629843648,7),(55629840435,7),(53435436145,7),(52626197617,7)]
def Bc:List E:=[Oo,Op,Oq,Os,Ot,Ou,Ov]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qo:X 55629843699 273157267 Bf (B 2015)=Bc:=by decide +kernel
abbrev uM (k:ℕ) (s:J):Bool:=!Y 55629843699 273157267 55356686432 0x7ffffffffffffffffffffffff 545392672 k s.ls s.pz s.ws
abbrev xJ:List J:=((a4 55629843699 [] Bc).filter (a2 0x7ffffffffffffffffffffffff 545392672 579479714 9)).map (fun l=>⟨0,Nat.sub 579479714 (V l),l⟩)
abbrev Bg:List (ℕ×ℕ):=[]
abbrev rU:List E:=X 2405 2305 Bg F
abbrev uN (k:ℕ) (s:J):Bool:=!Y 2405 2305 100 0x1ff 0 k s.ls s.pz s.ws
abbrev xK:List J:=((a4 2405 [] rU).filter (a2 0x1ff 0 0 3)).map (fun l=>⟨0,Nat.sub 0 (V l),l⟩)
abbrev Bh:List (ℕ×ℕ):=[(117440519,4)]
abbrev rV:List E:=X 117440967 67109251 Bh F
abbrev uO (k:ℕ) (s:J):Bool:=!Y 117440967 67109251 50331716 0xfffff 32 k s.ls s.pz s.ws
abbrev xL:List J:=((a4 117440967 [] rV).filter (a2 0xfffff 32 33 5)).map (fun l=>⟨0,Nat.sub 33 (V l),l⟩)
abbrev Bi:List (ℕ×ℕ):=[(117440967,6),(234881934,5)]
abbrev rW:List E:=X 251659215 67109251 Bi F
abbrev uQ (k:ℕ) (s:J):Bool:=!Y 251659215 67109251 184549964 0x7ffffffff 2080 k s.ls s.pz s.ws
abbrev xM:List J:=((a4 251659215 [] rW).filter (a2 0x7ffffffff 2080 2144 6)).map (fun l=>⟨0,Nat.sub 2144 (V l),l⟩)
abbrev Bj:List (ℕ×ℕ):=[(2405,4)]
abbrev rX:List E:=X 620759397 67111169 Bj (B 4094)
abbrev uR (k:ℕ) (s:J):Bool:=!Y 620759397 67111169 553648228 0xfffff 32 k s.ls s.pz s.ws
abbrev xN:List J:=((a4 620759397 [] rX).filter (a2 0xfffff 32 34 6)).map (fun l=>⟨0,Nat.sub 34 (V l),l⟩)
abbrev Bk:List (ℕ×ℕ):=[(620759397,7)]
abbrev rY:List E:=X 754977645 67111169 Bk (B 4094)
abbrev uS (k:ℕ) (s:J):Bool:=!Y 754977645 67111169 687866476 0xffffffff 32 k s.ls s.pz s.ws
abbrev xO:List J:=((a4 754977645 [] rY).filter (a2 0xffffffff 32 31 6)).map (fun l=>⟨0,Nat.sub 31 (V l),l⟩)
abbrev Bl:List (ℕ×ℕ):=[(58888028214,7),(58902183936,7),(41886154791,7),(56922210357,7)]
abbrev rZ:List E:=X 59992965175 4635230227 Bl (B 2015)
abbrev uT (k:ℕ) (s:J):Bool:=!Y 59992965175 4635230227 55357734948 0xffffffffffffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev xP:List J:=((a4 59992965175 [] rZ).filter (a2 0xffffffffffffffffffffffff 8521760 9054370 9)).map (fun l=>⟨0,Nat.sub 9054370 (V l),l⟩)
abbrev Bm:List (ℕ×ℕ):=[(45067,4)]
abbrev sB:List E:=X 45771 32899 Bm F
abbrev uU (k:ℕ) (s:J):Bool:=!Y 45771 32899 12872 0xfffff 32 k s.ls s.pz s.ws
abbrev xQ:List J:=((a4 45771 [] sB).filter (a2 0xfffff 32 33 5)).map (fun l=>⟨0,Nat.sub 33 (V l),l⟩)
abbrev Bn:List (ℕ×ℕ):=[(53435436145,7),(57797509173,7),(39728449893,6)]
abbrev sC:List E:=X 57797512565 4630514961 Bn (B 2015)
abbrev uV (k:ℕ) (s:J):Bool:=!Y 57797512565 4630514961 53166997604 0xffffffffffffffff 133152 k s.ls s.pz s.ws
abbrev xR:List J:=((a4 57797512565 [] sC).filter (a2 0xffffffffffffffff 133152 141409 8)).map (fun l=>⟨0,Nat.sub 141409 (V l),l⟩)
abbrev Bo:List (ℕ×ℕ):=[(57797512565,9)]
abbrev sD:List E:=X 59978550775 4630515091 Bo (B 2015)
abbrev uW (k:ℕ) (s:J):Bool:=!Y 59978550775 4630515091 55348035684 0xfffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev xS:List J:=((a4 59978550775 [] sD).filter (a2 0xfffffffffffffffffffffffff 32 32 9)).map (fun l=>⟨0,Nat.sub 32 (V l),l⟩)
abbrev Bp:List (ℕ×ℕ):=[(119275527,7)]
abbrev sE:List E:=X 119275975 67633539 Bp (B 4079)
abbrev uX (k:ℕ) (s:J):Bool:=!Y 119275975 67633539 51642436 0xfffffffff 32 k s.ls s.pz s.ws
abbrev xT:List J:=((a4 119275975 [] sE).filter (a2 0xfffffffff 32 32 7)).map (fun l=>⟨0,Nat.sub 32 (V l),l⟩)
abbrev Bq:List (ℕ×ℕ):=[(119275975,8),(596379875,7),(664535079,7),(620759397,6)]
abbrev sF:List E:=X 664537575 67635587 Bq (B 4079)
abbrev uY (k:ℕ) (s:J):Bool:=!Y 664537575 67635587 596901988 0x7fffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev xU:List J:=((a4 664537575 [] sF).filter (a2 0x7fffffffffffffff 8521760 9050208 8)).map (fun l=>⟨0,Nat.sub 9050208 (V l),l⟩)
abbrev Br:List (ℕ×ℕ):=[(55629843699,10),(59992965175,10),(59978550775,10),(41886157287,9),(56922213749,9),(58902183936,7),(58888028214,7)]
def Bd:List E:=[M2,Ow,Ox,Ku,Kv,Kw,Kx,K9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qp:X 59992968695 4635233683 Br (B 2015)=Bd:=by decide +kernel
abbrev uZ (k:ℕ) (s:J):Bool:=!Y 59992968695 4635233683 55357735012 0xfffffffffffffffffffffffffffffffffffffff 2233928386592 k s.ls s.pz s.ws
abbrev xV:List J:=((a4 59992968695 [] Bd).filter (a2 0xfffffffffffffffffffffffffffffffffffffff 2233928386592 2513135343713 11)).map (fun l=>⟨0,Nat.sub 2513135343713 (V l),l⟩)
abbrev Bs:List (ℕ×ℕ):=[]
abbrev sG:List E:=X 170601 34817 Bs (B 2046)
abbrev vA (k:ℕ) (s:J):Bool:=!Y 170601 34817 135784 0x3ffff 0 k s.ls s.pz s.ws
abbrev xW:List J:=((a4 170601 [] sG).filter (a2 0x3ffff 0 0 7)).map (fun l=>⟨0,Nat.sub 0 (V l),l⟩)
abbrev Bt:List (ℕ×ℕ):=[(2405,4)]
abbrev sH:List E:=X 620759397 67111169 Bt (B 4030)
abbrev vB (k:ℕ) (s:J):Bool:=!Y 620759397 67111169 553648228 0xfffff 32 k s.ls s.pz s.ws
abbrev xX:List J:=((a4 620759397 [] sH).filter (a2 0xfffff 32 35 7)).map (fun l=>⟨0,Nat.sub 35 (V l),l⟩)
abbrev Bu:List (ℕ×ℕ):=[]
abbrev sI:List E:=X 54093 33025 Bu (B 4094)
abbrev vC (k:ℕ) (s:J):Bool:=!Y 54093 33025 21068 0x3ffff 0 k s.ls s.pz s.ws
abbrev xY:List J:=((a4 54093 [] sI).filter (a2 0x3ffff 0 0 5)).map (fun l=>⟨0,Nat.sub 0 (V l),l⟩)
abbrev Bv:List (ℕ×ℕ):=[(218157069,6)]
abbrev sJ:List E:=X 755159085 67141633 Bv (B 4094)
abbrev vD (k:ℕ) (s:J):Bool:=!Y 755159085 67141633 688017452 0x7ffffff 32 k s.ls s.pz s.ws
abbrev xZ:List J:=((a4 755159085 [] sJ).filter (a2 0x7ffffff 32 32 6)).map (fun l=>⟨0,Nat.sub 32 (V l),l⟩)
abbrev Bw:List (ℕ×ℕ):=[(170601,6),(54093,6),(2405,4)]
abbrev sK:List E:=X 187245 35073 Bw (B 4094)
abbrev vE (k:ℕ) (s:J):Bool:=!Y 187245 35073 152172 0xffffffff 133152 k s.ls s.pz s.ws
abbrev yA:List J:=((a4 187245 [] sK).filter (a2 0xffffffff 133152 141344 6)).map (fun l=>⟨0,Nat.sub 141344 (V l),l⟩)
abbrev R9:List (ℕ×ℕ):=[(218157069,8)]
abbrev Vo:List E:=X 755161965 67143937 R9 (B 3582)
abbrev Yn (k:ℕ) (s:J):Bool:=!Y 755161965 67143937 688018028 0x7fffffffffffff 32 k s.ls s.pz s.ws
abbrev Zn:List J:=((a4 755161965 [] Vo).filter (fun l=>c2 755161965 [] l&&a2 0x7fffffffffffff 32 33 9 l)).map (fun l=>⟨0,Nat.sub 33 (V l),l⟩)
abbrev S0:List (ℕ×ℕ):=[(170601,8)]
abbrev Vp:List E:=X 755161965 67143937 S0 (B 2046)
abbrev Yo (k:ℕ) (s:J):Bool:=!Y 755161965 67143937 688018028 0x7fffffffffffff 32 k s.ls s.pz s.ws
abbrev Zo:List J:=((a4 755161965 [8726282760] Vp).filter (fun l=>c2 755161965 [8726282760] l&&a2 0x7fffffffffffff 32 33 9 l)).map (fun l=>⟨0,Nat.sub 33 (V l),l⟩)
abbrev S1:List (ℕ×ℕ):=[(620759397,8)]
abbrev Vq:List E:=X 755161965 67143937 S1 (B 4030)
abbrev Yp (k:ℕ) (s:J):Bool:=!Y 755161965 67143937 688018028 0x7fffffffffffff 32 k s.ls s.pz s.ws
abbrev Zp:List J:=((a4 755161965 [34905131040,8726282760] Vq).filter (fun l=>c2 755161965 [34905131040,8726282760] l&&a2 0x7fffffffffffff 32 33 9 l)).map (fun l=>⟨0,Nat.sub 33 (V l),l⟩)
abbrev S2:List (ℕ×ℕ):=[(620759397,7),(54093,6),(218157069,6),(755159085,7),(187245,7),(170601,6)]
def Q7:List E:=[Ky,Kz,La,Lb,Lc,Ld,Le]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ks:X 755161965 67143937 S2 (B 4094)=Q7:=by decide +kernel
abbrev Yq (k:ℕ) (s:J):Bool:=!Y 755161965 67143937 688018028 0x7fffffffffffff 34905131040 k s.ls s.pz s.ws
abbrev Zq:List J:=((a4 755161965 [1090785345,34905131040,8726282760] Q7).filter (fun l=>c2 755161965 [1090785345,34905131040,8726282760] l&&a2 0x7fffffffffffff 34905131040 38160447714 9 l)).map (fun l=>⟨0,Nat.sub 38160447714 (V l),l⟩)
abbrev Bx:List (ℕ×ℕ):=[(2928651,6)]
abbrev sL:List E:=X 3993615 557059 Bx (B 4094)
abbrev vF (k:ℕ) (s:J):Bool:=!Y 3993615 557059 3436556 0xffffffff 32 k s.ls s.pz s.ws
abbrev yB:List J:=((a4 3993615 [] sL).filter (a2 0xffffffff 32 32 6)).map (fun l=>⟨0,Nat.sub 32 (V l),l⟩)
abbrev By:List (ℕ×ℕ):=[(54093,6)]
abbrev sM:List E:=X 3461965 33025 By (B 4094)
abbrev vG (k:ℕ) (s:J):Bool:=!Y 3461965 33025 3428940 0x7ffffff 32 k s.ls s.pz s.ws
abbrev yC:List J:=((a4 3461965 [] sM).filter (a2 0x7ffffff 32 32 6)).map (fun l=>⟨0,Nat.sub 32 (V l),l⟩)
abbrev Bz:List (ℕ×ℕ):=[(455,4)]
abbrev sN:List E:=X 1835463 524675 Bz (B 4094)
abbrev vH (k:ℕ) (s:J):Bool:=!Y 1835463 524675 1310788 0xfffff 32 k s.ls s.pz s.ws
abbrev yD:List J:=((a4 1835463 [] sN).filter (a2 0xfffff 32 33 5)).map (fun l=>⟨0,Nat.sub 33 (V l),l⟩)
abbrev Ca:List (ℕ×ℕ):=[(455,4)]
abbrev sO:List E:=X 29127 387 Ca (B 4094)
abbrev vI (k:ℕ) (s:J):Bool:=!Y 29127 387 28740 0xfffff 32 k s.ls s.pz s.ws
abbrev yE:List J:=((a4 29127 [] sO).filter (a2 0xfffff 32 33 5)).map (fun l=>⟨0,Nat.sub 33 (V l),l⟩)
abbrev Cb:List (ℕ×ℕ):=[(3993615,7),(3461965,7),(1835463,6),(58254,6),(29127,6),(45771,6)]
abbrev sP:List E:=X 3994575 557443 Cb (B 4094)
abbrev vJ (k:ℕ) (s:J):Bool:=!Y 3994575 557443 3437132 0xfffffffffffffff 34905131040 k s.ls s.pz s.ws
abbrev yF:List J:=((a4 3994575 [] sP).filter (a2 0xfffffffffffffff 34905131040 37086701665 8)).map (fun l=>⟨0,Nat.sub 37086701665 (V l),l⟩)
abbrev Cc:List (ℕ×ℕ):=[(58254,6),(45771,6)]
abbrev sQ:List E:=X 62415 33155 Cc F
abbrev vK (k:ℕ) (s:J):Bool:=!Y 62415 33155 29260 0x7ffffffff 2080 k s.ls s.pz s.ws
abbrev yG:List J:=((a4 62415 [] sQ).filter (a2 0x7ffffffff 2080 2080 6)).map (fun l=>⟨0,Nat.sub 2080 (V l),l⟩)
abbrev Cd:List (ℕ×ℕ):=[(62415,7),(3728256,6),(2928651,6)]
abbrev sR:List E:=X 3994575 557443 Cd F
abbrev vL (k:ℕ) (s:J):Bool:=!Y 3994575 557443 3437132 0xfffffffffffffff 133152 k s.ls s.pz s.ws
abbrev yH:List J:=((a4 3994575 [] sR).filter (a2 0xfffffffffffffff 133152 137312 7)).map (fun l=>⟨0,Nat.sub 137312 (V l),l⟩)
abbrev Ce:List (ℕ×ℕ):=[(234881934,5)]
abbrev sS:List E:=X 771754926 67111298 Ce F
abbrev vM (k:ℕ) (s:J):Bool:=!Y 771754926 67111298 704643628 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev yI:List J:=((a4 771754926 [] sS).filter (a2 0x7ffffffff 32 32 5)).map (fun l=>⟨0,Nat.sub 32 (V l),l⟩)
abbrev Cf:List (ℕ×ℕ):=[(771754926,6)]
abbrev sT:List E:=X 1040191422 335547794 Cf F
abbrev vN (k:ℕ) (s:J):Bool:=!Y 1040191422 335547794 704643628 0xffffffffffffff 32 k s.ls s.pz s.ws
abbrev yJ:List J:=((a4 1040191422 [] sT).filter (a2 0xffffffffffffff 32 32 6)).map (fun l=>⟨0,Nat.sub 32 (V l),l⟩)
abbrev S3:List (ℕ×ℕ):=[(771943342,9)]
abbrev Vr:List E:=X 1040445374 335580562 S3 (B 3967)
abbrev Yr (k:ℕ) (s:J):Bool:=!Y 1040445374 335580562 704864812 0x7ffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Zr:List J:=((a4 1040445374 [] Vr).filter (fun l=>c2 1040445374 [] l&&a2 0x7ffffffffffffffffffffffff 32 32 9 l)).map (fun l=>⟨0,Nat.sub 32 (V l),l⟩)
abbrev S4:List (ℕ×ℕ):=[(771943342,9)]
abbrev Vs:List E:=X 1040445374 335580562 S4 (B 3839)
abbrev Ys (k:ℕ) (s:J):Bool:=!Y 1040445374 335580562 704864812 0x7ffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Zs:List J:=((a4 1040445374 [2181570690] Vs).filter (fun l=>c2 1040445374 [2181570690] l&&a2 0x7ffffffffffffffffffffffff 32 32 9 l)).map (fun l=>⟨0,Nat.sub 32 (V l),l⟩)
abbrev S5:List (ℕ×ℕ):=[(233016,6),(939757056,6),(771943342,8),(469876764,6),(1040191422,7),(369188886,5),(436315776,6),(436314138,6),(116508,6),(234881934,5)]
def Q8:List E:=[Lf,Lg,Lh,Li,Lj,Lk,Ll,Lm,Ln]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kt:X 1040445374 335580562 S5 F=Q8:=by decide +kernel
abbrev Yt (k:ℕ) (s:J):Bool:=!Y 1040445374 335580562 704864812 0x7ffffffffffffffffffffffff 585610922974906400 k s.ls s.pz s.ws
abbrev Zt:List J:=((a4 1040445374 [4363141380,2181570690] Q8).filter (fun l=>c2 1040445374 [4363141380,2181570690] l&&a2 0x7ffffffffffffffffffffffff 585610922974906400 658526346570242275 9 l)).map (fun l=>⟨0,Nat.sub 658526346570242275 (V l),l⟩)
abbrev Cg:List (ℕ×ℕ):=[(57797509173,7),(620759397,6),(56706990132,5)]
abbrev sU:List E:=X 57797512565 4630514961 Cg (B 2031)
abbrev vO (k:ℕ) (s:J):Bool:=!Y 57797512565 4630514961 53166997604 0xffffffffffffffff 133152 k s.ls s.pz s.ws
abbrev yK:List J:=(sU.sublists.filter (a2 0xffffffffffffffff 133152 145569 8)).map (fun l=>⟨0,Nat.sub 145569 (V l),l⟩)
abbrev Ch:List (ℕ×ℕ):=[(419532825,6),(436315776,6),(45771,6)]
abbrev sV:List E:=X 453097179 268469395 Ch F
abbrev vQ (k:ℕ) (s:J):Bool:=!Y 453097179 268469395 184627784 0x7fffffffffffffff 133152 k s.ls s.pz s.ws
abbrev yL:List J:=((a4 453097179 [] sV).filter (a2 0x7fffffffffffffff 133152 137313 7)).map (fun l=>⟨0,Nat.sub 137313 (V l),l⟩)
abbrev Ci:List (ℕ×ℕ):=[(988524160,8)]
abbrev sW:List E:=X 988524218 273190034 Ci (B 4079)
abbrev vR (k:ℕ) (s:J):Bool:=!Y 988524218 273190034 715334184 0x7ffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev yM:List J:=((a4 988524218 [] sW).filter (a2 0x7ffffffffffffffffffffffff 32 32 8)).map (fun l=>⟨0,Nat.sub 32 (V l),l⟩)
abbrev Cj:List (ℕ×ℕ):=[(234939264,6),(58254,6),(234881934,5),(201376512,4),(41610,4)]
abbrev sX:List E:=X 234939278 67142018 Cj (B 4093)
abbrev vS (k:ℕ) (s:J):Bool:=!Y 234939278 67142018 167797260 0x7ffffffff 545392672 k s.ls s.pz s.ws
abbrev yN:List J:=((a4 234939278 [] sX).filter (a2 0x7ffffffff 545392672 596519009 7)).map (fun l=>⟨0,Nat.sub 596519009 (V l),l⟩)
abbrev Ck:List (ℕ×ℕ):=[(100663686,4)]
abbrev sY:List E:=X 637692326 67111298 Ck (B 4093)
abbrev vT (k:ℕ) (s:J):Bool:=!Y 637692326 67111298 570581028 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev yO:List J:=((a4 637692326 [] sY).filter (a2 0x7ffffffff 32 34 6)).map (fun l=>⟨0,Nat.sub 34 (V l),l⟩)
abbrev Cl:List (ℕ×ℕ):=[(234939278,8),(637692326,7),(738380544,6),(174762,6),(771754926,6)]
abbrev sZ:List E:=X 771943342 67144066 Cl (B 4093)
abbrev vU (k:ℕ) (s:J):Bool:=!Y 771943342 67144066 704799276 0xfffffffffffffff 545392672 k s.ls s.pz s.ws
abbrev yP:List J:=((a4 771943342 [] sZ).filter (a2 0xfffffffffffffff 545392672 579479648 8)).map (fun l=>⟨0,Nat.sub 579479648 (V l),l⟩)
abbrev Cm:List (ℕ×ℕ):=[(2928651,6)]
abbrev tA:List E:=X 3993615 557059 Cm F
abbrev vV (k:ℕ) (s:J):Bool:=!Y 3993615 557059 3436556 0xffffffff 32 k s.ls s.pz s.ws
abbrev yQ:List J:=((a4 3993615 [] tA).filter (a2 0xffffffff 32 31 5)).map (fun l=>⟨0,Nat.sub 31 (V l),l⟩)
abbrev Cn:List (ℕ×ℕ):=[(6389784,4),(2662410,4),(973316154,6)]
abbrev tB:List E:=X 988520506 273186834 Cn F
abbrev vW (k:ℕ) (s:J):Bool:=!Y 988520506 273186834 715333672 0xfffffffffffffff 133152 k s.ls s.pz s.ws
abbrev yR:List J:=((a4 988520506 [] tB).filter (a2 0xfffffffffffffff 133152 133282 6)).map (fun l=>⟨0,Nat.sub 133282 (V l),l⟩)
abbrev Co:List (ℕ×ℕ):=[(988524160,8),(460175040,7),(11184768,6),(443129856,6),(14913024,6),(436315776,6)]
def Be:List E:=[Lo,Lp,Lq,Lr,Ls,Lt,Lu,Lv,Lw]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qq:X 1005567680 273190016 Co F=Be:=by decide +kernel
abbrev vX (k:ℕ) (s:J):Bool:=!Y 1005567680 273190016 732377664 0x7ffffffffffffffffffffff 34905131040 k s.ls s.pz s.ws
abbrev yS:List J:=((a4 1005567680 [] Be).filter (a2 0x7ffffffffffffffffffffff 34905131040 37086701664 8)).map (fun l=>⟨0,Nat.sub 37086701664 (V l),l⟩)
abbrev T9:List (ℕ×ℕ):=[(9320675,6),(587204835,5)]
abbrev cN:List E:=X 596523235 526467 T9 F
abbrev gD (k:ℕ) (s:J):Bool:=!Y 596523235 526467 595996768 0x3ffffffffffff 2080 k s.ls s.pz s.ws
abbrev kO:List J:=((a4 596523235 [] cN).filter (a2 0x3ffffffffffff 2080 2144 6)).map (fun l=>⟨0,Nat.sub 2144 (V l),l⟩)
abbrev U0:List (ℕ×ℕ):=[(178923,7)]
abbrev cO:List E:=X 721599211 34947 U0 F
abbrev gE (k:ℕ) (s:J):Bool:=!Y 721599211 34947 721564264 0x7fffffffffffff 32 k s.ls s.pz s.ws
abbrev kP:List J:=((a4 721599211 [] cO).filter (a2 0x7fffffffffffff 32 31 6)).map (fun l=>⟨0,Nat.sub 31 (V l),l⟩)
abbrev U1:List (ℕ×ℕ):=[(11451115,8),(596523235,7),(2928651,6),(11184768,6),(596379875,6),(721599211,7)]
abbrev cP:List E:=X 732871403 559235 U1 F
abbrev gF (k:ℕ) (s:J):Bool:=!Y 732871403 559235 732312168 0xfffffffffffffffffffff 34905131040 k s.ls s.pz s.ws
abbrev kQ:List J:=((a4 732871403 [] cP).filter (a2 0xfffffffffffffffffffff 34905131040 36012959840 8)).map (fun l=>⟨0,Nat.sub 36012959840 (V l),l⟩)
abbrev U2:List (ℕ×ℕ):=[(587204835,5)]
abbrev cQ:List E:=X 855641331 268438675 U2 F
abbrev gG (k:ℕ) (s:J):Bool:=!Y 855641331 268438675 587202656 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev kR:List J:=((a4 855641331 [] cQ).filter (a2 0x7ffffffff 32 32 5)).map (fun l=>⟨0,Nat.sub 32 (V l),l⟩)
abbrev U3:List (ℕ×ℕ):=[(596379875,7),(855641331,6)]
abbrev cR:List E:=X 869010675 273157267 U3 (B 4079)
abbrev gH (k:ℕ) (s:J):Bool:=!Y 869010675 273157267 595853408 0x7fffffffffffffff 2080 k s.ls s.pz s.ws
abbrev kS:List J:=((a4 869010675 [] cR).filter (a2 0x7fffffffffffffff 2080 2144 7)).map (fun l=>⟨0,Nat.sub 2144 (V l),l⟩)
abbrev U4:List (ℕ×ℕ):=[(13048945,6),(855641331,6),(9320675,6)]
abbrev cS:List E:=X 869219571 273157267 U4 F
abbrev gI (k:ℕ) (s:J):Bool:=!Y 869219571 273157267 596062304 0x7ffffffffffffffffffffffff 133152 k s.ls s.pz s.ws
abbrev kT:List J:=((a4 869219571 [] cS).filter (a2 0x7ffffffffffffffffffffffff 133152 137313 7)).map (fun l=>⟨0,Nat.sub 137313 (V l),l⟩)
abbrev U5:List (ℕ×ℕ):=[(120669,7),(45771,6),(108160,4),(106522,4),(87381,5)]
abbrev cT:List E:=X 128991 34195 U5 F
abbrev gJ (k:ℕ) (s:J):Bool:=!Y 128991 34195 94796 0xffffffffffffff 545392672 k s.ls s.pz s.ws
abbrev kU:List J:=((a4 128991 [] cT).filter (a2 0xffffffffffffff 545392672 579745888 7)).map (fun l=>⟨0,Nat.sub 579745888 (V l),l⟩)
abbrev U6:List (ℕ×ℕ):=[(245499,8),(14913024,6),(2928651,6),(13048945,6)]
abbrev cU:List E:=X 15711995 4754579 U6 F
abbrev gK (k:ℕ) (s:J):Bool:=!Y 15711995 4754579 10957416 0x7ffffffffffffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev kV:List J:=((a4 15711995 [] cU).filter (a2 0x7ffffffffffffffffffffffff 8521760 9054368 8)).map (fun l=>⟨0,Nat.sub 9054368 (V l),l⟩)
abbrev N9:List (ℕ×ℕ):=[(460175067,9)]
abbrev Qr:List E:=X 1005567739 273190035 N9 (B 1519)
abbrev Rj (k:ℕ) (s:J):Bool:=!Y 1005567739 273190035 732377704 0x3fffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Te:List J:=((a4 1005567739 [] Qr).filter (fun l=>c2 1005567739 [] l&&a2 0x3fffffffffffffffffffffffffffffffffffff 32 33 10 l)).map (fun l=>⟨0,Nat.sub 33 (V l),l⟩)
abbrev O0:List (ℕ×ℕ):=[(419532825,7)]
abbrev Qs:List E:=X 1005567739 273190035 O0 (B 3567)
abbrev Rk (k:ℕ) (s:J):Bool:=!Y 1005567739 273190035 732377704 0x3fffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Tf:List J:=((a4 1005567739 [34905131040] Qs).filter (fun l=>c2 1005567739 [34905131040] l&&a2 0x3fffffffffffffffffffffffffffffffffffff 32 35 10 l)).map (fun l=>⟨0,Nat.sub 35 (V l),l⟩)
abbrev O1:List (ℕ×ℕ):=[(956538489,9)]
abbrev Qt:List E:=X 1005567739 273190035 O1 (B 3055)
abbrev Rl (k:ℕ) (s:J):Bool:=!Y 1005567739 273190035 732377704 0x3fffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Tg:List J:=((a4 1005567739 [8726282760] Qt).filter (fun l=>c2 1005567739 [8726282760] l&&a2 0x3fffffffffffffffffffffffffffffffffffff 32 33 10 l)).map (fun l=>⟨0,Nat.sub 33 (V l),l⟩)
abbrev O2:List (ℕ×ℕ):=[(1005567680,9),(1005563963,9),(732871403,9),(869010675,8),(419532825,6),(436315776,6),(939757056,6)]
def N3:List E:=[Lx,Ly,Lz,Ma,Mb,Mc,Md,Me,Mf]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fn:X 1005567739 273190035 O2 (B 4079)=N3:=by decide +kernel
abbrev Rm (k:ℕ) (s:J):Bool:=!Y 1005567739 273190035 732377704 0x3fffffffffffffffffffffffffffffffffffff 2233928386592 k s.ls s.pz s.ws
abbrev Th:List J:=((a4 1005567739 [17452565520,8726282760] N3).filter (fun l=>c2 1005567739 [17452565520,8726282760] l&&a2 0x3fffffffffffffffffffffffffffffffffffff 2233928386592 2513168898145 10 l)).map (fun l=>⟨0,Nat.sub 2513168898145 (V l),l⟩)
abbrev O3:List (ℕ×ℕ):=[(11451115,9)]
abbrev Qu:List E:=X 1005567739 273190035 O3 (B 3967)
abbrev Rn (k:ℕ) (s:J):Bool:=!Y 1005567739 273190035 732377704 0x3fffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Ti:List J:=((a4 1005567739 [1056964608] Qu).filter (fun l=>c2 1005567739 [1056964608] l&&a2 0x3fffffffffffffffffffffffffffffffffffff 32 33 10 l)).map (fun l=>⟨0,Nat.sub 33 (V l),l⟩)
abbrev O4:List (ℕ×ℕ):=[(15179385,9)]
abbrev Qv:List E:=X 1005567739 273190035 O4 (B 4094)
abbrev Ro (k:ℕ) (s:J):Bool:=!Y 1005567739 273190035 732377704 0x3fffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Tj:List J:=((a4 1005567739 [2181570690,1056964608] Qv).filter (fun l=>c2 1005567739 [2181570690,1056964608] l&&a2 0x3fffffffffffffffffffffffffffffffffffff 32 33 10 l)).map (fun l=>⟨0,Nat.sub 33 (V l),l⟩)
abbrev O5:List (ℕ×ℕ):=[(1005567680,9),(14913024,6),(237177,7),(11451115,8),(1005563963,9),(6656025,6),(869219571,8),(15711995,9),(145635,5),(443129856,6),(453097179,8),(939757056,6)]
def N4:List E:=[Mg,Mh,Mi,Mj,Mk,Ml,Mm,Mn,Mo,Mp]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fo:X 1005567739 273190035 O5 F=N4:=by decide +kernel
abbrev z8 (k:ℕ) (s:J):Bool:=!Y 1005567739 273190035 732377704 0x3fffffffffffffffffffffffffffffffffffff 2398662340505216616480 k s.ls s.pz s.ws
abbrev z9:List J:=((a4 1005567739 [63,2181570690,1056964608] N4).filter (fun l=>c2 1005567739 [63,2181570690,1056964608] l&&a2 0x3fffffffffffffffffffffffffffffffffffff 2398662340505216616480 2696189558202502363425 10 l)).map (fun l=>⟨0,Nat.sub 2696189558202502363425 (V l),l⟩)
abbrev U7:List (ℕ×ℕ):=[(119275527,6)]
def S9:List E:=[Mq,Mr,Ms,Mt,Mu,Mv]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pg:X 391999511 340262931 U7 (B 4023)=S9:=by decide +kernel
abbrev gL (k:ℕ) (s:J):Bool:=!Y 391999511 340262931 51736580 0x7fffffffffffffff 32 k s.ls s.pz s.ws
abbrev kW:List J:=(S9.sublists.filter (a2 0x7fffffffffffffff 32 34 8)).map (fun l=>⟨0,Nat.sub 34 (V l),l⟩)
abbrev U8:List (ℕ×ℕ):=[(83886405,4)]
abbrev cV:List E:=X 352322901 335545617 U8 F
abbrev gM (k:ℕ) (s:J):Bool:=!Y 352322901 335545617 16777284 0x3ffff 32 k s.ls s.pz s.ws
abbrev kX:List J:=((a4 352322901 [] cV).filter (a2 0x3ffff 32 32 4)).map (fun l=>⟨0,Nat.sub 32 (V l),l⟩)
abbrev U9:List (ℕ×ℕ):=[(117440967,6),(352322901,5)]
abbrev cW:List E:=X 385877463 335545747 U9 F
abbrev gN (k:ℕ) (s:J):Bool:=!Y 385877463 335545747 50331716 0xffffffff 2080 k s.ls s.pz s.ws
abbrev kY:List J:=((a4 385877463 [] cW).filter (a2 0xffffffff 2080 2144 6)).map (fun l=>⟨0,Nat.sub 2144 (V l),l⟩)
abbrev V0:List (ℕ×ℕ):=[(23991420310,7),(58888028214,7),(56706993460,6)]
abbrev cX:List E:=X 58888031670 4630515090 V0 F
abbrev gO (k:ℕ) (s:J):Bool:=!Y 58888031670 4630515090 54257516580 0x7fffffffffffffff 133152 k s.ls s.pz s.ws
abbrev kZ:List J:=((a4 58888031670 [] cX).filter (a2 0x7fffffffffffffff 133152 137248 7)).map (fun l=>⟨0,Nat.sub 137248 (V l),l⟩)
abbrev V1:List (ℕ×ℕ):=[(23997186048,6),(23991418902,6),(374865942,5),(21480079380,4),(6444023814,4)]
abbrev cY:List E:=X 23997186070 4635230226 V1 F
abbrev gP (k:ℕ) (s:J):Bool:=!Y 23997186070 4635230226 19361955844 0x7ffffffff 545392672 k s.ls s.pz s.ws
abbrev lA:List J:=((a4 23997186070 [] cY).filter (a2 0x7ffffffff 545392672 579475488 6)).map (fun l=>⟨0,Nat.sub 579475488 (V l),l⟩)
abbrev V2:List (ℕ×ℕ):=[(23997186070,7),(32723435520,7),(32715571230,7)]
abbrev cZ:List E:=X 32723435550 4635230226 V2 F
abbrev gQ (k:ℕ) (s:J):Bool:=!Y 32723435550 4635230226 28088205324 0x7fffffffffffffff 133152 k s.ls s.pz s.ws
abbrev lB:List J:=(cZ.sublists.filter (a2 0x7fffffffffffffff 133152 133152 7)).map (fun l=>⟨0,Nat.sub 133152 (V l),l⟩)
abbrev V3:List (ℕ×ℕ):=[(238608384,6)]
abbrev dA:List E:=X 1056694272 340295680 V3 (B 2039)
abbrev gR (k:ℕ) (s:J):Bool:=!Y 1056694272 340295680 716398592 0x3ffffffffffff 32 k s.ls s.pz s.ws
abbrev lC:List J:=(dA.sublists.filter (a2 0x3ffffffffffff 32 34 8)).map (fun l=>⟨0,Nat.sub 34 (V l),l⟩)
abbrev V4:List (ℕ×ℕ):=[(117440519,4)]
abbrev dB:List E:=X 117440967 67109251 V4 (B 4094)
abbrev gS (k:ℕ) (s:J):Bool:=!Y 117440967 67109251 50331716 0xfffff 32 k s.ls s.pz s.ws
abbrev lD:List J:=((a4 117440967 [] dB).filter (a2 0xfffff 32 34 6)).map (fun l=>⟨0,Nat.sub 34 (V l),l⟩)
abbrev V5:List (ℕ×ℕ):=[(117440967,7)]
abbrev dC:List E:=X 251659215 67109251 V5 (B 4094)
abbrev gT (k:ℕ) (s:J):Bool:=!Y 251659215 67109251 184549964 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev lE:List J:=((a4 251659215 [] dC).filter (a2 0x7ffffffff 32 32 7)).map (fun l=>⟨0,Nat.sub 32 (V l),l⟩)
abbrev V6:List (ℕ×ℕ):=[(587204835,6)]
abbrev dD:List E:=X 721423083 2179 V6 (B 4094)
abbrev gU (k:ℕ) (s:J):Bool:=!Y 721423083 2179 721420904 0xffffffff 32 k s.ls s.pz s.ws
abbrev lF:List J:=((a4 721423083 [] dD).filter (a2 0xffffffff 32 32 6)).map (fun l=>⟨0,Nat.sub 32 (V l),l⟩)
abbrev V7:List (ℕ×ℕ):=[(1056694272,9),(58902183936,8),(64440483840,7),(49404370944,7),(988520448,7),(920346624,7)]
def T0:List E:=[Mw,Mx,My,Mz,Na,Nb,Nc]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ph:X 67628687360 4635262976 V7 (B 2039)=T0:=by decide +kernel
abbrev gV (k:ℕ) (s:J):Bool:=!Y 67628687360 4635262976 62993424384 0xfffffffffffffffffffff 34905131040 k s.ls s.pz s.ws
abbrev lG:List J:=((a4 67628687360 [] T0).filter (a2 0xfffffffffffffffffffff 34905131040 38177487009 10)).map (fun l=>⟨0,Nat.sub 38177487009 (V l),l⟩)
abbrev V8:List (ℕ×ℕ):=[(21810380820,4)]
abbrev dE:List E:=X 56706993460 4630514960 V8 (B 4093)
abbrev gW (k:ℕ) (s:J):Bool:=!Y 56706993460 4630514960 52076478500 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev lH:List J:=((a4 56706993460 [] dE).filter (a2 0x7ffffffff 32 34 6)).map (fun l=>⟨0,Nat.sub 34 (V l),l⟩)
abbrev V9:List (ℕ×ℕ):=[(55834791220,7),(56706993460,7)]
def T1:List E:=[Nd,Nf,Ng,Nh,Ni,Nj,Nk]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pi:X 56707206452 4630514960 V9 (B 4093)=T1:=by decide +kernel
abbrev gX (k:ℕ) (s:J):Bool:=!Y 56707206452 4630514960 52076691492 0xffffffffffffff 2080 k s.ls s.pz s.ws
abbrev lI:List J:=((a4 56707206452 [] T1).filter (a2 0xffffffffffffff 2080 2145 8)).map (fun l=>⟨0,Nat.sub 2145 (V l),l⟩)
abbrev W0:List (ℕ×ℕ):=[(1835463,6),(664537536,6),(620759397,6),(587204835,6),(9177315,6)]
abbrev dF:List E:=X 664537575 67635587 W0 (B 4093)
abbrev gY (k:ℕ) (s:J):Bool:=!Y 664537575 67635587 596901988 0x7fffffffffffffff 545392672 k s.ls s.pz s.ws
abbrev lJ:List J:=((a4 664537575 [] dF).filter (a2 0x7fffffffffffffff 545392672 579479714 8)).map (fun l=>⟨0,Nat.sub 579479714 (V l),l⟩)
abbrev W1:List (ℕ×ℕ):=[(2275,4)]
abbrev dG:List E:=X 855641331 268438675 W1 (B 3055)
abbrev gZ (k:ℕ) (s:J):Bool:=!Y 855641331 268438675 587202656 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev lK:List J:=((a4 855641331 [] dG).filter (a2 0x7ffffffff 32 35 7)).map (fun l=>⟨0,Nat.sub 35 (V l),l⟩)
abbrev W2:List (ℕ×ℕ):=[(55834578228,6)]
abbrev dH:List E:=X 56706993460 4630514960 W2 (B 3069)
abbrev hB (k:ℕ) (s:J):Bool:=!Y 56706993460 4630514960 52076478500 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev lL:List J:=((a4 56706993460 [] dH).filter (a2 0x7ffffffff 32 33 7)).map (fun l=>⟨0,Nat.sub 33 (V l),l⟩)
abbrev O6:List (ℕ×ℕ):=[(56706993460,8)]
abbrev Qw:List E:=X 58888031670 4630515090 O6 (B 2045)
abbrev Rp (k:ℕ) (s:J):Bool:=!Y 58888031670 4630515090 54257516580 0x7fffffffffffffff 32 k s.ls s.pz s.ws
abbrev Tk:List J:=((a4 58888031670 [] Qw).filter (fun l=>c2 58888031670 [] l&&a2 0x7fffffffffffffff 32 32 8 l)).map (fun l=>⟨0,Nat.sub 32 (V l),l⟩)
abbrev O7:List (ℕ×ℕ):=[(56706993460,8)]
abbrev Qx:List E:=X 58888031670 4630515090 O7 (B 3069)
abbrev Rq (k:ℕ) (s:J):Bool:=!Y 58888031670 4630515090 54257516580 0x7fffffffffffffff 32 k s.ls s.pz s.ws
abbrev Tl:List J:=((a4 58888031670 [34905131040] Qx).filter (fun l=>c2 58888031670 [34905131040] l&&a2 0x7fffffffffffffff 32 32 8 l)).map (fun l=>⟨0,Nat.sub 32 (V l),l⟩)
abbrev O8:List (ℕ×ℕ):=[(23991420310,7),(56706993460,7),(23622321558,5)]
def N5:List E:=[Nl,Nm,Nn,No,Np,Nq,Nr]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fp:X 58888031670 4630515090 O8 (B 4093)=N5:=by decide +kernel
abbrev Rr (k:ℕ) (s:J):Bool:=!Y 58888031670 4630515090 54257516580 0x7fffffffffffffff 133152 k s.ls s.pz s.ws
abbrev Tm:List J:=((a4 58888031670 [17452565520,34905131040] N5).filter (fun l=>c2 58888031670 [17452565520,34905131040] l&&a2 0x7fffffffffffffff 133152 145505 8 l)).map (fun l=>⟨0,Nat.sub 145505 (V l),l⟩)
abbrev W3:List (ℕ×ℕ):=[(620759397,6)]
abbrev dI:List E:=X 889195893 335547665 W3 F
abbrev hC (k:ℕ) (s:J):Bool:=!Y 889195893 335547665 553648228 0x7ffffffff 32 k s.ls s.pz s.ws
abbrev lM:List J:=((a4 889195893 [] dI).filter (a2 0x7ffffffff 32 32 6)).map (fun l=>⟨0,Nat.sub 32 (V l),l⟩)
abbrev W4:List (ℕ×ℕ):=[(889195893,7),(352407573,5),(620910949,6),(203889,5)]
abbrev dJ:List E:=X 889412981 335547665 W4 F
abbrev hE (k:ℕ) (s:J):Bool:=!Y 889412981 335547665 553865316 0x7fffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev lN:List J:=((a4 889412981 [] dJ).filter (a2 0x7fffffffffffffff 8521760 9050272 7)).map (fun l=>⟨0,Nat.sub 9050272 (V l),l⟩)
abbrev W5:List (ℕ×ℕ):=[(174762,6)]
abbrev dK:List E:=X 704817834 34946 W5 (B 4094)
abbrev hG (k:ℕ) (s:J):Bool:=!Y 704817834 34946 704782888 0xffffffff 32 k s.ls s.pz s.ws
abbrev lO:List J:=((a4 704817834 [] dK).filter (a2 0xffffffff 32 32 6)).map (fun l=>⟨0,Nat.sub 32 (V l),l⟩)
abbrev W6:List (ℕ×ℕ):=[(116508,6)]
abbrev dL:List E:=X 469878556 335578384 W6 (B 4094)
abbrev hH (k:ℕ) (s:J):Bool:=!Y 469878556 335578384 134300172 0xfffffffff 32 k s.ls s.pz s.ws
abbrev lP:List J:=((a4 469878556 [] dL).filter (a2 0xfffffffff 32 32 6)).map (fun l=>⟨0,Nat.sub 32 (V l),l⟩)
abbrev W7:List (ℕ×ℕ):=[(889412981,8),(956538432,7),(754977645,7),(1006882560,7),(233016,6),(170601,6)]
abbrev dM:List E:=X 1023663997 335580433 W7 (B 2047)
abbrev hI (k:ℕ) (s:J):Bool:=!Y 1023663997 335580433 688083564 0xffffffffffffffffffffffff 34905131040 k s.ls s.pz s.ws
abbrev lQ:List J:=((a4 1023663997 [] dM).filter (a2 0xffffffffffffffffffffffff 34905131040 38177220769 9)).map (fun l=>⟨0,Nat.sub 38177220769 (V l),l⟩)
abbrev W8:List (ℕ×ℕ):=[(238608384,6),(2928651,6),(119275527,6),(2662410,4),(102236166,4)]
abbrev dN:List E:=X 255651855 67665923 W8 (B 3959)
abbrev hJ (k:ℕ) (s:J):Bool:=!Y 255651855 67665923 187985932 0x7fffffffffffff 545392672 k s.ls s.pz s.ws
abbrev lR:List J:=((a4 255651855 [] dN).filter (a2 0x7fffffffffffff 545392672 613558434 8)).map (fun l=>⟨0,Nat.sub 613558434 (V l),l⟩)
abbrev W9:List (ℕ×ℕ):=[]
abbrev dO:List E:=X 30064885788 4295000080 W9 (B 3039)
abbrev hO (k:ℕ) (s:J):Bool:=!Y 30064885788 4295000080 25769885708 0x3ffff 0 k s.ls s.pz s.ws
abbrev lS:List J:=((a4 30064885788 [] dO).filter (a2 0x3ffff 0 0 6)).map (fun l=>⟨0,Nat.sub 0 (V l),l⟩)
abbrev X0:List (ℕ×ℕ):=[(620759397,6),(117440967,6)]
abbrev dP:List E:=X 654313959 67111299 X0 F
abbrev hQ (k:ℕ) (s:J):Bool:=!Y 654313959 67111299 587202660 0xfffffffff 2080 k s.ls s.pz s.ws
abbrev lT:List J:=((a4 654313959 [] dP).filter (a2 0xfffffffff 2080 2080 6)).map (fun l=>⟨0,Nat.sub 2080 (V l),l⟩)
abbrev O9:List (ℕ×ℕ):=[(255651855,9)]
abbrev Qy:List E:=X 801045487 67668355 O9 (B 3895)
abbrev Rs (k:ℕ) (s:J):Bool:=!Y 801045487 67668355 733377132 0xffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Tn:List J:=((a4 801045487 [] Qy).filter (fun l=>c2 801045487 [] l&&a2 0xffffffffffffffffffffffffffffffffff 32 33 10 l)).map (fun l=>⟨0,Nat.sub 33 (V l),l⟩)
abbrev P0:List (ℕ×ℕ):=[(755161965,10)]
abbrev Qz:List E:=X 801045487 67668355 P0 (B 4023)
abbrev Rt (k:ℕ) (s:J):Bool:=!Y 801045487 67668355 733377132 0xffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev To:List J:=((a4 801045487 [2181570690] Qz).filter (fun l=>c2 801045487 [2181570690] l&&a2 0xffffffffffffffffffffffffffffffffff 32 32 10 l)).map (fun l=>⟨0,Nat.sub 32 (V l),l⟩)
abbrev P1:List (ℕ×ℕ):=[(238608384,7)]
abbrev Ra:List E:=X 801045487 67668355 P1 (B 3575)
abbrev Ru (k:ℕ) (s:J):Bool:=!Y 801045487 67668355 733377132 0xffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Tp:List J:=((a4 801045487 [1090785345] Ra).filter (fun l=>c2 801045487 [1090785345] l&&a2 0xffffffffffffffffffffffffffffffffff 32 35 10 l)).map (fun l=>⟨0,Nat.sub 35 (V l),l⟩)
abbrev P2:List (ℕ×ℕ):=[(783998976,7),(3994575,8),(119275975,7),(11184768,6),(255651840,7)]
def N6:List E:=[Ns,Nt,Nu,Nv,Nw,Nx,Ny,Nz,Oa]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fq:X 801045487 67668355 P2 (B 4087)=N6:=by decide +kernel
abbrev Rv (k:ℕ) (s:J):Bool:=!Y 801045487 67668355 733377132 0xffffffffffffffffffffffffffffffffff 545392672 k s.ls s.pz s.ws
abbrev Tq:List J:=((a4 801045487 [8726282760,1090785345] N6).filter (fun l=>c2 801045487 [8726282760,1090785345] l&&a2 0xffffffffffffffffffffffffffffffffff 545392672 596785315 10 l)).map (fun l=>⟨0,Nat.sub 596785315 (V l),l⟩)
abbrev X1:List (ℕ×ℕ):=[(119275527,6),(7518027783,6),(5452595205,4),(6544687104,4),(6543114246,4)]
abbrev dQ:List E:=X 7635468295 4362600451 X1 F
abbrev hU (k:ℕ) (s:J):Bool:=!Y 7635468295 4362600451 3272867844 0x7ffffffff 545392672 k s.ls s.pz s.ws
abbrev lU:List J:=((a4 7635468295 [] dQ).filter (a2 0x7ffffffff 545392672 579479584 6)).map (fun l=>⟨0,Nat.sub 579479584 (V l),l⟩)
abbrev X2:List (ℕ×ℕ):=[(23997186070,7),(391905303,7),(7635468295,7),(25087967232,7),(23991418902,6),(22554083349,6),(22900899861,6),(119275527,6),(7518027783,6),(374865942,5),(6444023814,4),(117440519,4)]
def T2:List E:=[Ob,Oc,Od,Oe,Of,Ft,Fu,Fv]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pj:X 25087967255 4635230227 X2 F=T2:=by decide +kernel
abbrev hV (k:ℕ) (s:J):Bool:=!Y 25087967255 4635230227 20452737028 0xffffffffffffffff 2398662340505216616480 k s.ls s.pz s.ws
abbrev lV:List J:=((a4 25087967255 [] T2).filter (a2 0xffffffffffffffff 2398662340505216616480 2698476546784191977569 8)).map (fun l=>⟨0,Nat.sub 2698476546784191977569 (V l),l⟩)
abbrev X3:List (ℕ×ℕ):=[(385877463,7),(117469639,7),(87381,5),(369188886,5)]
abbrev dR:List E:=X 385971671 335545747 X3 F
abbrev hW (k:ℕ) (s:J):Bool:=!Y 385971671 335545747 50425924 0xffffffffffffffff 8521760 k s.ls s.pz s.ws
abbrev lW:List J:=((a4 385971671 [] dR).filter (a2 0xffffffffffffffff 8521760 9054240 7)).map (fun l=>⟨0,Nat.sub 9054240 (V l),l⟩)
abbrev X4:List (ℕ×ℕ):=[(25087967255,9),(25087968704,8),(385877463,7),(23991420310,7),(22548579669,6),(7516193223,6),(23622321558,5),(352322901,5)]
def T3:List E:=[Fw,Fx,Fy,Fz,Ga,Gb,Gc,Gd,Ge]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pk:X 25087968727 4635231635 X4 F=T3:=by decide +kernel
abbrev hX (k:ℕ) (s:J):Bool:=!Y 25087968727 4635231635 20452737092 0x7ffffffffffffffffffffffff 142971416741920 k s.ls s.pz s.ws
abbrev lX:List J:=((a4 25087968727 [] T3).filter (a2 0x7ffffffffffffffffffffffff 142971416741920 160841752782944 9)).map (fun l=>⟨0,Nat.sub 160841752782944 (V l),l⟩)
abbrev X5:List (ℕ×ℕ):=[(889195893,7),(117440967,6)]
abbrev dS:List E:=X 922750455 335547795 X5 F
abbrev hY (k:ℕ) (s:J):Bool:=!Y 922750455 335547795 587202660 0x3fffffffffffff 2080 k s.ls s.pz s.ws
abbrev lY:List J:=((a4 922750455 [] dS).filter (a2 0x3fffffffffffff 2080 2144 7)).map (fun l=>⟨0,Nat.sub 2144 (V l),l⟩)
abbrev P3:List (ℕ×ℕ):=[(664537575,9),(25087967255,9)]
abbrev Rb:List E:=X 59992968695 4635233683 P3 (B 4079)
abbrev Rw (k:ℕ) (s:J):Bool:=!Y 59992968695 4635233683 55357735012 0xfffffffffffffffffffffffffffffffffffffff 2080 k s.ls s.pz s.ws
abbrev Tr:List J:=((a4 59992968695 [] Rb).filter (fun l=>c2 59992968695 [] l&&a2 0xfffffffffffffffffffffffffffffffffffffff 2080 2145 10 l)).map (fun l=>⟨0,Nat.sub 2145 (V l),l⟩)
abbrev P4:List (ℕ×ℕ):=[(25087967255,9),(654313959,8)]
abbrev Rc:List E:=X 59992968695 4635233683 P4 (B 4031)
abbrev Rx (k:ℕ) (s:J):Bool:=!Y 59992968695 4635233683 55357735012 0xfffffffffffffffffffffffffffffffffffffff 2080 k s.ls s.pz s.ws
abbrev Ts:List J:=((a4 59992968695 [1056964608] Rc).filter (fun l=>c2 59992968695 [1056964608] l&&a2 0xfffffffffffffffffffffffffffffffffffffff 2080 2209 10 l)).map (fun l=>⟨0,Nat.sub 2209 (V l),l⟩)
abbrev P5:List (ℕ×ℕ):=[(58902183936,8)]
abbrev Rd:List E:=X 59992968695 4635233683 P5 (B 4087)
abbrev Ry (k:ℕ) (s:J):Bool:=!Y 59992968695 4635233683 55357735012 0xfffffffffffffffffffffffffffffffffffffff 32 k s.ls s.pz s.ws
abbrev Tt:List J:=((a4 59992968695 [1090785345,1056964608] Rd).filter (fun l=>c2 59992968695 [1090785345,1056964608] l&&a2 0xfffffffffffffffffffffffffffffffffffffff 32 34 10 l)).map (fun l=>⟨0,Nat.sub 34 (V l),l⟩)
abbrev P6:List (ℕ×ℕ):=[(25087968727,10),(58888031670,8),(56908320117,7),(41875933671,7),(922750455,8),(58902187392,8),(57797509173,7)]
def N7:List E:=[M2,Gf,Gg,Gh,Gi,Gj,Gk,Gl,K9,Gm]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fr:X 59992968695 4635233683 P6 F=N7:=by decide +kernel
abbrev Rz (k:ℕ) (s:J):Bool:=!Y 59992968695 4635233683 55357735012 0xfffffffffffffffffffffffffffffffffffffff 2233928386592 k s.ls s.pz s.ws
abbrev Tu:List J:=((a4 59992968695 [16515072,1090785345,1056964608] N7).filter (fun l=>c2 59992968695 [16515072,1090785345,1056964608] l&&a2 0xfffffffffffffffffffffffffffffffffffffff 2233928386592 2442268653728 10 l)).map (fun l=>⟨0,Nat.sub 2442268653728 (V l),l⟩)
abbrev X6:List (ℕ×ℕ):=[(455,4)]
abbrev dT:List E:=X 117440967 67109251 X6 (B 3965)
abbrev hZ (k:ℕ) (s:J):Bool:=!Y 117440967 67109251 50331716 0xfffff 32 k s.ls s.pz s.ws
abbrev lZ:List J:=((a4 117440967 [] dT).filter (a2 0xfffff 32 34 6)).map (fun l=>⟨0,Nat.sub 34 (V l),l⟩)
abbrev X7:List (ℕ×ℕ):=[]
abbrev dU:List E:=X 637689894 67108866 X7 (B 3966)
abbrev iA (k:ℕ) (s:J):Bool:=!Y 637689894 67108866 570581028 0x3fff 0 k s.ls s.pz s.ws
abbrev mA:List J:=((a4 637689894 [] dU).filter (a2 0x3fff 0 0 5)).map (fun l=>⟨0,Nat.sub 0 (V l),l⟩)
abbrev X8:List (ℕ×ℕ):=[(234939278,8),(62415,8),(117440967,7),(45771,6),(184595136,6),(29127,6),(58254,6),(234881934,6),(234939264,6)]
abbrev dV:List E:=X 251720655 67142019 X8 (B 3965)
abbrev iB (k:ℕ) (s:J):Bool:=!Y 251720655 67142019 184578636 0xfffffffffffffff 9150170671482912 k s.ls s.pz s.ws
abbrev mB:List J:=((a4 251720655 [] dV).filter (a2 0xfffffffffffffff 9150170671482912 10007999171930209 9)).map (fun l=>⟨0,Nat.sub 10007999171930209 (V l),l⟩)
abbrev X9:List (ℕ×ℕ):=[(889195893,7),(956305017,7),(352322901,5)]
def T4:List E:=[Gn,Go,Gp,Gq,Gr,Gs,Gt]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pl:X 1023414141 335547665 X9 (B 3071)=T4:=by decide +kernel
abbrev iC (k:ℕ) (s:J):Bool:=!Y 1023414141 335547665 687866476 0xffffffffffffff 133152 k s.ls s.pz s.ws
abbrev mC:List J:=((a4 1023414141 [] T4).filter (a2 0xffffffffffffff 133152 145505 8)).map (fun l=>⟨0,Nat.sub 145505 (V l),l⟩)
abbrev Y0:List (ℕ×ℕ):=[(117440967,7),(587204835,6),(117440519,4)]
def T5:List E:=[Gu,Gv,Gw,Gx,Gy]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pm:X 654313959 67111299 Y0 (B 3966)=T5:=by decide +kernel
abbrev iD (k:ℕ) (s:J):Bool:=!Y 654313959 67111299 587202660 0xfffffffff 133152 k s.ls s.pz s.ws
abbrev mD:List J:=(T5.sublists.filter (a2 0xfffffffff 133152 149665 8)).map (fun l=>⟨0,Nat.sub 149665 (V l),l⟩)
abbrev Y1:List (ℕ×ℕ):=[(58254,7),(45771,7),(54093,6),(45067,4)]
def T6:List E:=[K4,Gz,K5,K6,Ha,Hb]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pn:X 62415 33155 Y1 (B 4091)=T6:=by decide +kernel
abbrev iE (k:ℕ) (s:J):Bool:=!Y 62415 33155 29260 0x7ffffffff 8521760 k s.ls s.pz s.ws
abbrev mE:List J:=((a4 62415 [] T6).filter (a2 0x7ffffffff 8521760 9578593 8)).map (fun l=>⟨0,Nat.sub 9578593 (V l),l⟩)
abbrev Y2:List (ℕ×ℕ):=[(58254,7),(45771,7),(54093,6)]
def T7:List E:=[K4,Hc,Hd,K5,K6,He]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Po:X 62415 33155 Y2 (B 3583)=T7:=by decide +kernel
abbrev iF (k:ℕ) (s:J):Bool:=!Y 62415 33155 29260 0x7ffffffff 133152 k s.ls s.pz s.ws
abbrev mF:List J:=((a4 62415 [] T7).filter (a2 0x7ffffffff 133152 141409 8)).map (fun l=>⟨0,Nat.sub 141409 (V l),l⟩)
abbrev Y3:List (ℕ×ℕ):=[(102236544,4)]
abbrev dW:List E:=X 647498112 67635584 Y3 (B 3959)
abbrev iG (k:ℕ) (s:J):Bool:=!Y 647498112 67635584 579862528 0xfffff 32 k s.ls s.pz s.ws
abbrev mG:List J:=(dW.sublists.filter (a2 0xfffff 32 33 5)).map (fun l=>⟨0,Nat.sub 33 (V l),l⟩)
abbrev Y4:List (ℕ×ℕ):=[(647498112,6),(119275968,6)]
abbrev dX:List E:=X 664537536 67635584 Y4 (B 3959)
abbrev iH (k:ℕ) (s:J):Bool:=!Y 664537536 67635584 596901952 0x7ffffffff 2080 k s.ls s.pz s.ws
abbrev mH:List J:=(dX.sublists.filter (a2 0x7ffffffff 2080 2145 7)).map (fun l=>⟨0,Nat.sub 2145 (V l),l⟩)
abbrev Y5:List (ℕ×ℕ):=[(6544687104,4)]
abbrev dY:List E:=X 7635468288 4362600448 Y5 (B 3959)
abbrev iI (k:ℕ) (s:J):Bool:=!Y 7635468288 4362600448 3272867840 0x3ffff 32 k s.ls s.pz s.ws
abbrev mI:List J:=(dY.sublists.filter (a2 0x3ffff 32 33 5)).map (fun l=>⟨0,Nat.sub 33 (V l),l⟩)
abbrev Y6:List (ℕ×ℕ):=[(374865920,4)]
abbrev dZ:List E:=X 374867328 340264320 Y6 (B 3959)
abbrev iJ (k:ℕ) (s:J):Bool:=!Y 374867328 340264320 34603008 0x3fff 32 k s.ls s.pz s.ws
abbrev mJ:List J:=(dZ.sublists.filter (a2 0x3fff 32 33 5)).map (fun l=>⟨0,Nat.sub 33 (V l),l⟩)
abbrev Y7:List (ℕ×ℕ):=[(41886157248,8),(664537536,8),(23997186048,7),(7518028224,6),(119275968,6),(7635468288,6),(647498112,6),(374867328,6),(40812153216,6)]
def T8:List E:=[Hf,Hg,Hh,Hi,Hj,Hk,Hl]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pp:X 59992968640 4635233664 Y7 (B 3959)=T8:=by decide +kernel
abbrev iK (k:ℕ) (s:J):Bool:=!Y 59992968640 4635233664 55357734976 0x7ffffffffffffffffffffffff 9150170671482912 k s.ls s.pz s.ws
abbrev mK:List J:=(T8.sublists.filter (a2 0x7ffffffffffffffffffffffff 9150170671482912 10293942005414050 10)).map (fun l=>⟨0,Nat.sub 10293942005414050 (V l),l⟩)
abbrev Y8:List (ℕ×ℕ):=[(183040,4),(2405,4)]
abbrev eA:List E:=X 187245 35073 Y8 F
abbrev iL (k:ℕ) (s:J):Bool:=!Y 187245 35073 152172 0xffffffff 2080 k s.ls s.pz s.ws
abbrev mL:List J:=((a4 187245 [] eA).filter (a2 0xffffffff 2080 2145 5)).map (fun l=>⟨0,Nat.sub 2145 (V l),l⟩)
abbrev P7:List (ℕ×ℕ):=[(218157069,7)]
abbrev Re:List E:=X 251720655 67142019 P7 (B 4015)
abbrev Sa (k:ℕ) (s:J):Bool:=!Y 251720655 67142019 184578636 0xfffffffffffffff 32 k s.ls s.pz s.ws
abbrev Tv:List J:=((a4 251720655 [] Re).filter (fun l=>c2 251720655 [] l&&a2 0xfffffffffffffff 32 33 8 l)).map (fun l=>⟨0,Nat.sub 33 (V l),l⟩)
abbrev P8:List (ℕ×ℕ):=[(54093,6),(45771,6),(251659215,7),(117469639,7),(218157069,6)]
abbrev Rf:List E:=X 251720655 67142019 P8 (B 4031)
abbrev Sb (k:ℕ) (s:J):Bool:=!Y 251720655 67142019 184578636 0xfffffffffffffff 545392672 k s.ls s.pz s.ws
abbrev Tw:List J:=((a4 251720655 [1056964608] Rf).filter (fun l=>c2 251720655 [1056964608] l&&a2 0xfffffffffffffff 545392672 579213474 8 l)).map (fun l=>⟨0,Nat.sub 579213474 (V l),l⟩)
abbrev P9:List (ℕ×ℕ):=[(62415,9)]
abbrev Rg:List E:=X 251720655 67142019 P9 (B 3583)
abbrev Sc (k:ℕ) (s:J):Bool:=!Y 251720655 67142019 184578636 0xfffffffffffffff 32 k s.ls s.pz s.ws
abbrev Tx:List J:=((a4 251720655 [1090785345] Rg).filter (fun l=>c2 251720655 [1090785345] l&&a2 0xfffffffffffffff 32 31 8 l)).map (fun l=>⟨0,Nat.sub 31 (V l),l⟩)
abbrev Q0:List (ℕ×ℕ):=[(117469639,7),(234939264,6),(45771,6),(251719695,6),(117440967,6),(58254,6),(83886405,4)]
def N8:List E:=[Hm,Hn,Ho,Hp,Hq,Hr,Hs,Ht]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fs:X 251720655 67142019 Q0 F=N8:=by decide +kernel
abbrev Sd (k:ℕ) (s:J):Bool:=!Y 251720655 67142019 184578636 0xfffffffffffffff 2233928386592 k s.ls s.pz s.ws
abbrev Ty:List J:=((a4 251720655 [8726282760,1090785345] N8).filter (fun l=>c2 251720655 [8726282760,1090785345] l&&a2 0xfffffffffffffff 2233928386592 2510987864225 8 l)).map (fun l=>⟨0,Nat.sub 2510987864225 (V l),l⟩)
abbrev Y9:List (ℕ×ℕ):=[(56706993460,7),(22548579669,6),(620759397,6),(52613352561,6),(822086769,6),(39728449893,6)]
abbrev eB:List E:=X 57797512565 4630514961 Y9 (B 4093)
abbrev iM (k:ℕ) (s:J):Bool:=!Y 57797512565 4630514961 53166997604 0xffffffffffffffff 34905131040 k s.ls s.pz s.ws
abbrev mM:List J:=((a4 57797512565 [] eB).filter (a2 0xffffffffffffffff 34905131040 37086701729 8)).map (fun l=>⟨0,Nat.sub 37086701729 (V l),l⟩)
abbrev Z0:List (ℕ×ℕ):=[(385877463,7),(251659215,7)]
abbrev eC:List E:=X 520095711 335545747 Z0 F
abbrev iN (k:ℕ) (s:J):Bool:=!Y 520095711 335545747 184549964 0xffffffffffffff 2080 k s.ls s.pz s.ws
abbrev mN:List J:=(eC.sublists.filter (a2 0xffffffffffffff 2080 2080 7)).map (fun l=>⟨0,Nat.sub 2080 (V l),l⟩)
abbrev Vt:List (ℕ×ℕ):=[(59992968695,12)]
abbrev R0:List (ℕ×ℕ):=[(255651855,10),(1056698240,10),(1040445374,10),(57797512565,9),(1005567739,11),(889412981,9),(58902187392,8),(58902183990,8),(58888031670,8)]
def A0:List E:=[Hu,Hv,Hw,Hx,Hy,Hz,Ia,Ib,Ic,Id]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Km:X 68719476735 4635266451 R0 (B 2031)=A0:=by decide +kernel
abbrev Q9:List J:=g5 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 9150170671482912 12 ⟨0,Nat.sub 10579883714558179 (V A0),A0⟩
abbrev Vu:List (ℕ×ℕ):=[(67628687360,11)]
abbrev Vv:List (ℕ×ℕ):=[(755161965,10)]
abbrev R1:List (ℕ×ℕ):=[(56720837888,9),(64440487680,9),(784001920,9),(11451115,9),(56922213749,9),(664537575,9),(58888031670,9)]
abbrev Vl:List E:=X 68719476735 4635266451 R1 (B 2045)
abbrev Vw:List (ℕ×ℕ):=[(755161965,10)]
abbrev R2:List (ℕ×ℕ):=[(1023663997,10),(1040445374,10),(1056698240,10),(1005567739,11),(65514495869,11),(801045487,11),(59992968695,11),(620759397,6),(956538432,7),(58902187392,8),(39728449893,6),(11184768,6)]
def A3:List E:=[Ie,If,Ig,Ih,Ii,Ij,Ik,Il,Im,In,Io]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kn:X 68719476735 4635266451 R2 (B 2047)=A3:=by decide +kernel
abbrev v0:List J:=g5 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2398662340505216616480 12 ⟨0,Nat.sub 2923333416869685770467 (V A3),A3⟩
abbrev Vx:List (ℕ×ℕ):=[(31146233885,10)]
abbrev Vy:List (ℕ×ℕ):=[(31625170973,10)]
abbrev R3:List (ℕ×ℕ):=[(23997186048,7),(511303680,8),(64440487680,9),(15179385,9),(937164855,9),(31146233885,9),(989859579,9)]
abbrev Vm:List E:=X 68719476735 4635266451 R3 (B 3063)
abbrev Vz:List (ℕ×ℕ):=[(31146233885,10)]
abbrev Wa:List (ℕ×ℕ):=[(31138633565,10)]
abbrev Wb:List (ℕ×ℕ):=[(56908320117,9)]
abbrev R4:List (ℕ×ℕ):=[(237177,8),(511303680,8),(56922213749,9),(486658077,8),(25087967255,9),(64440487680,9),(937164855,9),(989859579,9),(1005563963,9)]
def Q5:List E:=[Ip,Iq,Ir,Is,It,Iu,Iv,Iw,Ix,Iy,Iz]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ko:X 68719476735 4635266451 R4 (B 3071)=Q5:=by decide +kernel
abbrev Wc:List (ℕ×ℕ):=[(16110120975,10)]
abbrev Wd:List (ℕ×ℕ):=[(255651855,10)]
abbrev We:List (ℕ×ℕ):=[(255651855,10)]
abbrev Wf:List (ℕ×ℕ):=[(62415,9)]
abbrev Wg:List (ℕ×ℕ):=[(62415,9)]
abbrev Wh:List (ℕ×ℕ):=[(755161965,10)]
abbrev Wi:List (ℕ×ℕ):=[(62415,9)]
abbrev Wj:List (ℕ×ℕ):=[(16110120975,10)]
abbrev Wk:List (ℕ×ℕ):=[(255651855,10)]
abbrev Wl:List (ℕ×ℕ):=[(255651855,10)]
abbrev Wm:List (ℕ×ℕ):=[(255651855,10)]
abbrev Wn:List (ℕ×ℕ):=[(119275975,9)]
abbrev Wo:List (ℕ×ℕ):=[(755161965,10)]
abbrev Wp:List (ℕ×ℕ):=[(255651855,10)]
abbrev Wq:List (ℕ×ℕ):=[(16110120975,10)]
abbrev Wr:List (ℕ×ℕ):=[(255651855,10)]
abbrev Ws:List (ℕ×ℕ):=[(59992968640,11)]
abbrev Wt:List (ℕ×ℕ):=[(62415,9)]
abbrev Wu:List (ℕ×ℕ):=[(251720655,10)]
abbrev Wv:List (ℕ×ℕ):=[(654313959,9)]
abbrev R5:List (ℕ×ℕ):=[(62415,8),(178923,8),(25087967255,9),(784001920,9),(49404373888,9),(41886157287,9),(664537575,9),(58888031670,8),(7635468295,7)]
def Q6:List E:=[Ja,Jb,Jc,Jd,Je,Jf,Jg,Jh,Ji,Jj,Jk]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kp:X 68719476735 4635266451 R5 (B 3967)=Q6:=by decide +kernel
abbrev Ww:List (ℕ×ℕ):=[(16110120975,10)]
abbrev Wx:List (ℕ×ℕ):=[(255651855,10)]
abbrev Wy:List (ℕ×ℕ):=[(33814343680,11)]
abbrev Wz:List (ℕ×ℕ):=[(62415,9)]
abbrev Xa:List (ℕ×ℕ):=[(755161965,10)]
abbrev Xb:List (ℕ×ℕ):=[(755161965,10)]
abbrev Xc:List (ℕ×ℕ):=[(755161965,10)]
abbrev Xd:List (ℕ×ℕ):=[(16110120975,10)]
abbrev Xe:List (ℕ×ℕ):=[(255651855,10)]
abbrev R6:List (ℕ×ℕ):=[(23997186048,7),(1056698240,10),(50478382063,11),(65514495869,11),(1005567739,11),(25087967232,8),(64440483840,7),(255651840,7),(715827840,7),(22554083349,6)]
def A4:List E:=[Jl,Jm,Jn,Jo,Jp,Jq,Jr,Js,Jt,Ju,Jv]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kq:X 68719476735 4635266451 R6 (B 4087)=A4:=by decide +kernel
abbrev A6:List J:=g5 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 12 ⟨0,Nat.sub 713427368400267494 (V A4),A4⟩
abbrev Xf:List (ℕ×ℕ):=[(62415,9)]
abbrev R7:List (ℕ×ℕ):=[(1040445374,10),(11451115,9),(16106189775,9),(49404373888,9),(57797512565,9),(664537575,9),(41886157287,9),(58888031670,9),(56720837888,9)]
abbrev Vn:List E:=X 68719476735 4635266451 R7 (B 4093)
abbrev Xg:List (ℕ×ℕ):=[(755161965,10)]
abbrev R8:List (ℕ×ℕ):=[(25087967255,9),(251720655,9),(31138633565,9),(31625170973,9),(32715694110,9),(1005567739,11),(889195893,7),(23997277568,8),(988524160,8),(41875933671,7),(58902187392,8),(956538489,8),(1056698240,10)]
def A5:List E:=[Jw,Jx,Jy,Jz,Ka,Kb,Kc,Kd,Ke,Kf,Kg,Kh]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kr:X 68719476735 4635266451 R8 (B 4095)=A5:=by decide +kernel
abbrev q5:List J:=g5 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 153514389792333863454752 12 ⟨0,Nat.sub 168056298246110729881892 (V A5),A5⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qi:a3 455 387 68 0xff 0 0 3 Df=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qj:a3 29127 387 28740 0xfffff 32 32 4 Dg=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qk:a3 596379875 526467 595853408 0x7ffffffff 32 33 6 Dh=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ql:a3 869216307 273154067 596062240 0xfffffffffffffff 0 0 6 Di=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qm:a3 55629840435 273154067 55356686368 0xfffffffffffffff 0 0 6 Dj=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tC:a3 55629843699 273157267 55356686432 0x7ffffffffffffffffffffffff 545392672 579479714 9 Bf=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tD:a3 2405 2305 100 0x1ff 0 0 3 Bg=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tE:a3 117440967 67109251 50331716 0xfffff 32 33 5 Bh=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tF:a3 251659215 67109251 184549964 0x7ffffffff 2080 2144 6 Bi=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tG:a3 620759397 67111169 553648228 0xfffff 32 34 6 Bj=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tH:a3 754977645 67111169 687866476 0xffffffff 32 31 6 Bk=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tI:a3 59992965175 4635230227 55357734948 0xffffffffffffffffffffffff 8521760 9054370 9 Bl=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tJ:a3 45771 32899 12872 0xfffff 32 33 5 Bm=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tK:a3 57797512565 4630514961 53166997604 0xffffffffffffffff 133152 141409 8 Bn=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tL:a3 59978550775 4630515091 55348035684 0xfffffffffffffffffffffffff 32 32 9 Bo=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tM:a3 119275975 67633539 51642436 0xfffffffff 32 32 7 Bp=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tN:a3 664537575 67635587 596901988 0x7fffffffffffffff 8521760 9050208 8 Bq=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tO:a3 59992968695 4635233683 55357735012 0xfffffffffffffffffffffffffffffffffffffff 2233928386592 2513135343713 11 Br=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tP:a3 170601 34817 135784 0x3ffff 0 0 7 Bs=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tQ:a3 620759397 67111169 553648228 0xfffff 32 35 7 Bt=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tR:a3 54093 33025 21068 0x3ffff 0 0 5 Bu=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tS:a3 755159085 67141633 688017452 0x7ffffff 32 32 6 Bv=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tT:a3 187245 35073 152172 0xffffffff 133152 141344 6 Bw=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cF:a3 755161965 67143937 688018028 0x7fffffffffffff 32 33 9 R9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cG:a3 755161965 67143937 688018028 0x7fffffffffffff 32 33 9 S0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cH:a3 755161965 67143937 688018028 0x7fffffffffffff 32 33 9 S1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cI:a3 755161965 67143937 688018028 0x7fffffffffffff 34905131040 38160447714 9 S2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tU:a3 3993615 557059 3436556 0xffffffff 32 32 6 Bx=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tV:a3 3461965 33025 3428940 0x7ffffff 32 32 6 By=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tW:a3 1835463 524675 1310788 0xfffff 32 33 5 Bz=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tX:a3 29127 387 28740 0xfffff 32 33 5 Ca=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tY:a3 3994575 557443 3437132 0xfffffffffffffff 34905131040 37086701665 8 Cb=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tZ:a3 62415 33155 29260 0x7ffffffff 2080 2080 6 Cc=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uA:a3 3994575 557443 3437132 0xfffffffffffffff 133152 137312 7 Cd=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uB:a3 771754926 67111298 704643628 0x7ffffffff 32 32 5 Ce=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uC:a3 1040191422 335547794 704643628 0xffffffffffffff 32 32 6 Cf=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cJ:a3 1040445374 335580562 704864812 0x7ffffffffffffffffffffffff 32 32 9 S3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cK:a3 1040445374 335580562 704864812 0x7ffffffffffffffffffffffff 32 32 9 S4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cL:a3 1040445374 335580562 704864812 0x7ffffffffffffffffffffffff 585610922974906400 658526346570242275 9 S5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uD:a3 57797512565 4630514961 53166997604 0xffffffffffffffff 133152 145569 8 Cg=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uE:a3 453097179 268469395 184627784 0x7fffffffffffffff 133152 137313 7 Ch=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uF:a3 988524218 273190034 715334184 0x7ffffffffffffffffffffffff 32 32 8 Ci=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uG:a3 234939278 67142018 167797260 0x7ffffffff 545392672 596519009 7 Cj=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uH:a3 637692326 67111298 570581028 0x7ffffffff 32 34 6 Ck=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uI:a3 771943342 67144066 704799276 0xfffffffffffffff 545392672 579479648 8 Cl=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uJ:a3 3993615 557059 3436556 0xffffffff 32 31 5 Cm=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uK:a3 988520506 273186834 715333672 0xfffffffffffffff 133152 133282 6 Cn=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uL:a3 1005567680 273190016 732377664 0x7ffffffffffffffffffffff 34905131040 37086701664 8 Co=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eD:a3 596523235 526467 595996768 0x3ffffffffffff 2080 2144 6 T9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eE:a3 721599211 34947 721564264 0x7fffffffffffff 32 31 6 U0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eF:a3 732871403 559235 732312168 0xfffffffffffffffffffff 34905131040 36012959840 8 U1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eG:a3 855641331 268438675 587202656 0x7ffffffff 32 32 5 U2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eH:a3 869010675 273157267 595853408 0x7fffffffffffffff 2080 2144 7 U3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eI:a3 869219571 273157267 596062304 0x7ffffffffffffffffffffffff 133152 137313 7 U4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eJ:a3 128991 34195 94796 0xffffffffffffff 545392672 579745888 7 U5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eK:a3 15711995 4754579 10957416 0x7ffffffffffffffffffffffff 8521760 9054368 8 U6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xr:a3 1005567739 273190035 732377704 0x3fffffffffffffffffffffffffffffffffffff 32 33 10 N9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xs:a3 1005567739 273190035 732377704 0x3fffffffffffffffffffffffffffffffffffff 32 35 10 O0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xt:a3 1005567739 273190035 732377704 0x3fffffffffffffffffffffffffffffffffffff 32 33 10 O1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xu:a3 1005567739 273190035 732377704 0x3fffffffffffffffffffffffffffffffffffff 2233928386592 2513168898145 10 O2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xv:a3 1005567739 273190035 732377704 0x3fffffffffffffffffffffffffffffffffffff 32 33 10 O3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xw:a3 1005567739 273190035 732377704 0x3fffffffffffffffffffffffffffffffffffff 32 33 10 O4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xx:a3 1005567739 273190035 732377704 0x3fffffffffffffffffffffffffffffffffffff 2398662340505216616480 2696189558202502363425 10 O5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eL:a3 391999511 340262931 51736580 0x7fffffffffffffff 32 34 8 U7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eM:a3 352322901 335545617 16777284 0x3ffff 32 32 4 U8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eN:a3 385877463 335545747 50331716 0xffffffff 2080 2144 6 U9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eO:a3 58888031670 4630515090 54257516580 0x7fffffffffffffff 133152 137248 7 V0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eP:a3 23997186070 4635230226 19361955844 0x7ffffffff 545392672 579475488 6 V1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eQ:a3 32723435550 4635230226 28088205324 0x7fffffffffffffff 133152 133152 7 V2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eR:a3 1056694272 340295680 716398592 0x3ffffffffffff 32 34 8 V3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eS:a3 117440967 67109251 50331716 0xfffff 32 34 6 V4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eT:a3 251659215 67109251 184549964 0x7ffffffff 32 32 7 V5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eU:a3 721423083 2179 721420904 0xffffffff 32 32 6 V6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eV:a3 67628687360 4635262976 62993424384 0xfffffffffffffffffffff 34905131040 38177487009 10 V7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eW:a3 56706993460 4630514960 52076478500 0x7ffffffff 32 34 6 V8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eX:a3 56707206452 4630514960 52076691492 0xffffffffffffff 2080 2145 8 V9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eY:a3 664537575 67635587 596901988 0x7fffffffffffffff 545392672 579479714 8 W0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eZ:a3 855641331 268438675 587202656 0x7ffffffff 32 35 7 W1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fA:a3 56706993460 4630514960 52076478500 0x7ffffffff 32 33 7 W2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xy:a3 58888031670 4630515090 54257516580 0x7fffffffffffffff 32 32 8 O6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xz:a3 58888031670 4630515090 54257516580 0x7fffffffffffffff 32 32 8 O7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ya:a3 58888031670 4630515090 54257516580 0x7fffffffffffffff 133152 145505 8 O8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fB:a3 889195893 335547665 553648228 0x7ffffffff 32 32 6 W3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fC:a3 889412981 335547665 553865316 0x7fffffffffffffff 8521760 9050272 7 W4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fD:a3 704817834 34946 704782888 0xffffffff 32 32 6 W5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fE:a3 469878556 335578384 134300172 0xfffffffff 32 32 6 W6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fF:a3 1023663997 335580433 688083564 0xffffffffffffffffffffffff 34905131040 38177220769 9 W7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fG:a3 255651855 67665923 187985932 0x7fffffffffffff 545392672 613558434 8 W8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fH:a3 30064885788 4295000080 25769885708 0x3ffff 0 0 6 W9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fI:a3 654313959 67111299 587202660 0xfffffffff 2080 2080 6 X0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yb:a3 801045487 67668355 733377132 0xffffffffffffffffffffffffffffffffff 32 33 10 O9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yc:a3 801045487 67668355 733377132 0xffffffffffffffffffffffffffffffffff 32 32 10 P0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yd:a3 801045487 67668355 733377132 0xffffffffffffffffffffffffffffffffff 32 35 10 P1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ye:a3 801045487 67668355 733377132 0xffffffffffffffffffffffffffffffffff 545392672 596785315 10 P2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fJ:a3 7635468295 4362600451 3272867844 0x7ffffffff 545392672 579479584 6 X1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fK:a3 25087967255 4635230227 20452737028 0xffffffffffffffff 2398662340505216616480 2698476546784191977569 8 X2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fL:a3 385971671 335545747 50425924 0xffffffffffffffff 8521760 9054240 7 X3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fM:a3 25087968727 4635231635 20452737092 0x7ffffffffffffffffffffffff 142971416741920 160841752782944 9 X4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fN:a3 922750455 335547795 587202660 0x3fffffffffffff 2080 2144 7 X5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yf:a3 59992968695 4635233683 55357735012 0xfffffffffffffffffffffffffffffffffffffff 2080 2145 10 P3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yg:a3 59992968695 4635233683 55357735012 0xfffffffffffffffffffffffffffffffffffffff 2080 2209 10 P4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yh:a3 59992968695 4635233683 55357735012 0xfffffffffffffffffffffffffffffffffffffff 32 34 10 P5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yi:a3 59992968695 4635233683 55357735012 0xfffffffffffffffffffffffffffffffffffffff 2233928386592 2442268653728 10 P6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fO:a3 117440967 67109251 50331716 0xfffff 32 34 6 X6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fP:a3 637689894 67108866 570581028 0x3fff 0 0 5 X7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fQ:a3 251720655 67142019 184578636 0xfffffffffffffff 9150170671482912 10007999171930209 9 X8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fR:a3 1023414141 335547665 687866476 0xffffffffffffff 133152 145505 8 X9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fS:a3 654313959 67111299 587202660 0xfffffffff 133152 149665 8 Y0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fT:a3 62415 33155 29260 0x7ffffffff 8521760 9578593 8 Y1=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fU:a3 62415 33155 29260 0x7ffffffff 133152 141409 8 Y2=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fV:a3 647498112 67635584 579862528 0xfffff 32 33 5 Y3=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fW:a3 664537536 67635584 596901952 0x7ffffffff 2080 2145 7 Y4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fX:a3 7635468288 4362600448 3272867840 0x3ffff 32 33 5 Y5=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fY:a3 374867328 340264320 34603008 0x3fff 32 33 5 Y6=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fZ:a3 59992968640 4635233664 55357734976 0x7ffffffffffffffffffffffff 9150170671482912 10293942005414050 10 Y7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gA:a3 187245 35073 152172 0xffffffff 2080 2145 5 Y8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yj:a3 251720655 67142019 184578636 0xfffffffffffffff 32 33 8 P7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yk:a3 251720655 67142019 184578636 0xfffffffffffffff 545392672 579213474 8 P8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yl:a3 251720655 67142019 184578636 0xfffffffffffffff 32 31 8 P9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ym:a3 251720655 67142019 184578636 0xfffffffffffffff 2233928386592 2510987864225 8 Q0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gB:a3 57797512565 4630514961 53166997604 0xffffffffffffffff 34905131040 37086701729 8 Y9=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gC:a3 520095711 335545747 184549964 0xffffffffffffff 2080 2080 7 Z0=true:=by decide +kernel
lemma Xi:a3 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 9150170671482912 10579883714558179 13 R0=true:=by decide +kernel
lemma Xj:a3 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 2513169434916 13 R1=true:=by decide +kernel
lemma Xk:a3 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2398662340505216616480 2923333416869685770467 13 R2=true:=by decide +kernel
lemma Xl:a3 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 2513169434982 13 R3=true:=by decide +kernel
lemma Xm:a3 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 9150170671482912 10293942005680485 13 R4=true:=by decide +kernel
lemma Xn:a3 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 9150170671482912 10861290005350757 13 R5=true:=by decide +kernel
lemma Xo:a3 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 713427368400267494 13 R6=true:=by decide +kernel
lemma Xp:a3 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 9150170671482912 10293942005418275 13 R7=true:=by decide +kernel
lemma Xq:a3 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 153514389792333863454752 168056298246110729881892 13 R8=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma k8:(((N [(14,29),(13,25),(12,24),(8,11),(2,5)] 587204835 29127 F F&&N [(29,35),(25,31),(24,30)] 37590141155 596379875 (B 4063) (B 4079))&&(N [(29,17),(29,24),(5,0),(23,18),(24,12),(23,25),(18,13),(17,35),(0,34),(13,31),(12,30),(5,28),(1,22),(0,16),(5,11),(4,10),(1,7),(0,6)] 55629843648 869216307 (B 2015) (B 2031)&&N [(29,25),(29,23),(24,19),(25,35),(24,18),(23,34),(19,30),(18,28),(7,10),(1,4)] 53435436145 596379875 (B 4063) (B 4079)))&&((N [(29,35),(25,34),(24,30),(19,22),(7,10),(1,4)] 52626197617 596379875 (B 4063) (B 4079)&&((B 2015)).all (fun a=>((B 4063)).contains a))&&(((B 2015)).all (fun a=>((B 4063)).contains a)&&((B 2015)).all (fun a=>((B 4063)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p6:(((N [(0,5),(5,26),(0,25),(2,24),(5,1),(2,6),(1,11),(0,8)] 117440519 2405 F F&&N [(8,2),(14,27),(2,26),(8,25),(2,13),(8,7),(7,1),(2,9),(1,12),(2,6),(1,0),(0,3)] 234881934 29127 F F)&&(N [(25,26),(26,24),(25,9),(25,7),(27,35),(26,8),(25,6),(24,34),(9,32),(8,31),(7,29),(6,28),(3,5),(1,0),(0,4)] 58888028214 251659215 F F&&N [(25,26),(26,24),(25,9),(25,7),(27,35),(26,8),(25,6),(24,34),(1,2),(9,32),(8,31),(7,29),(6,28),(3,23),(2,22),(1,20),(0,19)] 58902183936 251659215 F F))&&((N [(3,2),(2,35),(0,32),(3,31),(5,30),(0,27),(5,24),(3,26),(2,29),(0,23),(5,20),(3,19),(2,18),(5,9),(3,1),(2,6),(1,8),(0,11)] 41886154791 754977645 (B 4063) (B 4094)&&N [(3,2),(3,0),(3,5),(2,35),(0,34),(5,32),(3,30),(0,27),(5,26),(3,24),(2,29),(0,23),(5,22),(3,20),(2,18),(5,9),(3,8),(3,4),(2,6),(0,11)] 56922210357 754977645 (B 4063) (B 4094))&&(((B 2015)).all (fun a=>((B 4063)).contains a)&&((B 2015)).all (fun a=>((B 4063)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p7:(((N [(26,24),(24,9),(24,7),(27,35),(26,8),(25,34),(24,6),(9,32),(8,30),(7,29),(6,28),(3,5),(1,4)] 57797509173 251659215 F F&&N [(0,5),(5,2),(2,15),(0,13),(5,12),(5,3),(3,6),(2,1),(1,11),(0,8)] 45067 2405 F F)&&(N [(6,9),(9,35),(7,32),(6,30),(9,0),(9,11),(7,1),(7,8),(6,3),(3,12),(3,5),(1,13),(1,2),(0,15)] 39728449893 45771 F F&&N [(25,2),(0,5),(0,24),(5,26),(2,29),(0,20),(5,19),(2,18),(5,1),(2,6),(1,8),(0,11)] 119275527 620759397 (B 4079) (B 4094)))&&((N [(3,25),(3,0),(25,2),(0,27),(5,24),(3,26),(2,29),(0,23),(5,20),(3,19),(2,18),(5,9),(3,1),(2,6),(1,8),(0,11)] 664535079 754977645 (B 4079) (B 4094)&&N [(6,9),(9,29),(7,26),(6,24),(9,0),(9,11),(7,1),(7,8),(6,3),(3,12),(3,5),(1,13),(1,2),(0,15)] 620759397 45771 F F)&&(N [(29,35),(26,32),(25,31),(24,30)] 41886157287 664537575 (B 4063) (B 4079)&&N [(25,26),(29,35),(26,34),(25,32),(24,30),(19,22),(7,10),(1,4)] 56922213749 664537575 (B 4063) (B 4079))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p8:(((((B 2015)).all (fun a=>((B 4063)).contains a)&&((B 2015)).all (fun a=>((B 4063)).contains a))&&(N [(17,27),(15,11),(12,9),(12,6),(11,26),(9,24),(6,14),(2,5),(2,3)] 218157069 170601 (B 3582) (B 2046)&&N [(9,27),(8,26),(6,24)] 218157069 54093 (B 4094) (B 4094)))&&((N [(9,17),(8,15),(9,14),(8,11),(6,12),(3,2),(2,5)] 170601 54093 (B 4094) (B 4094)&&((B 4094)).all (fun a=>a==1090785345||((B 4030)).contains a))&&(((B 4094)).all (fun a=>a==34905131040||((B 2046)).contains a)&&((B 4094)).all (fun a=>a==8726282760||((B 3582)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p9:(((N [(25,3),(3,0),(25,2),(0,5),(2,27),(0,24),(3,26),(5,29),(2,21),(2,12),(2,14),(12,17),(0,20),(3,19),(5,18),(2,13),(5,1),(3,9),(2,6),(1,8),(0,11)] 255651855 755161965 (B 4079) (B 4094)&&N [(9,21),(7,19),(6,18)] 2928651 45771 F F)&&(N [(12,14),(0,8),(3,9),(0,6),(1,7),(0,2)] 58254 45771 F F&&N [(20,14),(8,2),(14,29),(20,27),(2,26),(8,25),(14,21),(14,9),(9,3),(3,17),(2,19),(9,13),(8,7),(7,1),(2,11),(1,18),(3,12),(2,6),(1,0),(0,5)] 771943342 3994575 (B 3967) (B 4094)))&&((N [(18,12),(18,0),(18,6),(12,29),(0,27),(6,26),(18,25),(12,21),(12,17),(6,19),(9,13),(6,11),(0,20),(3,14),(1,8),(0,5)] 771943342 3994575 (B 3839) (B 4094)&&N [(12,13),(13,17),(12,16),(0,11),(1,10),(1,6),(0,7),(3,9),(1,5),(0,4)] 233016 45771 F F)&&(N [(6,7),(7,9),(6,12),(9,13),(13,29),(12,28),(0,1),(9,3),(7,27),(6,17),(3,16),(1,11),(0,10)] 939757056 45771 F F&&N [(9,7),(7,12),(12,21),(9,3),(7,1),(6,20),(3,19),(1,14),(0,8)] 3728256 45771 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q0:(((N [(20,14),(8,2),(14,29),(20,27),(2,26),(8,25),(14,21),(14,9),(9,3),(3,17),(2,19),(9,13),(8,7),(7,1),(2,11),(1,18),(3,12),(2,6),(1,0),(0,5)] 771943342 3994575 F F&&N [(3,0),(1,13),(0,12),(13,28),(12,27),(3,26),(1,16),(0,14),(1,7),(3,9),(0,6),(1,4),(0,2)] 469876764 45771 F F)&&(N [(7,6),(6,13),(13,12),(12,28),(8,26),(7,25),(6,16),(1,0),(0,4)] 369188886 29127 F F&&N [(9,6),(7,13),(13,12),(12,28),(7,1),(9,3),(7,0),(6,27),(3,25),(1,16),(0,10)] 436315776 45771 F F))&&((N [(7,6),(6,13),(13,12),(12,28),(9,27),(7,25),(6,16),(1,0),(0,4)] 436314138 45771 F F&&N [(13,16),(12,14),(1,10),(0,8),(1,7),(3,9),(0,6),(1,4),(0,2)] 116508 45771 F F)&&((F).all (fun a=>a==4363141380||((B 3839)).contains a)&&(F).all (fun a=>a==2181570690||((B 3967)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q1:(((N [(5,23),(4,22),(3,21),(2,20),(1,19)] 1056698240 1040445374 F F&&N [(12,6),(12,0),(0,13),(6,1),(1,35),(13,34),(12,32),(0,29),(7,28),(6,26),(1,14),(0,8),(1,5),(0,4)] 56706990132 29127 F F)&&(N [(7,6),(6,13),(13,28),(9,27),(7,24),(6,16),(1,4)] 419532825 45771 F F&&N [(24,29),(6,10),(10,9),(9,7),(7,12),(12,23),(10,4),(9,3),(7,1),(6,22),(4,21),(3,19),(1,17),(0,11)] 988524160 453097179 F F))&&((N [(24,29),(18,23),(12,17),(6,5),(5,0),(4,10),(3,9),(1,7),(0,11)] 460175067 988524218 (B 4079) (B 4079)&&N [(28,11),(5,27),(11,29),(11,6),(5,0),(6,24),(11,16),(5,15),(6,12),(5,4),(4,8),(2,3),(0,26)] 419532825 620759397 (B 3583) (B 4094))&&(N [(9,7),(9,6),(7,13),(13,12),(12,27),(9,3),(7,1),(7,0),(6,26),(3,25),(1,14),(0,8)] 234939264 45771 F F&&N [(5,11),(5,0),(0,6),(11,27),(0,2),(6,26),(5,15),(2,14),(0,9)] 201376512 2405 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q2:(((N [(0,6),(6,15),(6,5),(0,13),(5,11),(6,9),(5,7),(2,3),(0,8),(0,1)] 41610 2405 F F&&N [(8,2),(8,7),(7,1),(2,26),(2,6),(1,0),(0,25)] 100663686 455 F F)&&(N [(6,9),(6,12),(9,13),(13,29),(12,27),(9,3),(0,1),(7,26),(6,17),(3,14),(1,11),(0,8)] 738380544 45771 F F&&N [(12,17),(0,11),(0,6),(3,9),(1,7),(0,5)] 174762 45771 F F))&&((N [(11,28),(24,5),(17,27),(9,16),(12,3),(11,26),(9,14),(8,10),(6,2),(5,25),(2,7),(3,13),(2,4),(0,1)] 956538489 771943342 (B 3071) (B 4093)&&N [(5,0),(11,22),(0,21),(6,16),(5,15),(0,8),(0,2),(2,4),(0,3)] 6389784 2405 F F)&&(N [(5,11),(5,0),(5,6),(11,21),(0,19),(6,15),(5,13),(2,3),(0,8),(0,1)] 2662410 2405 F F&&N [(20,19),(19,21),(21,29),(20,28),(19,27),(18,25),(14,17),(13,12),(12,16),(2,5),(1,0),(0,4)] 973316154 3993615 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q3:(((N [(24,29),(18,23),(12,17),(4,3),(3,1),(1,5),(5,10),(4,9),(3,7),(1,6)] 460175040 988520506 F F&&N [(6,9),(9,7),(7,12),(12,23),(9,3),(7,1),(6,21),(3,19),(1,17),(0,11)] 11184768 45771 F F)&&(N [(7,6),(6,1),(1,0),(0,13),(13,12),(12,28),(9,27),(7,25),(6,22),(3,21),(1,19),(0,16)] 443129856 45771 F F&&N [(6,7),(7,9),(6,12),(9,13),(13,23),(12,22),(0,1),(9,3),(7,21),(6,17),(3,16),(1,11),(0,10)] 14913024 45771 F F))&&((N [(24,29),(18,23),(12,17),(5,0),(5,6),(4,10),(3,9),(1,7),(0,11)] 1005563963 1005567680 F F&&N [(20,23),(14,17),(8,11),(2,5)] 11451115 3994575 F F)&&(N [(19,18),(18,17),(23,29),(19,11),(18,5),(17,27),(11,26),(9,13),(3,12),(3,8),(3,2),(5,25),(3,6),(2,0),(0,7),(0,1)] 9320675 771754926 F F&&N [(27,24),(24,23),(24,9),(24,3),(23,29),(9,11),(3,5),(11,26),(9,19),(3,18),(3,8),(3,2),(5,25),(3,6),(2,0),(0,7),(0,1)] 596379875 771754926 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q4:(((N [(14,17),(8,11),(2,5)] 178923 62415 F F&&N [(23,29),(21,17),(19,11),(18,5),(17,27),(12,9),(12,3),(11,26),(9,14),(6,8),(6,2),(5,25),(3,13),(2,0),(0,7),(0,1)] 11451115 771943342 (B 3967) (B 4093))&&(N [(20,23),(19,22),(14,17),(13,16),(8,11),(7,10),(2,5),(1,4)] 15179385 3994575 (B 4094) (B 4094)&&N [(14,17),(13,16),(8,11),(7,10),(2,5),(1,4)] 237177 62415 F F))&&((N [(7,6),(6,13),(13,22),(9,21),(7,18),(6,16),(1,4)] 6656025 45771 F F&&N [(22,18),(18,17),(23,29),(22,11),(18,5),(17,27),(11,26),(3,8),(9,16),(8,12),(3,10),(3,2),(5,25),(2,7),(3,6),(2,4),(0,1)] 13048945 771754926 F F)&&(N [(13,16),(7,10),(1,4)] 120669 62415 F F&&N [(5,16),(5,11),(2,6),(0,15),(0,8),(6,13),(5,10),(2,9),(0,7)] 108160 2405 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma m3:(((N [(5,16),(0,15),(2,13),(5,4),(4,11),(2,6),(2,3),(0,8),(0,1)] 106522 2405 F F&&N [(13,16),(7,10),(1,4)] 87381 29127 F F)&&(N [(14,17),(8,11),(2,5)] 245499 128991 F F&&N [(14,17),(8,11),(2,5)] 145635 29127 F F))&&((((B 1519)).all (fun a=>((B 4079)).contains a)&&((B 3567)).all (fun a=>((B 3583)).contains a))&&(((B 3567)).all (fun a=>a==34905131040||((B 1519)).contains a)&&((B 3055)).all (fun a=>((B 3071)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma m4:(((((B 4079)).all (fun a=>a==17452565520||((B 3055)).contains a)&&((B 4079)).all (fun a=>a==8726282760||((B 3567)).contains a))&&((F).all (fun a=>a==63||((B 4094)).contains a)&&(F).all (fun a=>a==2181570690||((B 3967)).contains a)))&&(((F).all (fun a=>a==1056964608||((B 4079)).contains a)&&N [(15,26),(13,25),(12,24),(9,20),(7,19),(6,18),(2,3)] 119275527 45771 F F)&&(N [(18,22),(18,19),(22,29),(18,20),(22,17),(20,11),(19,10),(18,8),(17,12),(12,13),(13,6),(12,14),(11,0),(10,4),(8,1),(6,2),(1,24),(4,28),(2,25),(1,5),(0,26)] 889412981 391999511 (B 2031) (B 4023)&&N [(11,26),(5,24),(2,6)] 83886405 2405 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma m5:(((N [(6,0),(0,24),(24,34),(7,28),(6,32),(4,8),(1,26),(0,31)] 23991420310 385877463 F F&&N [(24,6),(6,0),(0,25),(6,7),(6,1),(25,35),(24,34),(1,28),(1,4),(7,32),(6,26),(0,29),(4,11),(0,5),(1,8),(0,2)] 56706993460 855641331 F F)&&(N [(5,23),(4,22),(2,20),(1,19)] 58902187392 58888031670 F F&&N [(25,24),(25,7),(26,8),(25,6),(24,34),(1,2),(8,32),(7,31),(6,28),(2,22),(1,20),(0,19)] 23997186048 117440967 F F))&&((N [(25,24),(25,7),(26,8),(25,6),(24,34),(8,32),(7,31),(6,28),(1,0),(0,4)] 23991418902 117440967 F F&&N [(0,2),(0,25),(4,28),(0,24),(2,26),(4,22),(0,20),(2,19),(4,10),(2,6),(0,8),(0,1)] 374865942 352322901 F F)&&(N [(6,11),(11,34),(0,32),(6,22),(5,20),(0,8),(0,4)] 21480079380 2405 F F&&N [(0,6),(6,5),(5,11),(11,32),(0,31),(6,20),(5,19),(0,8),(0,1)] 6444023814 2405 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma m6:(((N [(25,24),(25,7),(27,9),(26,8),(25,6),(24,34),(1,3),(1,2),(9,33),(8,32),(7,31),(6,28),(3,22),(2,21),(1,20),(0,19)] 32723435520 251659215 F F&&N [(25,24),(25,7),(27,9),(26,8),(25,6),(24,34),(9,33),(8,32),(7,31),(6,28),(1,0),(0,4)] 32715571230 251659215 F F)&&(N [(33,35),(27,29),(21,23),(3,5)] 58902183990 32723435550 F F&&N [(9,8),(8,6),(6,3),(3,2),(2,0),(0,12),(12,27),(9,26),(8,25),(6,21),(3,20),(2,19),(0,13)] 238608384 54093 (B 4087) (B 4094)))&&((((B 2039)).all (fun a=>((B 4087)).contains a)&&N [(25,26),(26,24),(25,9),(25,7),(27,35),(26,8),(25,6),(24,34),(1,2),(9,32),(8,31),(7,29),(6,28),(3,23),(2,22),(1,20),(0,19)] 58902183936 251659215 (B 4087) (B 4094))&&(N [(24,27),(24,26),(29,35),(27,34),(26,33),(24,32),(5,0),(0,12),(12,23),(5,22),(3,21),(2,20),(0,16)] 64440483840 755159085 (B 4087) (B 4094)&&N [(29,35),(27,33),(26,32),(24,31),(5,3),(3,2),(2,0),(0,12),(12,23),(5,21),(3,20),(2,19),(0,13)] 49404370944 755159085 (B 4087) (B 4094))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma m7:(((N [(19,18),(21,2),(2,1),(21,3),(20,29),(19,0),(18,28),(1,14),(0,13),(14,27),(13,12),(12,25),(3,23),(2,22),(1,17),(0,16)] 988520448 3993615 (B 4087) (B 4094)&&N [(14,29),(13,25),(12,24),(8,11),(2,5)] 587204835 29127 (B 4094) (B 4094))&&(N [(7,28),(11,6),(6,26),(11,3),(9,1),(7,5),(6,0),(5,27),(3,25),(1,29),(0,24),(11,23),(9,22),(7,20),(6,19),(5,17),(3,16),(1,14),(0,13)] 920346624 721423083 (B 4087) (B 4094)&&((B 2039)).all (fun a=>((B 4087)).contains a)))&&((((B 2039)).all (fun a=>((B 4087)).contains a)&&((B 2039)).all (fun a=>((B 4087)).contains a))&&(((B 2039)).all (fun a=>((B 4087)).contains a)&&((B 2039)).all (fun a=>((B 4087)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma m8:(((N [(0,15),(2,14),(3,12),(5,17),(6,9),(24,27)] 755161965 755161965 (B 2043) (B 4094)&&N [(2,1),(5,35),(1,34),(2,32),(14,13),(13,16),(8,7),(7,10),(5,29),(1,26),(2,25),(1,4)] 55834791220 637692326 (B 4093) (B 4093))&&(N [(6,0),(6,7),(0,34),(7,32),(6,28),(0,8),(1,26),(0,4)] 21810380820 455 F F&&N [(5,23),(4,22),(2,20)] 56720837888 56707206452 (B 4093) (B 4093)))&&((N [(5,2),(3,1),(2,35),(5,34),(1,33),(3,32),(2,29),(1,26),(5,27),(3,25),(2,14),(14,13),(13,23),(1,8),(8,7),(7,22),(5,21),(3,20),(2,16),(1,10)] 64440487680 771943342 (B 4093) (B 4093)&&N [(5,23),(3,21),(2,20),(1,19)] 784001920 771943342 (B 4093) (B 4093))&&(N [(18,23),(18,20),(12,17),(12,14),(0,11),(2,6),(3,9),(2,5),(1,7),(0,8)] 11451115 3994575 (B 4093) (B 4094)&&N [(18,20),(2,6),(1,7),(0,8)] 1835463 1835463 (B 4093) (B 4094))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma m9:(((N [(24,27),(5,2),(2,1),(2,3),(1,23),(1,9),(5,20),(3,19),(2,18),(1,6)] 664537536 771754926 F F&&N [(12,14),(14,29),(13,25),(12,24),(0,11),(2,6),(2,5),(1,7),(0,8)] 587204835 29127 (B 4093) (B 4094))&&(N [(18,23),(18,20),(0,11),(2,6),(2,5),(1,7),(0,8)] 9177315 1835463 (B 4093) (B 4094)&&N [(25,26),(29,35),(26,34),(25,32),(24,30),(19,22),(7,10),(1,4)] 56922213749 664537575 (B 4093) (B 4093)))&&((N [(8,11),(2,5)] 2275 455 F F&&N [(24,6),(6,0),(0,25),(6,7),(6,1),(25,35),(24,34),(1,28),(1,4),(7,32),(6,26),(0,29),(4,11),(0,5),(1,8),(0,2)] 56706993460 855641331 (B 2045) (B 3055))&&(N [(2,8),(20,35),(8,34),(2,32),(8,19),(2,1),(8,7),(7,11),(2,10),(1,18),(2,6),(1,5),(0,4)] 55834578228 1835463 (B 3071) (B 4094)&&((B 3069)).all (fun a=>((B 3071)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n0:(((N [(24,6),(6,34),(0,32),(24,31),(6,28),(0,4),(6,10),(6,7),(4,26),(0,8),(0,1)] 23622321558 352322901 F F&&((B 4093)).all (fun a=>a==17452565520||((B 3069)).contains a))&&(((B 4093)).all (fun a=>a==34905131040||((B 2045)).contains a)&&N [(7,6),(6,13),(13,28),(8,26),(7,24),(6,16),(1,4)] 352407573 29127 F F))&&((N [(18,0),(0,12),(12,29),(18,26),(0,24),(18,17),(17,20),(0,11),(12,2),(2,8),(12,14),(11,19),(8,1),(2,13),(1,21),(2,6),(2,3),(1,5),(0,15)] 620910949 3993615 F F&&N [(14,17),(13,16),(8,11),(7,10),(2,5),(1,4)] 203889 29127 F F)&&(N [(5,17),(11,28),(17,29),(17,3),(3,9),(9,24),(5,27),(11,1),(3,7),(9,13),(7,16),(1,25),(5,12),(3,10),(1,6)] 956538432 704817834 (B 2047) (B 4094)&&N [(5,29),(11,26),(17,24),(11,8),(11,1),(8,25),(8,7),(7,2),(6,13),(5,3),(3,27),(2,9),(1,0),(0,15)] 754977645 704817834 (B 2047) (B 4094))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n1:(((N [(26,8),(14,27),(14,9),(2,4),(8,28),(9,16),(8,10),(4,29),(3,17),(2,11)] 1006882560 469878556 (B 2047) (B 4094)&&N [(3,17),(9,12),(0,11),(3,14),(2,5),(0,8)] 170601 54093 (B 2047) (B 4094))&&(N [(0,6),(6,5),(5,11),(11,26),(0,25),(6,20),(5,19),(0,8),(0,1)] 102236166 2405 F F&&((B 3959)).all (fun a=>((B 4087)).contains a)))&&((N [(17,27),(11,26),(9,14),(5,24),(3,12),(2,6)] 755161965 755161965 (B 4031) (B 4094)&&N [(27,16),(26,15),(25,14),(16,34),(15,33),(14,32),(16,21),(15,4),(14,3),(4,20),(3,19),(2,13)] 238608384 30064885788 (B 3575) (B 3039))&&(N [(24,25),(5,3),(3,2),(2,0),(0,12),(12,23),(5,21),(3,20),(2,19),(0,13)] 783998976 755159085 (B 4087) (B 4094)&&N [(20,5),(5,29),(11,19),(6,25),(5,18),(1,8),(0,26)] 119275975 654313959 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n2:(((N [(25,24),(24,29),(3,0),(2,5),(0,21),(0,12),(12,17),(5,20),(3,19),(2,18),(0,13)] 255651840 755159085 (B 4087) (B 4094)&&((B 3895)).all (fun a=>((B 3959)).contains a))&&(((B 4023)).all (fun a=>((B 4031)).contains a)&&((B 4023)).all (fun a=>a==2181570690||((B 3895)).contains a)))&&((((B 4087)).all (fun a=>a==8726282760||((B 3575)).contains a)&&((B 4087)).all (fun a=>a==1090785345||((B 4023)).contains a))&&(N [(6,12),(6,0),(18,35),(12,34),(0,33),(6,32),(24,30),(11,22),(18,29),(17,21),(9,16),(12,27),(11,19),(9,13),(7,10),(6,25),(5,20),(1,8),(3,14),(1,4),(0,26)] 65514495869 801045487 (B 2047) (B 4087)&&N [(18,29),(17,21),(12,27),(11,19),(9,13),(6,25),(5,20),(3,14),(1,8),(0,26)] 801045487 801045487 (B 2047) (B 4087))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n3:(((N [(4,0),(25,2),(4,5),(0,28),(4,24),(5,26),(2,29),(0,22),(4,20),(5,19),(2,18),(5,1),(4,10),(2,6),(1,8),(0,11)] 391905303 889195893 F F&&N [(15,32),(13,31),(12,30),(9,20),(7,19),(6,18),(2,3)] 7518027783 45771 F F)&&(N [(5,8),(5,2),(11,32),(8,30),(2,26),(5,24),(2,6)] 5452595205 2405 F F&&N [(5,8),(5,2),(2,6),(11,32),(8,31),(6,26),(5,25),(2,20),(0,19)] 6544687104 2405 F F))&&((N [(5,8),(5,2),(11,32),(8,31),(2,26),(5,25),(2,6),(0,1)] 6543114246 2405 F F&&N [(26,24),(25,27),(25,7),(27,34),(26,8),(25,6),(24,9),(1,0),(0,3),(9,32),(8,31),(7,30),(6,28),(3,22),(2,20),(1,19),(0,18)] 25087967232 251659215 F F)&&(N [(13,15),(7,9),(15,34),(13,32),(12,30),(9,22),(7,20),(6,18),(1,4),(1,3),(1,2)] 22554083349 45771 F F&&N [(24,7),(26,8),(25,34),(24,6),(8,32),(7,30),(6,28),(1,4)] 22900899861 117440967 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n4:(((N [(18,29),(18,5),(11,19),(6,25),(5,20),(1,8),(0,26)] 654313959 119275975 (B 4031) (B 4079)&&N [(14,3),(3,27),(9,13),(6,25),(3,12),(1,8),(0,26)] 117469639 251659215 F F)&&(N [(24,13),(1,26),(0,14),(6,34),(14,32),(13,31),(12,30),(8,4),(7,28),(6,16),(4,22),(2,20),(1,19),(0,18)] 25087968704 385971671 F F&&N [(25,26),(26,34),(25,32),(24,30),(7,10),(1,4)] 22548579669 117440967 F F))&&((N [(26,32),(25,31),(24,30)] 7516193223 117440967 F F&&N [(25,26),(29,35),(26,34),(25,32),(24,30),(7,10),(1,4)] 56908320117 654313959 F F)&&(N [(29,35),(26,32),(25,31),(24,30)] 41875933671 654313959 F F&&(F).all (fun a=>a==16515072||((B 4087)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n5:((((F).all (fun a=>a==1090785345||((B 4031)).contains a)&&(F).all (fun a=>a==1056964608||((B 4079)).contains a))&&(N [(0,32),(0,11),(2,34),(2,6),(3,33),(3,9),(4,8),(5,30),(12,14),(12,16),(12,17),(18,29),(20,24),(21,27),(22,26)] 31146233885 755161965 (B 3039) (B 4094)&&N [(6,0),(12,27),(12,9),(12,3),(9,14),(0,26),(0,8),(6,2),(3,13),(2,25),(0,7),(0,1)] 62415 234939278 (B 3967) (B 4093)))&&((N [(27,14),(24,17),(17,15),(15,26),(14,12),(13,25),(12,29),(2,1),(1,5),(5,9),(2,7),(1,6)] 184595136 637689894 (B 3965) (B 3966)&&N [(12,14),(2,6),(1,7),(0,8)] 29127 29127 (B 4093) (B 4094))&&(N [(8,2),(14,27),(2,26),(8,25),(2,13),(8,7),(7,1),(2,9),(1,12),(2,6),(1,0),(0,3)] 234881934 29127 (B 3967) (B 4094)&&((B 3965)).all (fun a=>((B 4093)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n6:(((((B 3965)).all (fun a=>((B 3967)).contains a)&&((B 3965)).all (fun a=>((B 4093)).contains a))&&(((B 3965)).all (fun a=>((B 3967)).contains a)&&N [(1,4),(6,24),(6,30),(7,28),(8,26),(8,32),(9,27),(9,33),(13,16),(25,34)] 31625170973 251720655 (B 3055) (B 3965)))&&((N [(25,24),(25,7),(26,8),(25,6),(24,34),(1,2),(8,32),(7,31),(6,28),(2,22),(1,20),(0,19)] 23997186048 117440967 (B 4087) (B 4094)&&N [(8,2),(8,7),(7,13),(13,25),(2,1),(1,9),(14,27),(13,3),(9,28),(8,22),(7,21),(3,20),(2,19),(1,16)] 511303680 234939278 (B 3071) (B 4093))&&(N [(2,8),(8,18),(20,0),(2,12),(20,6),(0,35),(18,34),(2,21),(2,3),(14,9),(9,33),(12,32),(0,19),(0,1),(9,13),(8,7),(7,23),(6,22),(3,17),(2,16),(1,11),(0,10)] 64440487680 3994575 (B 3071) (B 4094)&&N [(22,21),(23,29),(22,11),(21,17),(18,5),(17,27),(9,16),(12,3),(11,26),(9,14),(8,10),(6,2),(5,25),(2,7),(3,13),(2,4),(0,1)] 15179385 771943342 (B 3071) (B 4093))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n7:(((N [(11,28),(17,27),(17,5),(17,24),(10,9),(11,26),(10,8),(9,14),(8,6),(6,2),(5,25),(4,7),(2,13),(2,3),(0,1)] 956305017 637692326 (B 3071) (B 4093)&&N [(3,25),(3,0),(25,2),(0,27),(4,28),(5,24),(3,26),(2,29),(0,23),(4,22),(5,20),(3,19),(2,18),(5,9),(4,10),(3,1),(2,6),(1,8),(0,11)] 937164855 1023414141 (B 3071) (B 3071))&&(N [(25,27),(25,26),(27,34),(26,33),(25,32),(24,30),(19,22),(13,16),(1,4)] 31146233885 255651855 (B 3063) (B 3959)&&N [(27,25),(25,24),(25,5),(27,11),(27,17),(11,9),(25,29),(24,35),(17,7),(9,6),(11,4),(9,16),(4,1),(7,28),(6,34),(5,2),(4,8),(3,14),(2,0),(1,26),(0,32)] 989859579 56707206452 (B 3071) (B 4093)))&&((N [(0,15),(0,32),(0,11),(2,16),(2,9),(3,14),(3,34),(3,6),(4,8),(5,12),(5,33),(17,30),(18,29),(20,27),(21,24),(22,26)] 31146233885 755161965 (B 3067) (B 4094)&&N [(25,27),(25,26),(27,34),(26,33),(25,32),(24,30),(13,16),(7,10),(1,4)] 31138633565 251720655 (B 3069) (B 3965))&&(((B 3966)).all (fun a=>((B 4094)).contains a)&&((B 3966)).all (fun a=>((B 4094)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n8:(((N [(1,4),(7,10),(24,30),(25,34),(26,32),(29,35)] 56908320117 654313959 (B 3070) (B 3966)&&N [(17,27),(16,9),(9,11),(12,10),(12,3),(11,26),(10,8),(9,14),(8,6),(6,5),(6,2),(5,25),(2,7),(3,13),(2,4),(0,1)] 237177 234939278 (B 3071) (B 4093))&&(N [(6,0),(18,35),(0,34),(6,32),(24,30),(11,22),(18,29),(11,19),(7,10),(6,25),(5,20),(1,8),(1,4),(0,26)] 56922213749 664537575 (B 3071) (B 4093)&&N [(8,28),(8,2),(14,27),(8,24),(8,3),(9,16),(8,12),(4,7),(3,13),(2,25),(0,1)] 486658077 234939278 (B 3071) (B 4093)))&&((N [(3,0),(3,2),(0,5),(5,33),(2,32),(3,31),(0,30),(2,27),(0,24),(3,26),(5,29),(2,21),(2,12),(2,14),(12,17),(0,20),(3,19),(5,18),(2,13),(5,1),(3,9),(2,6),(1,8),(0,11)] 16110120975 755161965 (B 4063) (B 4094)&&N [(0,15),(0,26),(1,8),(2,3),(2,27),(2,24),(2,12),(2,14),(5,21),(6,13),(9,25),(11,19),(17,20),(18,29)] 255651855 755161965 (B 3575) (B 4094))&&(N [(15,14),(14,13),(15,0),(14,5),(13,2),(9,6),(6,11),(6,8),(6,7),(5,3),(3,24),(2,29),(0,26),(0,1)] 58254 620759397 (B 4091) (B 4094)&&N [(15,12),(15,0),(13,2),(12,5),(0,9),(9,24),(2,7),(7,26),(5,29),(5,3),(3,6),(2,1),(1,8),(0,11)] 45771 620759397 (B 4091) (B 4094))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n9:(((N [(2,12),(0,15),(3,14),(3,6),(2,9),(0,8)] 54093 54093 (B 4091) (B 4094)&&N [(14,13),(15,0),(14,24),(13,6),(0,9),(9,2),(6,26),(6,8),(6,7),(3,5),(2,29),(0,11),(0,1)] 58254 620759397 (B 3583) (B 4094))&&(N [(15,13),(15,0),(13,6),(12,24),(9,5),(5,7),(7,11),(6,29),(5,3),(3,2),(2,1),(1,8),(0,26)] 45771 620759397 (B 3583) (B 4094)&&N [(12,6),(6,3),(0,15),(6,9),(3,2),(2,14),(0,8)] 54093 54093 (B 3583) (B 4094)))&&((N [(25,6),(6,5),(6,11),(5,29),(17,21),(6,9),(12,27),(11,20),(9,19),(5,18),(6,13),(5,1),(3,14),(1,8),(0,26)] 255651855 755161965 (B 3839) (B 4094)&&N [(20,5),(5,29),(11,19),(6,25),(5,18),(1,8),(0,26)] 119275975 654313959 (B 3837) (B 3966))&&(N [(8,6),(8,7),(7,1),(6,26),(2,25),(1,20),(0,19)] 102236544 455 F F&&N [(8,14),(2,6),(8,0),(0,12),(14,26),(6,25),(12,24),(8,7),(7,1),(6,13),(2,20),(1,19),(0,18)] 119275968 29127 (B 3967) (B 4094))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma k6:(((((B 3959)).all (fun a=>((B 3967)).contains a)&&N [(29,35),(26,32),(25,31),(24,30)] 41886157248 664537536 (B 3959) (B 3959))&&(N [(8,14),(2,6),(8,0),(0,12),(14,32),(6,31),(12,30),(8,7),(7,1),(6,13),(2,20),(1,19),(0,18)] 7518028224 29127 (B 3967) (B 4094)&&N [(7,8),(1,2),(8,28),(7,26),(6,25),(2,22),(1,20),(0,19)] 374865920 455 F F))&&((N [(29,35),(26,32),(25,31)] 40812153216 647498112 (B 3959) (B 3959)&&((B 3959)).all (fun a=>((B 4087)).contains a))&&(((B 3959)).all (fun a=>((B 3967)).contains a)&&N [(12,11),(17,27),(12,6),(12,9),(12,3),(11,26),(9,14),(6,5),(6,8),(6,2),(5,25),(3,13),(2,0),(0,7),(0,1)] 178923 234939278 (B 3967) (B 4093))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o2:(((N [(20,14),(20,8),(14,2),(2,18),(8,12),(20,6),(18,29),(8,21),(14,9),(9,3),(12,27),(0,19),(9,13),(8,7),(7,1),(6,26),(3,25),(2,23),(1,17),(0,11)] 784001920 3994575 (B 3967) (B 4094)&&N [(20,14),(20,8),(14,2),(2,18),(8,12),(20,6),(18,35),(8,21),(14,9),(9,3),(12,33),(0,19),(9,13),(8,7),(7,1),(6,32),(3,31),(2,23),(1,17),(0,11)] 49404373888 3994575 (B 3967) (B 4094))&&(N [(18,35),(0,32),(6,31),(24,30),(18,29),(11,19),(6,25),(5,20),(1,8),(0,26)] 41886157287 664537575 (B 3967) (B 4093)&&N [(18,29),(11,19),(6,25),(5,20),(1,8),(0,26)] 664537575 664537575 (B 3967) (B 4093)))&&((N [(12,17),(18,23),(24,29),(30,35)] 33814343680 67628687360 (B 4023) (B 2039)&&N [(29,35),(27,33),(26,32),(25,31),(24,30)] 50478382063 801045487 (B 4087) (B 4087))&&(N [(25,27),(25,26),(29,35),(27,34),(26,33),(25,32),(24,30),(19,22),(13,16),(7,10),(1,4)] 65514495869 801045487 (B 4087) (B 4087)&&N [(26,24),(25,27),(25,7),(27,34),(26,8),(25,6),(24,9),(1,0),(0,3),(9,32),(8,31),(7,30),(6,28),(3,22),(2,20),(1,19),(0,18)] 25087967232 251659215 (B 4087) (B 4094))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o4:(((N [(5,23),(3,21),(1,19)] 715827840 704817834 (B 4087) (B 4094)&&N [(27,26),(26,24),(27,33),(26,32),(24,34),(12,16),(0,4)] 218157069 30064885788 (B 4015) (B 3039))&&(N [(9,14),(3,12),(2,6)] 54093 54093 (B 4031) (B 4094)&&N [(15,8),(9,27),(8,26),(3,24),(3,6),(2,12)] 218157069 54093 (B 4031) (B 4094)))&&((N [(5,0),(0,6),(6,17),(5,15),(2,14),(0,9)] 183040 2405 F F&&N [(12,17),(15,14),(17,27),(15,0),(14,3),(3,5),(12,2),(5,26),(2,25),(0,24),(3,13),(5,1),(3,6),(2,9),(1,11),(0,8)] 251719695 187245 F F)&&(((B 4031)).all (fun a=>a==1056964608||((B 4015)).contains a)&&(F).all (fun a=>a==8726282760||((B 3583)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o6:((((F).all (fun a=>a==1090785345||((B 4031)).contains a)&&N [(27,33),(26,32),(25,31),(24,30)] 16106189775 251720655 F F)&&(N [(29,35),(27,33),(26,32),(25,31),(5,23),(3,21),(2,20),(1,19)] 49404373888 771943342 (B 4093) (B 4093)&&N [(12,14),(14,35),(13,34),(12,30),(0,11),(1,10),(2,6),(1,7),(2,5),(1,4),(0,8)] 52613352561 29127 (B 4093) (B 4094)))&&((N [(18,20),(20,29),(19,28),(18,24),(0,11),(1,10),(2,6),(1,7),(2,5),(1,4),(0,8)] 822086769 1835463 (B 4093) (B 4094)&&N [(29,35),(26,32),(25,31),(24,30)] 41886157287 664537575 (B 4093) (B 4093))&&(N [(25,27),(25,26),(27,34),(26,33),(25,32),(24,30),(13,16),(7,10),(1,4)] 31138633565 251720655 F F&&N [(27,26),(26,24),(27,9),(26,8),(25,34),(24,6),(6,13),(13,33),(9,32),(8,30),(7,28),(6,16),(1,4)] 31625170973 251720655 F F)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o8:(((N [(25,27),(27,26),(26,24),(27,9),(26,8),(25,6),(24,34),(6,13),(13,12),(12,33),(9,32),(8,31),(7,28),(6,16),(1,0),(0,4)] 32715694110 251720655 F F&&N [(6,0),(6,24),(0,34),(24,32),(6,8),(8,2),(1,26),(2,9),(1,3),(0,27),(9,31),(8,4),(7,28),(6,22),(4,20),(3,19),(2,16),(1,14),(0,13)] 23997277568 520095711 F F)&&(N [(20,19),(19,21),(21,29),(20,28),(19,27),(18,24),(14,17),(13,16),(8,11),(7,10),(2,5),(1,4)] 956538489 3994575 F F&&((B 2031)).all (fun a=>((B 4079)).contains a)))&&((!g4 4635266451 A0&&((B 2045)).all (fun a=>((B 4093)).contains a))&&(((B 2045)).all (fun a=>((B 4093)).contains a)&&((B 2045)).all (fun a=>((B 4093)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o9:(((((B 2045)).all (fun a=>((B 4093)).contains a)&&((B 2045)).all (fun a=>((B 4093)).contains a))&&(((B 2045)).all (fun a=>((B 4093)).contains a)&&((B 2045)).all (fun a=>((B 4093)).contains a)))&&((((B 2046)).all (fun a=>((B 4094)).contains a)&&!g4 4635266451 A3)&&(((B 3063)).all (fun a=>((B 4087)).contains a)&&((B 3063)).all (fun a=>((B 3071)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p0:(((((B 3063)).all (fun a=>((B 3071)).contains a)&&((B 3063)).all (fun a=>((B 3071)).contains a))&&(((B 3063)).all (fun a=>((B 3071)).contains a)&&((B 3063)).all (fun a=>((B 3071)).contains a)))&&((((B 3551)).all (fun a=>((B 4063)).contains a)&&((B 3567)).all (fun a=>((B 4079)).contains a))&&(((B 3579)).all (fun a=>((B 4091)).contains a)&&((B 3581)).all (fun a=>((B 3583)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p3:(((((B 3582)).all (fun a=>((B 4094)).contains a)&&((B 3807)).all (fun a=>((B 4063)).contains a))&&(((B 3823)).all (fun a=>((B 4079)).contains a)&&((B 3831)).all (fun a=>((B 3839)).contains a)))&&((((B 3835)).all (fun a=>((B 3839)).contains a)&&((B 3838)).all (fun a=>((B 4094)).contains a))&&(((B 3935)).all (fun a=>((B 4063)).contains a)&&((B 3951)).all (fun a=>((B 4079)).contains a))))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p4:(((((B 3963)).all (fun a=>((B 4091)).contains a)&&((B 3999)).all (fun a=>((B 4063)).contains a))&&(((B 4015)).all (fun a=>((B 4079)).contains a)&&((B 4027)).all (fun a=>((B 4091)).contains a)))&&((((B 4029)).all (fun a=>((B 4031)).contains a)&&((B 4030)).all (fun a=>((B 4094)).contains a))&&(!g4 4635266451 A4&&!g4 4635266451 A5)))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qs:b8.all (qn 3)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qt:f8.all (qo 4)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qu:qx.all (qp 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qv:qy.all (qq 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qw:qz.all (qr 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vY:xJ.all (uM 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vZ:xK.all (uN 3)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wB:xL.all (uO 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wC:xM.all (uQ 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wD:xN.all (uR 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wE:xO.all (uS 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wF:xP.all (uT 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wG:xQ.all (uU 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wH:xR.all (uV 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wI:xS.all (uW 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wJ:xT.all (uX 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wK:xU.all (uY 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wL:xV.all (uZ 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wM:xW.all (vA 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wN:xX.all (vB 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wO:xY.all (vC 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wP:xZ.all (vD 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wQ:yA.all (vE 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zf:Zn.all (Yn 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zg:Zo.all (Yo 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zh:Zp.all (Yp 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zi:Zq.all (Yq 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wR:yB.all (vF 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wS:yC.all (vG 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wT:yD.all (vH 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wU:yE.all (vI 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wV:yF.all (vJ 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wW:yG.all (vK 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wX:yH.all (vL 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wY:yI.all (vM 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wZ:yJ.all (vN 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zj:Zr.all (Yr 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zk:Zs.all (Ys 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zl:Zt.all (Yt 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xA:yK.all (vO 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xB:yL.all (vQ 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xC:yM.all (vR 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xD:yN.all (vS 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xE:yO.all (vT 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xF:yP.all (vU 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xG:yQ.all (vV 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xH:yR.all (vW 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xI:yS.all (vX 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iO:kO.all (gD 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iP:kP.all (gE 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iQ:kQ.all (gF 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iR:kR.all (gG 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iS:kS.all (gH 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iT:kT.all (gI 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iU:kU.all (gJ 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iV:kV.all (gK 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sh:Te.all (Rj 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Si:Tf.all (Rk 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sj:Tg.all (Rl 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sk:Th.all (Rm 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sl:Ti.all (Rn 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sm:Tj.all (Ro 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pc:(z9.take 10).all (z8 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pd:(z9.drop 10).all (z8 10)=true:=by decide +kernel
lemma Sn:z9.all (z8 10)=true:=z6 z9 (z8 10) 10 Pc Pd
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iW:kW.all (gL 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iX:kX.all (gM 4)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iY:kY.all (gN 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iZ:kZ.all (gO 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jA:lA.all (gP 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jB:lB.all (gQ 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jC:lC.all (gR 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jD:lD.all (gS 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jE:lE.all (gT 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jF:lF.all (gU 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jG:lG.all (gV 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jH:lH.all (gW 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jI:lI.all (gX 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jJ:lJ.all (gY 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jK:lK.all (gZ 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jL:lL.all (hB 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma So:Tk.all (Rp 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sp:Tl.all (Rq 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sq:Tm.all (Rr 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM:lM.all (hC 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jN:lN.all (hE 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jO:lO.all (hG 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jP:lP.all (hH 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jQ:lQ.all (hI 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jR:lR.all (hJ 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jS:lS.all (hO 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jT:lT.all (hQ 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sr:Tn.all (Rs 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ss:To.all (Rt 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Su:Tp.all (Ru 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sv:Tq.all (Rv 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jU:lU.all (hU 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jV:lV.all (hV 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jW:lW.all (hW 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jX:lX.all (hX 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jY:lY.all (hY 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sw:Tr.all (Rw 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sx:Ts.all (Rx 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sy:Tt.all (Ry 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sz:Tu.all (Rz 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jZ:lZ.all (hZ 6)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kA:mA.all (iA 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kB:mB.all (iB 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kC:mC.all (iC 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kD:mD.all (iD 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kE:mE.all (iE 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kF:mF.all (iF 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kG:mG.all (iG 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kH:mH.all (iH 7)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kI:mI.all (iI 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kJ:mJ.all (iJ 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kK:mK.all (iK 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kL:mL.all (iL 5)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ta:Tv.all (Sa 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tb:Tw.all (Sb 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tc:Tx.all (Sc 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Td:Ty.all (Sd 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kM:mM.all (iM 8)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kN:mN.all (iN 7)=true:=by decide +kernel
lemma Px:Q9.all (fun s=>!Y 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 9150170671482912 12 s.ls s.pz s.ws)=true:=by decide +kernel
lemma Yw:Q9.all (fun s=>!Y 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 9150170671482912 12 s.ls s.pz s.ws)=true:=Px
lemma Yx:(let inpw:=Vl;if a2 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 2513169434916 13 inpw then !Y 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 13 0 (Nat.sub 2513169434916 (V inpw)) inpw else true)=true:=by decide +kernel
lemma Py:(v0.take 12).all u0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pz:((v0.drop 12).take 12).all u0=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qa:(v0.drop 24).all u0=true:=by decide +kernel
lemma Yy:v0.all u0=true:=(z6 v0 u0 12 Py (E1 v0 u0 12 12 Pz Qa))
lemma Yz:(let inpw:=Vm;if a2 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 2513169434982 13 inpw then !Y 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 13 0 (Nat.sub 2513169434982 (V inpw)) inpw else true)=true:=by decide +kernel
lemma Za:(let inpw:=Q5;if a2 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 9150170671482912 10293942005680485 13 inpw then !Y 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 9150170671482912 13 0 (Nat.sub 10293942005680485 (V inpw)) inpw else true)=true:=by decide +kernel
lemma Zb:(let inpw:=Q6;if a2 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 9150170671482912 10861290005350757 13 inpw then !Y 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 9150170671482912 13 0 (Nat.sub 10861290005350757 (V inpw)) inpw else true)=true:=by decide +kernel
lemma Qb:(A6.take 12).all y4=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qc:(A6.drop 12).all y4=true:=by decide +kernel
lemma Zc:A6.all y4=true:=(z6 A6 y4 12 Qb Qc)
lemma Zd:(let inpw:=Vn;if a2 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 9150170671482912 10293942005418275 13 inpw then !Y 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 9150170671482912 13 0 (Nat.sub 10293942005418275 (V inpw)) inpw else true)=true:=by decide +kernel
lemma Qd:(q5.take 12).all l7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qe:((q5.drop 12).take 12).all l7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qf:((q5.drop 24).take 12).all l7=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qg:(q5.drop 36).all l7=true:=by decide +kernel
lemma Ze:q5.all l7=true:=(z6 q5 l7 12 Qd (E1 q5 l7 12 12 Qe (E1 q5 l7 24 12 Qf Qg)))
lemma s0:H 455 F 3:=a8 qi T qs
lemma s1:H 29127 F 4:=a8 qj (G s0 T) qt
lemma e7:H 587204835 F 4:=O (k:=4) (k':=4) (M':=29127) (A':=F) [(14,29),(13,25),(12,24),(8,11),(2,5)] (Z (a9 k8)) (by decide) s1
lemma y2:H 596379875 (B 4079) 6:=a8 qk (G (a6 4079 (a5 e7)) T) qu
lemma q10:H 37590141155 (B 4063) 6:=O (k:=6) (k':=6) (M':=596379875) (A':=(B 4079)) [(29,35),(25,31),(24,30)] (a1 (a9 k8)) (by decide) y2
lemma q11:H 869216307 (B 2031) 6:=a8 ql T qv
lemma q12:H 55629843648 (B 2015) 6:=O (k:=6) (k':=6) (M':=869216307) (A':=(B 2031)) [(29,17),(29,24),(5,0),(23,18),(24,12),(23,25),(18,13),(17,35),(0,34),(13,31),(12,30),(5,28),(1,22),(0,16),(5,11),(4,10),(1,7),(0,6)] (Z (b3 k8)) (by decide) q11
lemma q13:H 55629840435 (B 2015) 6:=a8 qm T qw
lemma Dk:H 53435436145 (B 4063) 6:=O (k:=6) (k':=6) (M':=596379875) (A':=(B 4079)) [(29,25),(29,23),(24,19),(25,35),(24,18),(23,34),(19,30),(18,28),(7,10),(1,4)] (a1 (b3 k8)) (by decide) y2
lemma q14:H 52626197617 (B 4063) 6:=O (k:=6) (k':=6) (M':=596379875) (A':=(B 4079)) [(29,35),(25,34),(24,30),(19,22),(7,10),(1,4)] (Z (b4 k8)) (by decide) y2
lemma yT:H 55629843699 (B 2015) 9:=j9 Qo tC (G (b6 (a1 (b4 k8)) q10) (G q12 (G q13 (G (b6 (Z (b2 k8)) Dk) (G (b6 (a1 (b2 k8)) q14) T))))) vY
lemma f2:H 2405 F 3:=a8 tD T vZ
lemma B8:H 117440519 F 3:=O (k:=3) (k':=3) (M':=2405) (A':=F) [(0,5),(5,26),(0,25),(2,24),(5,1),(2,6),(1,11),(0,8)] (Z (a9 p6)) (by decide) f2
lemma k3:H 117440967 F 5:=a8 tE (G B8 T) wB
lemma B9:H 234881934 F 4:=O (k:=4) (k':=4) (M':=29127) (A':=F) [(8,2),(14,27),(2,26),(8,25),(2,13),(8,7),(7,1),(2,9),(1,12),(2,6),(1,0),(0,3)] (a1 (a9 p6)) (by decide) s1
lemma l5:H 251659215 F 6:=a8 tF (G k3 (G B9 T)) wC
lemma G5:H 58888028214 F 6:=O (k:=6) (k':=6) (M':=251659215) (A':=F) [(25,26),(26,24),(25,9),(25,7),(27,35),(26,8),(25,6),(24,34),(9,32),(8,31),(7,29),(6,28),(3,5),(1,0),(0,4)] (Z (b3 p6)) (by decide) l5
lemma Cp:H 58902183936 F 6:=O (k:=6) (k':=6) (M':=251659215) (A':=F) [(25,26),(26,24),(25,9),(25,7),(27,35),(26,8),(25,6),(24,34),(1,2),(9,32),(8,31),(7,29),(6,28),(3,23),(2,22),(1,20),(0,19)] (a1 (b3 p6)) (by decide) l5
lemma q7:H 620759397 (B 4094) 6:=a8 tG (G (a6 4094 (a5 f2)) T) wD
lemma G6:H 754977645 (B 4094) 6:=a8 tH (G q7 T) wE
lemma yU:H 41886154791 (B 4063) 6:=O (k:=6) (k':=6) (M':=754977645) (A':=(B 4094)) [(3,2),(2,35),(0,32),(3,31),(5,30),(0,27),(5,24),(3,26),(2,29),(0,23),(5,20),(3,19),(2,18),(5,9),(3,1),(2,6),(1,8),(0,11)] (Z (b4 p6)) (by decide) G6
lemma yV:H 56922210357 (B 4063) 6:=O (k:=6) (k':=6) (M':=754977645) (A':=(B 4094)) [(3,2),(3,0),(3,5),(2,35),(0,34),(5,32),(3,30),(0,27),(5,26),(3,24),(2,29),(0,23),(5,22),(3,20),(2,18),(5,9),(3,8),(3,4),(2,6),(0,11)] (a1 (b4 p6)) (by decide) G6
lemma yW:H 59992965175 (B 2015) 9:=a8 tI (G (a6 2015 (a5 G5)) (G (a6 2015 (a5 Cp)) (G (b6 (Z (b2 p6)) yU) (G (b6 (a1 (b2 p6)) yV) T)))) wF
lemma G7:H 57797509173 F 6:=O (k:=6) (k':=6) (M':=251659215) (A':=F) [(26,24),(24,9),(24,7),(27,35),(26,8),(25,34),(24,6),(9,32),(8,30),(7,29),(6,28),(3,5),(1,4)] (Z (a9 p7)) (by decide) l5
lemma Cq:H 45067 F 3:=O (k:=3) (k':=3) (M':=2405) (A':=F) [(0,5),(5,2),(2,15),(0,13),(5,12),(5,3),(3,6),(2,1),(1,11),(0,8)] (a1 (a9 p7)) (by decide) f2
lemma d8:H 45771 F 5:=a8 tJ (G Cq T) wG
lemma G8:H 39728449893 F 5:=O (k:=5) (k':=5) (M':=45771) (A':=F) [(6,9),(9,35),(7,32),(6,30),(9,0),(9,11),(7,1),(7,8),(6,3),(3,12),(3,5),(1,13),(1,2),(0,15)] (Z (b3 p7)) (by decide) d8
lemma yX:H 57797512565 (B 2015) 8:=a8 tK (G (b6 (Z (b2 k8)) Dk) (G (a6 2015 (a5 G7)) (G (a6 2015 (a5 G8)) T))) wH
lemma yY:H 59978550775 (B 2015) 9:=a8 tL (G yX T) wI
lemma yZ:H 119275527 (B 4079) 6:=O (k:=6) (k':=6) (M':=620759397) (A':=(B 4094)) [(25,2),(0,5),(0,24),(5,26),(2,29),(0,20),(5,19),(2,18),(5,1),(2,6),(1,8),(0,11)] (a1 (b3 p7)) (by decide) q7
lemma Cr:H 119275975 (B 4079) 7:=a8 tM (G yZ T) wJ
lemma zA:H 664535079 (B 4079) 6:=O (k:=6) (k':=6) (M':=754977645) (A':=(B 4094)) [(3,25),(3,0),(25,2),(0,27),(5,24),(3,26),(2,29),(0,23),(5,20),(3,19),(2,18),(5,9),(3,1),(2,6),(1,8),(0,11)] (Z (b4 p7)) (by decide) G6
lemma t7:H 620759397 F 5:=O (k:=5) (k':=5) (M':=45771) (A':=F) [(6,9),(9,29),(7,26),(6,24),(9,0),(9,11),(7,1),(7,8),(6,3),(3,12),(3,5),(1,13),(1,2),(0,15)] (a1 (b4 p7)) (by decide) d8
lemma G9:H 664537575 (B 4079) 8:=a8 tN (G Cr (G y2 (G zA (G (a6 4079 (a5 t7)) T)))) wK
lemma zB:H 41886157287 (B 4063) 8:=O (k:=8) (k':=8) (M':=664537575) (A':=(B 4079)) [(29,35),(26,32),(25,31),(24,30)] (Z (b2 p7)) (by decide) G9
lemma zC:H 56922213749 (B 4063) 8:=O (k:=8) (k':=8) (M':=664537575) (A':=(B 4079)) [(25,26),(29,35),(26,34),(25,32),(24,30),(19,22),(7,10),(1,4)] (a1 (b2 p7)) (by decide) G9
lemma zD:H 59992968695 (B 2015) 11:=j9 Qp tO (G yT (G yW (G yY (G (b6 (Z (a9 p8)) zB) (G (b6 (a1 (a9 p8)) zC) (G (a6 2015 (a5 Cp)) (G (a6 2015 (a5 G5)) T))))))) wL
lemma Cs:H 170601 (B 2046) 7:=a8 tP T wM
lemma zE:H 218157069 (B 3582) 7:=O (k:=7) (k':=7) (M':=170601) (A':=(B 2046)) [(17,27),(15,11),(12,9),(12,6),(11,26),(9,24),(6,14),(2,5),(2,3)] (Z (b3 p8)) (by decide) Cs
lemma zF:H 620759397 (B 4030) 7:=a8 tQ (G (a6 4030 (a5 f2)) T) wN
lemma j7:H 54093 (B 4094) 5:=a8 tR T wO
lemma Ct:H 218157069 (B 4094) 5:=O (k:=5) (k':=5) (M':=54093) (A':=(B 4094)) [(9,27),(8,26),(6,24)] (a1 (b3 p8)) (by decide) j7
lemma x8:H 755159085 (B 4094) 6:=a8 tS (G Ct T) wP
lemma Cu:H 170601 (B 4094) 5:=O (k:=5) (k':=5) (M':=54093) (A':=(B 4094)) [(9,17),(8,15),(9,14),(8,11),(6,12),(3,2),(2,5)] (Z (b4 p8)) (by decide) j7
lemma zG:H 187245 (B 4094) 6:=a8 tT (G Cu (G j7 (G (a6 4094 (a5 f2)) T))) wQ
lemma bS:U 755161965 (B 3582) 9 []:=e4 cF (G zE T) Zf
lemma bT:U 755161965 (B 2046) 9 [8726282760]:=e4 cG (G Cs T) Zg
lemma bU:U 755161965 (B 4030) 9 [34905131040,8726282760]:=e4 cH (G zF T) Zh
lemma bV:U 755161965 (B 4094) 9 [1090785345,34905131040,8726282760]:=l6 Ks cI (G q7 (G j7 (G Ct (G x8 (G zG (G Cu T)))))) Zi
lemma bW:U 755161965 (B 4094) 9 [34905131040,8726282760]:=e5 1090785345 (a1 (b4 p8)) bU bV
lemma bX:U 755161965 (B 4094) 9 [8726282760]:=e5 34905131040 (Z (b2 p8)) bT bW
lemma bY:U 755161965 (B 4094) 9 []:=e5 8726282760 (a1 (b2 p8)) bS bX
lemma i2:H 755161965 (B 4094) 9:=j8 bY
lemma v6:H 255651855 (B 4079) 9:=O (k:=9) (k':=9) (M':=755161965) (A':=(B 4094)) [(25,3),(3,0),(25,2),(0,5),(2,27),(0,24),(3,26),(5,29),(2,21),(2,12),(2,14),(12,17),(0,20),(3,19),(5,18),(2,13),(5,1),(3,9),(2,6),(1,8),(0,11)] (Z (a9 p9)) (by decide) i2
lemma v7:H 2928651 F 5:=O (k:=5) (k':=5) (M':=45771) (A':=F) [(9,21),(7,19),(6,18)] (a1 (a9 p9)) (by decide) d8
lemma Cv:H 3993615 (B 4094) 6:=a8 tU (G (a6 4094 (a5 v7)) T) wR
lemma zH:H 3461965 (B 4094) 6:=a8 tV (G j7 T) wS
lemma x9:H 1835463 (B 4094) 5:=a8 tW (G (a6 4094 (a5 s0)) T) wT
lemma y0:H 58254 F 5:=O (k:=5) (k':=5) (M':=45771) (A':=F) [(12,14),(0,8),(3,9),(0,6),(1,7),(0,2)] (Z (b3 p9)) (by decide) d8
lemma q8:H 29127 (B 4094) 5:=a8 tX (G (a6 4094 (a5 s0)) T) wU
lemma t8:H 3994575 (B 4094) 8:=a8 tY (G Cv (G zH (G x9 (G (a6 4094 (a5 y0)) (G q8 (G (a6 4094 (a5 d8)) T)))))) wV
lemma zI:H 771943342 (B 3967) 8:=O (k:=8) (k':=8) (M':=3994575) (A':=(B 4094)) [(20,14),(8,2),(14,29),(20,27),(2,26),(8,25),(14,21),(14,9),(9,3),(3,17),(2,19),(9,13),(8,7),(7,1),(2,11),(1,18),(3,12),(2,6),(1,0),(0,5)] (a1 (b3 p9)) (by decide) t8
lemma zJ:H 771943342 (B 3839) 8:=O (k:=8) (k':=8) (M':=3994575) (A':=(B 4094)) [(18,12),(18,0),(18,6),(12,29),(0,27),(6,26),(18,25),(12,21),(12,17),(6,19),(9,13),(6,11),(0,20),(3,14),(1,8),(0,5)] (Z (b4 p9)) (by decide) t8
lemma Cw:H 233016 F 5:=O (k:=5) (k':=5) (M':=45771) (A':=F) [(12,13),(13,17),(12,16),(0,11),(1,10),(1,6),(0,7),(3,9),(1,5),(0,4)] (a1 (b4 p9)) (by decide) d8
lemma H0:H 939757056 F 5:=O (k:=5) (k':=5) (M':=45771) (A':=F) [(6,7),(7,9),(6,12),(9,13),(13,29),(12,28),(0,1),(9,3),(7,27),(6,17),(3,16),(1,11),(0,10)] (Z (b2 p9)) (by decide) d8
lemma C0:H 62415 F 6:=a8 tZ (G y0 (G d8 T)) wW
lemma zK:H 3728256 F 5:=O (k:=5) (k':=5) (M':=45771) (A':=F) [(9,7),(7,12),(12,21),(9,3),(7,1),(6,20),(3,19),(1,14),(0,8)] (a1 (b2 p9)) (by decide) d8
lemma C1:H 3994575 F 7:=a8 uA (G C0 (G zK (G v7 T))) wX
lemma zL:H 771943342 F 7:=O (k:=7) (k':=7) (M':=3994575) (A':=F) [(20,14),(8,2),(14,29),(20,27),(2,26),(8,25),(14,21),(14,9),(9,3),(3,17),(2,19),(9,13),(8,7),(7,1),(2,11),(1,18),(3,12),(2,6),(1,0),(0,5)] (Z (a9 q0)) (by decide) C1
lemma zM:H 469876764 F 5:=O (k:=5) (k':=5) (M':=45771) (A':=F) [(3,0),(1,13),(0,12),(13,28),(12,27),(3,26),(1,16),(0,14),(1,7),(3,9),(0,6),(1,4),(0,2)] (a1 (a9 q0)) (by decide) d8
lemma v8:H 771754926 F 5:=a8 uB (G B9 T) wY
lemma zN:H 1040191422 F 6:=a8 uC (G v8 T) wZ
lemma Cx:H 369188886 F 4:=O (k:=4) (k':=4) (M':=29127) (A':=F) [(7,6),(6,13),(13,12),(12,28),(8,26),(7,25),(6,16),(1,0),(0,4)] (Z (b3 q0)) (by decide) s1
lemma C2:H 436315776 F 5:=O (k:=5) (k':=5) (M':=45771) (A':=F) [(9,6),(7,13),(13,12),(12,28),(7,1),(9,3),(7,0),(6,27),(3,25),(1,16),(0,10)] (a1 (b3 q0)) (by decide) d8
lemma zO:H 436314138 F 5:=O (k:=5) (k':=5) (M':=45771) (A':=F) [(7,6),(6,13),(13,12),(12,28),(9,27),(7,25),(6,16),(1,0),(0,4)] (Z (b4 q0)) (by decide) d8
lemma Cy:H 116508 F 5:=O (k:=5) (k':=5) (M':=45771) (A':=F) [(13,16),(12,14),(1,10),(0,8),(1,7),(3,9),(0,6),(1,4),(0,2)] (a1 (b4 q0)) (by decide) d8
lemma bZ:U 1040445374 (B 3967) 9 []:=e4 cJ (G zI T) Zj
lemma cA:U 1040445374 (B 3839) 9 [2181570690]:=e4 cK (G zJ T) Zk
lemma cB:U 1040445374 F 9 [4363141380,2181570690]:=l6 Kt cL (G Cw (G H0 (G zL (G zM (G zN (G Cx (G C2 (G zO (G Cy (G B9 T)))))))))) Zl
lemma cC:U 1040445374 F 9 [2181570690]:=e5 4363141380 (Z (b2 q0)) cA cB
lemma cD:U 1040445374 F 9 []:=e5 2181570690 (a1 (b2 q0)) bZ cC
lemma C3:H 1040445374 F 9:=j8 cD
lemma C4:H 1056698240 F 9:=O (k:=9) (k':=9) (M':=1040445374) (A':=F) [(5,23),(4,22),(3,21),(2,20),(1,19)] (Z (a9 q1)) (by decide) C3
lemma zP:H 56706990132 F 4:=O (k:=4) (k':=4) (M':=29127) (A':=F) [(12,6),(12,0),(0,13),(6,1),(1,35),(13,34),(12,32),(0,29),(7,28),(6,26),(1,14),(0,8),(1,5),(0,4)] (a1 (a9 q1)) (by decide) s1
lemma zQ:H 57797512565 (B 2031) 8:=k4 uD (G (a6 2031 (a5 G7)) (G (a6 2031 (a5 t7)) (G (a6 2031 (a5 zP)) T))) xA
lemma Cz:H 419532825 F 5:=O (k:=5) (k':=5) (M':=45771) (A':=F) [(7,6),(6,13),(13,28),(9,27),(7,24),(6,16),(1,4)] (Z (b3 q1)) (by decide) d8
lemma Da:H 453097179 F 7:=a8 uE (G Cz (G C2 (G d8 T))) xB
lemma H1:H 988524160 F 7:=O (k:=7) (k':=7) (M':=453097179) (A':=F) [(24,29),(6,10),(10,9),(9,7),(7,12),(12,23),(10,4),(9,3),(7,1),(6,22),(4,21),(3,19),(1,17),(0,11)] (a1 (b3 q1)) (by decide) Da
lemma zR:H 988524218 (B 4079) 8:=a8 uF (G (a6 4079 (a5 H1)) T) xC
lemma zS:H 460175067 (B 4079) 8:=O (k:=8) (k':=8) (M':=988524218) (A':=(B 4079)) [(24,29),(18,23),(12,17),(6,5),(5,0),(4,10),(3,9),(1,7),(0,11)] (Z (b4 q1)) (by decide) zR
lemma zT:H 419532825 (B 3583) 6:=O (k:=6) (k':=6) (M':=620759397) (A':=(B 4094)) [(28,11),(5,27),(11,29),(11,6),(5,0),(6,24),(11,16),(5,15),(6,12),(5,4),(4,8),(2,3),(0,26)] (a1 (b4 q1)) (by decide) q7
lemma H2:H 234939264 F 5:=O (k:=5) (k':=5) (M':=45771) (A':=F) [(9,7),(9,6),(7,13),(13,12),(12,27),(9,3),(7,1),(7,0),(6,26),(3,25),(1,14),(0,8)] (Z (b2 q1)) (by decide) d8
lemma zU:H 201376512 F 3:=O (k:=3) (k':=3) (M':=2405) (A':=F) [(5,11),(5,0),(0,6),(11,27),(0,2),(6,26),(5,15),(2,14),(0,9)] (a1 (b2 q1)) (by decide) f2
lemma zV:H 41610 F 3:=O (k:=3) (k':=3) (M':=2405) (A':=F) [(0,6),(6,15),(6,5),(0,13),(5,11),(6,9),(5,7),(2,3),(0,8),(0,1)] (Z (a9 q2)) (by decide) f2
lemma t9:H 234939278 (B 4093) 7:=a8 uG (G (a6 4093 (a5 H2)) (G (a6 4093 (a5 y0)) (G (a6 4093 (a5 B9)) (G (a6 4093 (a5 zU)) (G (a6 4093 (a5 zV)) T))))) xD
lemma zW:H 100663686 F 3:=O (k:=3) (k':=3) (M':=455) (A':=F) [(8,2),(8,7),(7,1),(2,26),(2,6),(1,0),(0,25)] (a1 (a9 q2)) (by decide) s0
lemma H3:H 637692326 (B 4093) 6:=a8 uH (G (a6 4093 (a5 zW)) T) xE
lemma zX:H 738380544 F 5:=O (k:=5) (k':=5) (M':=45771) (A':=F) [(6,9),(6,12),(9,13),(13,29),(12,27),(9,3),(0,1),(7,26),(6,17),(3,14),(1,11),(0,8)] (Z (b3 q2)) (by decide) d8
lemma Db:H 174762 F 5:=O (k:=5) (k':=5) (M':=45771) (A':=F) [(12,17),(0,11),(0,6),(3,9),(1,7),(0,5)] (a1 (b3 q2)) (by decide) d8
lemma v9:H 771943342 (B 4093) 8:=a8 uI (G t9 (G H3 (G (a6 4093 (a5 zX)) (G (a6 4093 (a5 Db)) (G (a6 4093 (a5 v8)) T))))) xF
lemma zY:H 956538489 (B 3071) 8:=O (k:=8) (k':=8) (M':=771943342) (A':=(B 4093)) [(11,28),(24,5),(17,27),(9,16),(12,3),(11,26),(9,14),(8,10),(6,2),(5,25),(2,7),(3,13),(2,4),(0,1)] (Z (b4 q2)) (by decide) v9
lemma zZ:H 6389784 F 3:=O (k:=3) (k':=3) (M':=2405) (A':=F) [(5,0),(11,22),(0,21),(6,16),(5,15),(0,8),(0,2),(2,4),(0,3)] (a1 (b4 q2)) (by decide) f2
lemma Dc:H 2662410 F 3:=O (k:=3) (k':=3) (M':=2405) (A':=F) [(5,11),(5,0),(5,6),(11,21),(0,19),(6,15),(5,13),(2,3),(0,8),(0,1)] (Z (b2 q2)) (by decide) f2
lemma Dd:H 3993615 F 5:=a8 uJ (G v7 T) xG
lemma qa:H 973316154 F 5:=O (k:=5) (k':=5) (M':=3993615) (A':=F) [(20,19),(19,21),(21,29),(20,28),(19,27),(18,25),(14,17),(13,12),(12,16),(2,5),(1,0),(0,4)] (a1 (b2 q2)) (by decide) Dd
lemma qb:H 988520506 F 6:=a8 uK (G zZ (G Dc (G qa T))) xH
lemma qc:H 460175040 F 6:=O (k:=6) (k':=6) (M':=988520506) (A':=F) [(24,29),(18,23),(12,17),(4,3),(3,1),(1,5),(5,10),(4,9),(3,7),(1,6)] (Z (a9 q3)) (by decide) qb
lemma C5:H 11184768 F 5:=O (k:=5) (k':=5) (M':=45771) (A':=F) [(6,9),(9,7),(7,12),(12,23),(9,3),(7,1),(6,21),(3,19),(1,17),(0,11)] (a1 (a9 q3)) (by decide) d8
lemma De:H 443129856 F 5:=O (k:=5) (k':=5) (M':=45771) (A':=F) [(7,6),(6,1),(1,0),(0,13),(13,12),(12,28),(9,27),(7,25),(6,22),(3,21),(1,19),(0,16)] (Z (b3 q3)) (by decide) d8
lemma H4:H 14913024 F 5:=O (k:=5) (k':=5) (M':=45771) (A':=F) [(6,7),(7,9),(6,12),(9,13),(13,23),(12,22),(0,1),(9,3),(7,21),(6,17),(3,16),(1,11),(0,10)] (a1 (b3 q3)) (by decide) d8
lemma H5:H 1005567680 F 8:=j9 Qq uL (G H1 (G qc (G C5 (G De (G H4 (G C2 T)))))) xI
lemma H6:H 1005563963 F 8:=O (k:=8) (k':=8) (M':=1005567680) (A':=F) [(24,29),(18,23),(12,17),(5,0),(5,6),(4,10),(3,9),(1,7),(0,11)] (Z (b4 q3)) (by decide) H5
lemma Z1:H 11451115 F 7:=O (k:=7) (k':=7) (M':=3994575) (A':=F) [(20,23),(14,17),(8,11),(2,5)] (a1 (b4 q3)) (by decide) C1
lemma Z2:H 9320675 F 5:=O (k:=5) (k':=5) (M':=771754926) (A':=F) [(19,18),(18,17),(23,29),(19,11),(18,5),(17,27),(11,26),(9,13),(3,12),(3,8),(3,2),(5,25),(3,6),(2,0),(0,7),(0,1)] (Z (b2 q3)) (by decide) v8
lemma mO:H 596523235 F 6:=a8 eD (G Z2 (G e7 T)) iO
lemma mP:H 596379875 F 5:=O (k:=5) (k':=5) (M':=771754926) (A':=F) [(27,24),(24,23),(24,9),(24,3),(23,29),(9,11),(3,5),(11,26),(9,19),(3,18),(3,8),(3,2),(5,25),(3,6),(2,0),(0,7),(0,1)] (a1 (b2 q3)) (by decide) v8
lemma mQ:H 178923 F 6:=O (k:=6) (k':=6) (M':=62415) (A':=F) [(14,17),(8,11),(2,5)] (Z (a9 q4)) (by decide) C0
lemma mR:H 721599211 F 6:=a8 eE (G mQ T) iP
lemma mS:H 732871403 F 8:=a8 eF (G Z1 (G mO (G v7 (G C5 (G mP (G mR T)))))) iQ
lemma E9:H 855641331 F 5:=a8 eG (G e7 T) iR
lemma mT:H 869010675 (B 4079) 7:=a8 eH (G y2 (G (a6 4079 (a5 E9)) T)) iS
lemma mU:H 11451115 (B 3967) 8:=O (k:=8) (k':=8) (M':=771943342) (A':=(B 4093)) [(23,29),(21,17),(19,11),(18,5),(17,27),(12,9),(12,3),(11,26),(9,14),(6,8),(6,2),(5,25),(3,13),(2,0),(0,7),(0,1)] (a1 (a9 q4)) (by decide) v9
lemma mV:H 15179385 (B 4094) 8:=O (k:=8) (k':=8) (M':=3994575) (A':=(B 4094)) [(20,23),(19,22),(14,17),(13,16),(8,11),(7,10),(2,5),(1,4)] (Z (b3 q4)) (by decide) t8
lemma mW:H 237177 F 6:=O (k:=6) (k':=6) (M':=62415) (A':=F) [(14,17),(13,16),(8,11),(7,10),(2,5),(1,4)] (a1 (b3 q4)) (by decide) C0
lemma mX:H 6656025 F 5:=O (k:=5) (k':=5) (M':=45771) (A':=F) [(7,6),(6,13),(13,22),(9,21),(7,18),(6,16),(1,4)] (Z (b4 q4)) (by decide) d8
lemma Z3:H 13048945 F 5:=O (k:=5) (k':=5) (M':=771754926) (A':=F) [(22,18),(18,17),(23,29),(22,11),(18,5),(17,27),(11,26),(3,8),(9,16),(8,12),(3,10),(3,2),(5,25),(2,7),(3,6),(2,4),(0,1)] (a1 (b4 q4)) (by decide) v8
lemma mY:H 869219571 F 7:=a8 eI (G Z3 (G E9 (G Z2 T))) iT
lemma mZ:H 120669 F 6:=O (k:=6) (k':=6) (M':=62415) (A':=F) [(13,16),(7,10),(1,4)] (Z (b2 q4)) (by decide) C0
lemma nA:H 108160 F 3:=O (k:=3) (k':=3) (M':=2405) (A':=F) [(5,16),(5,11),(2,6),(0,15),(0,8),(6,13),(5,10),(2,9),(0,7)] (a1 (b2 q4)) (by decide) f2
lemma nB:H 106522 F 3:=O (k:=3) (k':=3) (M':=2405) (A':=F) [(5,16),(0,15),(2,13),(5,4),(4,11),(2,6),(2,3),(0,8),(0,1)] (Z (a9 m3)) (by decide) f2
lemma Z4:H 87381 F 4:=O (k:=4) (k':=4) (M':=29127) (A':=F) [(13,16),(7,10),(1,4)] (a1 (a9 m3)) (by decide) s1
lemma nC:H 128991 F 7:=a8 eJ (G mZ (G d8 (G nA (G nB (G Z4 T))))) iU
lemma nD:H 245499 F 7:=O (k:=7) (k':=7) (M':=128991) (A':=F) [(14,17),(8,11),(2,5)] (Z (b3 m3)) (by decide) nC
lemma nE:H 15711995 F 8:=a8 eK (G nD (G H4 (G v7 (G Z3 T)))) iV
lemma nF:H 145635 F 4:=O (k:=4) (k':=4) (M':=29127) (A':=F) [(14,17),(8,11),(2,5)] (a1 (b3 m3)) (by decide) s1
lemma Tz:U 1005567739 (B 1519) 10 []:=e4 Xr (G (b6 (Z (b4 m3)) zS) T) Sh
lemma Ua:U 1005567739 (B 3567) 10 [34905131040]:=e4 Xs (G (b6 (a1 (b4 m3)) zT) T) Si
lemma Ub:U 1005567739 (B 3567) 10 []:=e5 34905131040 (Z (b2 m3)) Tz Ua
lemma Uc:U 1005567739 (B 3055) 10 [8726282760]:=e4 Xt (G (b6 (a1 (b2 m3)) zY) T) Sj
lemma Ud:U 1005567739 (B 4079) 10 [17452565520,8726282760]:=l6 Fn Xu (G (a6 4079 (a5 H5)) (G (a6 4079 (a5 H6)) (G (a6 4079 (a5 mS)) (G mT (G (a6 4079 (a5 Cz)) (G (a6 4079 (a5 C2)) (G (a6 4079 (a5 H0)) T))))))) Sk
lemma Ue:U 1005567739 (B 4079) 10 [8726282760]:=e5 17452565520 (Z (a9 m4)) Uc Ud
lemma Uf:U 1005567739 (B 4079) 10 []:=e5 8726282760 (a1 (a9 m4)) Ub Ue
lemma Ug:U 1005567739 (B 3967) 10 [1056964608]:=e4 Xv (G mU T) Sl
lemma Uh:U 1005567739 (B 4094) 10 [2181570690,1056964608]:=e4 Xw (G mV T) Sm
lemma Ui:U 1005567739 F 10 [63,2181570690,1056964608]:=l6 Fo Xx (G H5 (G H4 (G mW (G Z1 (G H6 (G mX (G mY (G nE (G nF (G De (G Da (G H0 T)))))))))))) Sn
lemma Qk:U 1005567739 F 10 [2181570690,1056964608]:=e5 63 (Z (b3 m4)) Uh Ui
lemma Ql:U 1005567739 F 10 [1056964608]:=e5 2181570690 (a1 (b3 m4)) Ug Qk
lemma Qm:U 1005567739 F 10 []:=e5 1056964608 (Z (b4 m4)) Uf Ql
lemma B0:H 1005567739 F 10:=j8 Qm
lemma B1:H 119275527 F 5:=O (k:=5) (k':=5) (M':=45771) (A':=F) [(15,26),(13,25),(12,24),(9,20),(7,19),(6,18),(2,3)] (a1 (b4 m4)) (by decide) d8
lemma nG:H 391999511 (B 4023) 8:=C6 Pg eL (G (a6 4023 (a5 B1)) T) iW
lemma nH:H 889412981 (B 2031) 8:=O (k:=8) (k':=8) (M':=391999511) (A':=(B 4023)) [(18,22),(18,19),(22,29),(18,20),(22,17),(20,11),(19,10),(18,8),(17,12),(12,13),(13,6),(12,14),(11,0),(10,4),(8,1),(6,2),(1,24),(4,28),(2,25),(1,5),(0,26)] (Z (b2 m4)) (by decide) nG
lemma Z5:H 83886405 F 3:=O (k:=3) (k':=3) (M':=2405) (A':=F) [(11,26),(5,24),(2,6)] (a1 (b2 m4)) (by decide) f2
lemma x4:H 352322901 F 4:=a8 eM (G Z5 T) iX
lemma B2:H 385877463 F 6:=a8 eN (G k3 (G x4 T)) iY
lemma F0:H 23991420310 F 6:=O (k:=6) (k':=6) (M':=385877463) (A':=F) [(6,0),(0,24),(24,34),(7,28),(6,32),(4,8),(1,26),(0,31)] (Z (a9 m5)) (by decide) B2
lemma nI:H 56706993460 F 5:=O (k:=5) (k':=5) (M':=855641331) (A':=F) [(24,6),(6,0),(0,25),(6,7),(6,1),(25,35),(24,34),(1,28),(1,4),(7,32),(6,26),(0,29),(4,11),(0,5),(1,8),(0,2)] (a1 (a9 m5)) (by decide) E9
lemma B3:H 58888031670 F 7:=a8 eO (G F0 (G G5 (G nI T))) iZ
lemma B4:H 58902187392 F 7:=O (k:=7) (k':=7) (M':=58888031670) (A':=F) [(5,23),(4,22),(2,20),(1,19)] (Z (b3 m5)) (by decide) B3
lemma nJ:H 23997186048 F 5:=O (k:=5) (k':=5) (M':=117440967) (A':=F) [(25,24),(25,7),(26,8),(25,6),(24,34),(1,2),(8,32),(7,31),(6,28),(2,22),(1,20),(0,19)] (a1 (b3 m5)) (by decide) k3
lemma Z6:H 23991418902 F 5:=O (k:=5) (k':=5) (M':=117440967) (A':=F) [(25,24),(25,7),(26,8),(25,6),(24,34),(8,32),(7,31),(6,28),(1,0),(0,4)] (Z (b4 m5)) (by decide) k3
lemma Z7:H 374865942 F 4:=O (k:=4) (k':=4) (M':=352322901) (A':=F) [(0,2),(0,25),(4,28),(0,24),(2,26),(4,22),(0,20),(2,19),(4,10),(2,6),(0,8),(0,1)] (a1 (b4 m5)) (by decide) x4
lemma nK:H 21480079380 F 3:=O (k:=3) (k':=3) (M':=2405) (A':=F) [(6,11),(11,34),(0,32),(6,22),(5,20),(0,8),(0,4)] (Z (b2 m5)) (by decide) f2
lemma Z8:H 6444023814 F 3:=O (k:=3) (k':=3) (M':=2405) (A':=F) [(0,6),(6,5),(5,11),(11,32),(0,31),(6,20),(5,19),(0,8),(0,1)] (a1 (b2 m5)) (by decide) f2
lemma Z9:H 23997186070 F 6:=a8 eP (G nJ (G Z6 (G Z7 (G nK (G Z8 T))))) jA
lemma nL:H 32723435520 F 6:=O (k:=6) (k':=6) (M':=251659215) (A':=F) [(25,24),(25,7),(27,9),(26,8),(25,6),(24,34),(1,3),(1,2),(9,33),(8,32),(7,31),(6,28),(3,22),(2,21),(1,20),(0,19)] (Z (a9 m6)) (by decide) l5
lemma nM:H 32715571230 F 6:=O (k:=6) (k':=6) (M':=251659215) (A':=F) [(25,24),(25,7),(27,9),(26,8),(25,6),(24,34),(9,33),(8,32),(7,31),(6,28),(1,0),(0,4)] (a1 (a9 m6)) (by decide) l5
lemma nN:H 32723435550 F 7:=k4 eQ (G Z9 (G nL (G nM T))) jB
lemma nO:H 58902183990 F 7:=O (k:=7) (k':=7) (M':=32723435550) (A':=F) [(33,35),(27,29),(21,23),(3,5)] (Z (b3 m6)) (by decide) nN
lemma Aa:H 238608384 (B 4087) 5:=O (k:=5) (k':=5) (M':=54093) (A':=(B 4094)) [(9,8),(8,6),(6,3),(3,2),(2,0),(0,12),(12,27),(9,26),(8,25),(6,21),(3,20),(2,19),(0,13)] (a1 (b3 m6)) (by decide) j7
lemma nP:H 1056694272 (B 2039) 8:=k4 eR (G (b6 (Z (b4 m6)) Aa) T) jC
lemma F1:H 117440967 (B 4094) 6:=a8 eS (G (a6 4094 (a5 B8)) T) jD
lemma Ab:H 251659215 (B 4094) 7:=a8 eT (G F1 T) jE
lemma Ac:H 58902183936 (B 4087) 7:=O (k:=7) (k':=7) (M':=251659215) (A':=(B 4094)) [(25,26),(26,24),(25,9),(25,7),(27,35),(26,8),(25,6),(24,34),(1,2),(9,32),(8,31),(7,29),(6,28),(3,23),(2,22),(1,20),(0,19)] (a1 (b4 m6)) (by decide) Ab
lemma Ad:H 64440483840 (B 4087) 6:=O (k:=6) (k':=6) (M':=755159085) (A':=(B 4094)) [(24,27),(24,26),(29,35),(27,34),(26,33),(24,32),(5,0),(0,12),(12,23),(5,22),(3,21),(2,20),(0,16)] (Z (b2 m6)) (by decide) x8
lemma nQ:H 49404370944 (B 4087) 6:=O (k:=6) (k':=6) (M':=755159085) (A':=(B 4094)) [(29,35),(27,33),(26,32),(24,31),(5,3),(3,2),(2,0),(0,12),(12,23),(5,21),(3,20),(2,19),(0,13)] (a1 (b2 m6)) (by decide) x8
lemma nR:H 988520448 (B 4087) 6:=O (k:=6) (k':=6) (M':=3993615) (A':=(B 4094)) [(19,18),(21,2),(2,1),(21,3),(20,29),(19,0),(18,28),(1,14),(0,13),(14,27),(13,12),(12,25),(3,23),(2,22),(1,17),(0,16)] (Z (a9 m7)) (by decide) Cv
lemma Ae:H 587204835 (B 4094) 5:=O (k:=5) (k':=5) (M':=29127) (A':=(B 4094)) [(14,29),(13,25),(12,24),(8,11),(2,5)] (a1 (a9 m7)) (by decide) q8
lemma nS:H 721423083 (B 4094) 6:=a8 eU (G Ae T) jF
lemma nT:H 920346624 (B 4087) 6:=O (k:=6) (k':=6) (M':=721423083) (A':=(B 4094)) [(7,28),(11,6),(6,26),(11,3),(9,1),(7,5),(6,0),(5,27),(3,25),(1,29),(0,24),(11,23),(9,22),(7,20),(6,19),(5,17),(3,16),(1,14),(0,13)] (Z (b3 m7)) (by decide) nS
lemma Af:H 67628687360 (B 2039) 10:=j9 Ph eV (G nP (G (b6 (a1 (b3 m7)) Ac) (G (b6 (Z (b4 m7)) Ad) (G (b6 (a1 (b4 m7)) nQ) (G (b6 (Z (b2 m7)) nR) (G (b6 (a1 (b2 m7)) nT) T)))))) jG
lemma nU:H 755161965 (B 2043) 9:=O (k:=9) (k':=9) (M':=755161965) (A':=(B 4094)) [(0,15),(2,14),(3,12),(5,17),(6,9),(24,27)] (Z (a9 m8)) (by decide) i2
lemma nV:H 55834791220 (B 4093) 6:=O (k:=6) (k':=6) (M':=637692326) (A':=(B 4093)) [(2,1),(5,35),(1,34),(2,32),(14,13),(13,16),(8,7),(7,10),(5,29),(1,26),(2,25),(1,4)] (a1 (a9 m8)) (by decide) H3
lemma nW:H 21810380820 F 3:=O (k:=3) (k':=3) (M':=455) (A':=F) [(6,0),(6,7),(0,34),(7,32),(6,28),(0,8),(1,26),(0,4)] (Z (b3 m8)) (by decide) s0
lemma F2:H 56706993460 (B 4093) 6:=a8 eW (G (a6 4093 (a5 nW)) T) jH
lemma Ag:H 56707206452 (B 4093) 8:=j9 Pi eX (G nV (G F2 T)) jI
lemma Ah:H 56720837888 (B 4093) 8:=O (k:=8) (k':=8) (M':=56707206452) (A':=(B 4093)) [(5,23),(4,22),(2,20)] (a1 (b3 m8)) (by decide) Ag
lemma nX:H 64440487680 (B 4093) 8:=O (k:=8) (k':=8) (M':=771943342) (A':=(B 4093)) [(5,2),(3,1),(2,35),(5,34),(1,33),(3,32),(2,29),(1,26),(5,27),(3,25),(2,14),(14,13),(13,23),(1,8),(8,7),(7,22),(5,21),(3,20),(2,16),(1,10)] (Z (b4 m8)) (by decide) v9
lemma nY:H 784001920 (B 4093) 8:=O (k:=8) (k':=8) (M':=771943342) (A':=(B 4093)) [(5,23),(3,21),(2,20),(1,19)] (a1 (b4 m8)) (by decide) v9
lemma Ai:H 11451115 (B 4093) 8:=O (k:=8) (k':=8) (M':=3994575) (A':=(B 4094)) [(18,23),(18,20),(12,17),(12,14),(0,11),(2,6),(3,9),(2,5),(1,7),(0,8)] (Z (b2 m8)) (by decide) t8
lemma nZ:H 1835463 (B 4093) 5:=O (k:=5) (k':=5) (M':=1835463) (A':=(B 4094)) [(18,20),(2,6),(1,7),(0,8)] (a1 (b2 m8)) (by decide) x9
lemma oA:H 664537536 F 5:=O (k:=5) (k':=5) (M':=771754926) (A':=F) [(24,27),(5,2),(2,1),(2,3),(1,23),(1,9),(5,20),(3,19),(2,18),(1,6)] (Z (a9 m9)) (by decide) v8
lemma oB:H 587204835 (B 4093) 5:=O (k:=5) (k':=5) (M':=29127) (A':=(B 4094)) [(12,14),(14,29),(13,25),(12,24),(0,11),(2,6),(2,5),(1,7),(0,8)] (a1 (a9 m9)) (by decide) q8
lemma oC:H 9177315 (B 4093) 5:=O (k:=5) (k':=5) (M':=1835463) (A':=(B 4094)) [(18,23),(18,20),(0,11),(2,6),(2,5),(1,7),(0,8)] (Z (b3 m9)) (by decide) x9
lemma t6:H 664537575 (B 4093) 8:=a8 eY (G nZ (G (a6 4093 (a5 oA)) (G (a6 4093 (a5 t7)) (G oB (G oC T))))) jJ
lemma oD:H 56922213749 (B 4093) 8:=O (k:=8) (k':=8) (M':=664537575) (A':=(B 4093)) [(25,26),(29,35),(26,34),(25,32),(24,30),(19,22),(7,10),(1,4)] (a1 (b3 m9)) (by decide) t6
lemma oE:H 2275 F 3:=O (k:=3) (k':=3) (M':=455) (A':=F) [(8,11),(2,5)] (Z (b4 m9)) (by decide) s0
lemma oF:H 855641331 (B 3055) 7:=a8 eZ (G (a6 3055 (a5 oE)) T) jK
lemma oG:H 56706993460 (B 2045) 7:=O (k:=7) (k':=7) (M':=855641331) (A':=(B 3055)) [(24,6),(6,0),(0,25),(6,7),(6,1),(25,35),(24,34),(1,28),(1,4),(7,32),(6,26),(0,29),(4,11),(0,5),(1,8),(0,2)] (a1 (b4 m9)) (by decide) oF
lemma oH:H 55834578228 (B 3071) 5:=O (k:=5) (k':=5) (M':=1835463) (A':=(B 4094)) [(2,8),(20,35),(8,34),(2,32),(8,19),(2,1),(8,7),(7,11),(2,10),(1,18),(2,6),(1,5),(0,4)] (Z (b2 m9)) (by decide) x9
lemma oI:H 56706993460 (B 3069) 7:=a8 fA (G (b6 (a1 (b2 m9)) oH) T) jL
lemma Aj:H 23622321558 F 4:=O (k:=4) (k':=4) (M':=352322901) (A':=F) [(24,6),(6,34),(0,32),(24,31),(6,28),(0,4),(6,10),(6,7),(4,26),(0,8),(0,1)] (Z (a9 n0)) (by decide) x4
lemma Uj:U 58888031670 (B 2045) 8 []:=e4 Xy (G oG T) So
lemma Uk:U 58888031670 (B 3069) 8 [34905131040]:=e4 Xz (G oI T) Sp
lemma Ul:U 58888031670 (B 4093) 8 [17452565520,34905131040]:=l6 Fp Ya (G (a6 4093 (a5 F0)) (G F2 (G (a6 4093 (a5 Aj)) T))) Sq
lemma Um:U 58888031670 (B 4093) 8 [34905131040]:=e5 17452565520 (a1 (a9 n0)) Uk Ul
lemma Un:U 58888031670 (B 4093) 8 []:=e5 34905131040 (Z (b3 n0)) Uj Um
lemma Ak:H 58888031670 (B 4093) 8:=j8 Un
lemma x5:H 889195893 F 6:=a8 fB (G t7 T) jM
lemma oJ:H 352407573 F 4:=O (k:=4) (k':=4) (M':=29127) (A':=F) [(7,6),(6,13),(13,28),(8,26),(7,24),(6,16),(1,4)] (a1 (b3 n0)) (by decide) s1
lemma oK:H 620910949 F 5:=O (k:=5) (k':=5) (M':=3993615) (A':=F) [(18,0),(0,12),(12,29),(18,26),(0,24),(18,17),(17,20),(0,11),(12,2),(2,8),(12,14),(11,19),(8,1),(2,13),(1,21),(2,6),(2,3),(1,5),(0,15)] (Z (b4 n0)) (by decide) Dd
lemma oL:H 203889 F 4:=O (k:=4) (k':=4) (M':=29127) (A':=F) [(14,17),(13,16),(8,11),(7,10),(2,5),(1,4)] (a1 (b4 n0)) (by decide) s1
lemma oM:H 889412981 F 7:=a8 fC (G x5 (G oJ (G oK (G oL T)))) jN
lemma F3:H 704817834 (B 4094) 6:=a8 fD (G (a6 4094 (a5 Db)) T) jO
lemma Al:H 956538432 (B 2047) 6:=O (k:=6) (k':=6) (M':=704817834) (A':=(B 4094)) [(5,17),(11,28),(17,29),(17,3),(3,9),(9,24),(5,27),(11,1),(3,7),(9,13),(7,16),(1,25),(5,12),(3,10),(1,6)] (Z (b2 n0)) (by decide) F3
lemma oN:H 754977645 (B 2047) 6:=O (k:=6) (k':=6) (M':=704817834) (A':=(B 4094)) [(5,29),(11,26),(17,24),(11,8),(11,1),(8,25),(8,7),(7,2),(6,13),(5,3),(3,27),(2,9),(1,0),(0,15)] (a1 (b2 n0)) (by decide) F3
lemma oO:H 469878556 (B 4094) 6:=a8 fE (G (a6 4094 (a5 Cy)) T) jP
lemma oP:H 1006882560 (B 2047) 6:=O (k:=6) (k':=6) (M':=469878556) (A':=(B 4094)) [(26,8),(14,27),(14,9),(2,4),(8,28),(9,16),(8,10),(4,29),(3,17),(2,11)] (Z (a9 n1)) (by decide) oO
lemma oQ:H 170601 (B 2047) 5:=O (k:=5) (k':=5) (M':=54093) (A':=(B 4094)) [(3,17),(9,12),(0,11),(3,14),(2,5),(0,8)] (a1 (a9 n1)) (by decide) j7
lemma oR:H 1023663997 (B 2047) 9:=a8 fF (G (a6 2047 (a5 oM)) (G Al (G oN (G oP (G (a6 2047 (a5 Cw)) (G oQ T)))))) jQ
lemma oS:H 102236166 F 3:=O (k:=3) (k':=3) (M':=2405) (A':=F) [(0,6),(6,5),(5,11),(11,26),(0,25),(6,20),(5,19),(0,8),(0,1)] (Z (b3 n1)) (by decide) f2
lemma Am:H 255651855 (B 3959) 8:=a8 fG (G (b6 (a1 (b3 n1)) Aa) (G (a6 3959 (a5 v7)) (G (a6 3959 (a5 B1)) (G (a6 3959 (a5 Dc)) (G (a6 3959 (a5 oS)) T))))) jR
lemma F4:H 755161965 (B 4031) 9:=O (k:=9) (k':=9) (M':=755161965) (A':=(B 4094)) [(17,27),(11,26),(9,14),(5,24),(3,12),(2,6)] (Z (b4 n1)) (by decide) i2
lemma An:H 30064885788 (B 3039) 6:=a8 fH T jS
lemma oT:H 238608384 (B 3575) 6:=O (k:=6) (k':=6) (M':=30064885788) (A':=(B 3039)) [(27,16),(26,15),(25,14),(16,34),(15,33),(14,32),(16,21),(15,4),(14,3),(4,20),(3,19),(2,13)] (a1 (b4 n1)) (by decide) An
lemma oU:H 783998976 (B 4087) 6:=O (k:=6) (k':=6) (M':=755159085) (A':=(B 4094)) [(24,25),(5,3),(3,2),(2,0),(0,12),(12,23),(5,21),(3,20),(2,19),(0,13)] (Z (b2 n1)) (by decide) x8
lemma F5:H 654313959 F 6:=a8 fI (G t7 (G k3 T)) jT
lemma oV:H 119275975 F 6:=O (k:=6) (k':=6) (M':=654313959) (A':=F) [(20,5),(5,29),(11,19),(6,25),(5,18),(1,8),(0,26)] (a1 (b2 n1)) (by decide) F5
lemma Ao:H 255651840 (B 4087) 6:=O (k:=6) (k':=6) (M':=755159085) (A':=(B 4094)) [(25,24),(24,29),(3,0),(2,5),(0,21),(0,12),(12,17),(5,20),(3,19),(2,18),(0,13)] (Z (a9 n2)) (by decide) x8
lemma Uo:U 801045487 (B 3895) 10 []:=e4 Yb (G (b6 (a1 (a9 n2)) Am) T) Sr
lemma Up:U 801045487 (B 4023) 10 [2181570690]:=e4 Yc (G (b6 (Z (b3 n2)) F4) T) Ss
lemma Uq:U 801045487 (B 4023) 10 []:=e5 2181570690 (a1 (b3 n2)) Uo Up
lemma Ur:U 801045487 (B 3575) 10 [1090785345]:=e4 Yd (G oT T) Su
lemma Us:U 801045487 (B 4087) 10 [8726282760,1090785345]:=l6 Fq Ye (G oU (G (a6 4087 (a5 C1)) (G (a6 4087 (a5 oV)) (G (a6 4087 (a5 C5)) (G Ao T))))) Sv
lemma Ut:U 801045487 (B 4087) 10 [1090785345]:=e5 8726282760 (Z (b4 n2)) Ur Us
lemma Uu:U 801045487 (B 4087) 10 []:=e5 1090785345 (a1 (b4 n2)) Uq Ut
lemma B5:H 801045487 (B 4087) 10:=j8 Uu
lemma oW:H 65514495869 (B 2047) 10:=O (k:=10) (k':=10) (M':=801045487) (A':=(B 4087)) [(6,12),(6,0),(18,35),(12,34),(0,33),(6,32),(24,30),(11,22),(18,29),(17,21),(9,16),(12,27),(11,19),(9,13),(7,10),(6,25),(5,20),(1,8),(3,14),(1,4),(0,26)] (Z (b2 n2)) (by decide) B5
lemma oX:H 801045487 (B 2047) 10:=O (k:=10) (k':=10) (M':=801045487) (A':=(B 4087)) [(18,29),(17,21),(12,27),(11,19),(9,13),(6,25),(5,20),(3,14),(1,8),(0,26)] (a1 (b2 n2)) (by decide) B5
lemma oY:H 391905303 F 6:=O (k:=6) (k':=6) (M':=889195893) (A':=F) [(4,0),(25,2),(4,5),(0,28),(4,24),(5,26),(2,29),(0,22),(4,20),(5,19),(2,18),(5,1),(4,10),(2,6),(1,8),(0,11)] (Z (a9 n3)) (by decide) x5
lemma Ap:H 7518027783 F 5:=O (k:=5) (k':=5) (M':=45771) (A':=F) [(15,32),(13,31),(12,30),(9,20),(7,19),(6,18),(2,3)] (a1 (a9 n3)) (by decide) d8
lemma oZ:H 5452595205 F 3:=O (k:=3) (k':=3) (M':=2405) (A':=F) [(5,8),(5,2),(11,32),(8,30),(2,26),(5,24),(2,6)] (Z (b3 n3)) (by decide) f2
lemma Aq:H 6544687104 F 3:=O (k:=3) (k':=3) (M':=2405) (A':=F) [(5,8),(5,2),(2,6),(11,32),(8,31),(6,26),(5,25),(2,20),(0,19)] (a1 (b3 n3)) (by decide) f2
lemma pA:H 6543114246 F 3:=O (k:=3) (k':=3) (M':=2405) (A':=F) [(5,8),(5,2),(11,32),(8,31),(2,26),(5,25),(2,6),(0,1)] (Z (b4 n3)) (by decide) f2
lemma Ar:H 7635468295 F 6:=a8 fJ (G B1 (G Ap (G oZ (G Aq (G pA T))))) jU
lemma pB:H 25087967232 F 6:=O (k:=6) (k':=6) (M':=251659215) (A':=F) [(26,24),(25,27),(25,7),(27,34),(26,8),(25,6),(24,9),(1,0),(0,3),(9,32),(8,31),(7,30),(6,28),(3,22),(2,20),(1,19),(0,18)] (a1 (b4 n3)) (by decide) l5
lemma As:H 22554083349 F 5:=O (k:=5) (k':=5) (M':=45771) (A':=F) [(13,15),(7,9),(15,34),(13,32),(12,30),(9,22),(7,20),(6,18),(1,4),(1,3),(1,2)] (Z (b2 n3)) (by decide) d8
lemma pC:H 22900899861 F 5:=O (k:=5) (k':=5) (M':=117440967) (A':=F) [(24,7),(26,8),(25,34),(24,6),(8,32),(7,30),(6,28),(1,4)] (a1 (b2 n3)) (by decide) k3
lemma v4:H 25087967255 F 8:=j9 Pj fK (G Z9 (G oY (G Ar (G pB (G Z6 (G As (G pC (G B1 (G Ap (G Z7 (G Z8 (G B8 T)))))))))))) jV
lemma pD:H 654313959 (B 4031) 7:=O (k:=7) (k':=7) (M':=119275975) (A':=(B 4079)) [(18,29),(18,5),(11,19),(6,25),(5,20),(1,8),(0,26)] (Z (a9 n4)) (by decide) Cr
lemma F6:H 117469639 F 6:=O (k:=6) (k':=6) (M':=251659215) (A':=F) [(14,3),(3,27),(9,13),(6,25),(3,12),(1,8),(0,26)] (a1 (a9 n4)) (by decide) l5
lemma pE:H 385971671 F 7:=a8 fL (G B2 (G F6 (G Z4 (G Cx T)))) jW
lemma pF:H 25087968704 F 7:=O (k:=7) (k':=7) (M':=385971671) (A':=F) [(24,13),(1,26),(0,14),(6,34),(14,32),(13,31),(12,30),(8,4),(7,28),(6,16),(4,22),(2,20),(1,19),(0,18)] (Z (b3 n4)) (by decide) pE
lemma At:H 22548579669 F 5:=O (k:=5) (k':=5) (M':=117440967) (A':=F) [(25,26),(26,34),(25,32),(24,30),(7,10),(1,4)] (a1 (b3 n4)) (by decide) k3
lemma pG:H 7516193223 F 5:=O (k:=5) (k':=5) (M':=117440967) (A':=F) [(26,32),(25,31),(24,30)] (Z (b4 n4)) (by decide) k3
lemma pH:H 25087968727 F 9:=j9 Pk fM (G v4 (G pF (G B2 (G F0 (G At (G pG (G Aj (G x4 T)))))))) jX
lemma pI:H 56908320117 F 6:=O (k:=6) (k':=6) (M':=654313959) (A':=F) [(25,26),(29,35),(26,34),(25,32),(24,30),(7,10),(1,4)] (a1 (b4 n4)) (by decide) F5
lemma Au:H 41875933671 F 6:=O (k:=6) (k':=6) (M':=654313959) (A':=F) [(29,35),(26,32),(25,31),(24,30)] (Z (b2 n4)) (by decide) F5
lemma pJ:H 922750455 F 7:=a8 fN (G x5 (G k3 T)) jY
lemma Uv:U 59992968695 (B 4079) 10 []:=e4 Yf (G G9 (G (a6 4079 (a5 v4)) T)) Sw
lemma Uw:U 59992968695 (B 4031) 10 [1056964608]:=e4 Yg (G (a6 4031 (a5 v4)) (G pD T)) Sx
lemma Ux:U 59992968695 (B 4087) 10 [1090785345,1056964608]:=e4 Yh (G Ac T) Sy
lemma Uy:U 59992968695 F 10 [16515072,1090785345,1056964608]:=l6 Fr Yi (G pH (G B3 (G pI (G Au (G pJ (G B4 (G G7 T))))))) Sz
lemma Uz:U 59992968695 F 10 [1090785345,1056964608]:=e5 16515072 (a1 (b2 n4)) Ux Uy
lemma Va:U 59992968695 F 10 [1056964608]:=e5 1090785345 (Z (a9 n5)) Uw Uz
lemma Vb:U 59992968695 F 10 []:=e5 1056964608 (a1 (a9 n5)) Uv Va
lemma pK:H 59992968695 F 10:=j8 Vb
lemma pL:H 31146233885 (B 3039) 9:=O (k:=9) (k':=9) (M':=755161965) (A':=(B 4094)) [(0,32),(0,11),(2,34),(2,6),(3,33),(3,9),(4,8),(5,30),(12,14),(12,16),(12,17),(18,29),(20,24),(21,27),(22,26)] (Z (b3 n5)) (by decide) i2
lemma Av:H 62415 (B 3967) 7:=O (k:=7) (k':=7) (M':=234939278) (A':=(B 4093)) [(6,0),(12,27),(12,9),(12,3),(9,14),(0,26),(0,8),(6,2),(3,13),(2,25),(0,7),(0,1)] (a1 (b3 n5)) (by decide) t9
lemma pM:H 117440967 (B 3965) 6:=a8 fO (G (a6 3965 (a5 s0)) T) jZ
lemma pN:H 637689894 (B 3966) 5:=a8 fP T kA
lemma pO:H 184595136 (B 3965) 5:=O (k:=5) (k':=5) (M':=637689894) (A':=(B 3966)) [(27,14),(24,17),(17,15),(15,26),(14,12),(13,25),(12,29),(2,1),(1,5),(5,9),(2,7),(1,6)] (Z (b4 n5)) (by decide) pN
lemma pP:H 29127 (B 4093) 5:=O (k:=5) (k':=5) (M':=29127) (A':=(B 4094)) [(12,14),(2,6),(1,7),(0,8)] (a1 (b4 n5)) (by decide) q8
lemma pQ:H 234881934 (B 3967) 5:=O (k:=5) (k':=5) (M':=29127) (A':=(B 4094)) [(8,2),(14,27),(2,26),(8,25),(2,13),(8,7),(7,1),(2,9),(1,12),(2,6),(1,0),(0,3)] (Z (b2 n5)) (by decide) q8
lemma F7:H 251720655 (B 3965) 9:=a8 fQ (G (b6 (a1 (b2 n5)) t9) (G (b6 (Z (a9 n6)) Av) (G pM (G (a6 3965 (a5 d8)) (G pO (G (b6 (a1 (a9 n6)) pP) (G (a6 3965 (a5 y0)) (G (b6 (Z (b3 n6)) pQ) (G (a6 3965 (a5 H2)) T))))))))) kB
lemma pR:H 31625170973 (B 3055) 9:=O (k:=9) (k':=9) (M':=251720655) (A':=(B 3965)) [(1,4),(6,24),(6,30),(7,28),(8,26),(8,32),(9,27),(9,33),(13,16),(25,34)] (a1 (b3 n6)) (by decide) F7
lemma F8:H 23997186048 (B 4087) 6:=O (k:=6) (k':=6) (M':=117440967) (A':=(B 4094)) [(25,24),(25,7),(26,8),(25,6),(24,34),(1,2),(8,32),(7,31),(6,28),(2,22),(1,20),(0,19)] (Z (b4 n6)) (by decide) F1
lemma Aw:H 511303680 (B 3071) 7:=O (k:=7) (k':=7) (M':=234939278) (A':=(B 4093)) [(8,2),(8,7),(7,13),(13,25),(2,1),(1,9),(14,27),(13,3),(9,28),(8,22),(7,21),(3,20),(2,19),(1,16)] (a1 (b4 n6)) (by decide) t9
lemma Ax:H 64440487680 (B 3071) 8:=O (k:=8) (k':=8) (M':=3994575) (A':=(B 4094)) [(2,8),(8,18),(20,0),(2,12),(20,6),(0,35),(18,34),(2,21),(2,3),(14,9),(9,33),(12,32),(0,19),(0,1),(9,13),(8,7),(7,23),(6,22),(3,17),(2,16),(1,11),(0,10)] (Z (b2 n6)) (by decide) t8
lemma pS:H 15179385 (B 3071) 8:=O (k:=8) (k':=8) (M':=771943342) (A':=(B 4093)) [(22,21),(23,29),(22,11),(21,17),(18,5),(17,27),(9,16),(12,3),(11,26),(9,14),(8,10),(6,2),(5,25),(2,7),(3,13),(2,4),(0,1)] (a1 (b2 n6)) (by decide) v9
lemma pT:H 956305017 (B 3071) 6:=O (k:=6) (k':=6) (M':=637692326) (A':=(B 4093)) [(11,28),(17,27),(17,5),(17,24),(10,9),(11,26),(10,8),(9,14),(8,6),(6,2),(5,25),(4,7),(2,13),(2,3),(0,1)] (Z (a9 n7)) (by decide) H3
lemma pU:H 1023414141 (B 3071) 8:=j9 Pl fR (G (a6 3071 (a5 x5)) (G pT (G (a6 3071 (a5 x4)) T))) kC
lemma Ay:H 937164855 (B 3071) 8:=O (k:=8) (k':=8) (M':=1023414141) (A':=(B 3071)) [(3,25),(3,0),(25,2),(0,27),(4,28),(5,24),(3,26),(2,29),(0,23),(4,22),(5,20),(3,19),(2,18),(5,9),(4,10),(3,1),(2,6),(1,8),(0,11)] (a1 (a9 n7)) (by decide) pU
lemma pV:H 31146233885 (B 3063) 8:=O (k:=8) (k':=8) (M':=255651855) (A':=(B 3959)) [(25,27),(25,26),(27,34),(26,33),(25,32),(24,30),(19,22),(13,16),(1,4)] (Z (b3 n7)) (by decide) Am
lemma Az:H 989859579 (B 3071) 8:=O (k:=8) (k':=8) (M':=56707206452) (A':=(B 4093)) [(27,25),(25,24),(25,5),(27,11),(27,17),(11,9),(25,29),(24,35),(17,7),(9,6),(11,4),(9,16),(4,1),(7,28),(6,34),(5,2),(4,8),(3,14),(2,0),(1,26),(0,32)] (a1 (b3 n7)) (by decide) Ag
lemma pW:H 31146233885 (B 3067) 9:=O (k:=9) (k':=9) (M':=755161965) (A':=(B 4094)) [(0,15),(0,32),(0,11),(2,16),(2,9),(3,14),(3,34),(3,6),(4,8),(5,12),(5,33),(17,30),(18,29),(20,27),(21,24),(22,26)] (Z (b4 n7)) (by decide) i2
lemma pX:H 31138633565 (B 3069) 9:=O (k:=9) (k':=9) (M':=251720655) (A':=(B 3965)) [(25,27),(25,26),(27,34),(26,33),(25,32),(24,30),(13,16),(7,10),(1,4)] (a1 (b4 n7)) (by decide) F7
lemma F9:H 654313959 (B 3966) 8:=C6 Pm fS (G (b6 (Z (b2 n7)) F1) (G (b6 (a1 (b2 n7)) Ae) (G (a6 3966 (a5 B8)) T))) kD
lemma pY:H 56908320117 (B 3070) 8:=O (k:=8) (k':=8) (M':=654313959) (A':=(B 3966)) [(1,4),(7,10),(24,30),(25,34),(26,32),(29,35)] (Z (a9 n8)) (by decide) F9
lemma pZ:H 237177 (B 3071) 7:=O (k:=7) (k':=7) (M':=234939278) (A':=(B 4093)) [(17,27),(16,9),(9,11),(12,10),(12,3),(11,26),(10,8),(9,14),(8,6),(6,5),(6,2),(5,25),(2,7),(3,13),(2,4),(0,1)] (a1 (a9 n8)) (by decide) t9
lemma qA:H 56922213749 (B 3071) 8:=O (k:=8) (k':=8) (M':=664537575) (A':=(B 4093)) [(6,0),(18,35),(0,34),(6,32),(24,30),(11,22),(18,29),(11,19),(7,10),(6,25),(5,20),(1,8),(1,4),(0,26)] (Z (b3 n8)) (by decide) t6
lemma qB:H 486658077 (B 3071) 7:=O (k:=7) (k':=7) (M':=234939278) (A':=(B 4093)) [(8,28),(8,2),(14,27),(8,24),(8,3),(9,16),(8,12),(4,7),(3,13),(2,25),(0,1)] (a1 (b3 n8)) (by decide) t9
lemma x6:H 16110120975 (B 4063) 9:=O (k:=9) (k':=9) (M':=755161965) (A':=(B 4094)) [(3,0),(3,2),(0,5),(5,33),(2,32),(3,31),(0,30),(2,27),(0,24),(3,26),(5,29),(2,21),(2,12),(2,14),(12,17),(0,20),(3,19),(5,18),(2,13),(5,1),(3,9),(2,6),(1,8),(0,11)] (Z (b4 n8)) (by decide) i2
lemma qC:H 255651855 (B 3575) 9:=O (k:=9) (k':=9) (M':=755161965) (A':=(B 4094)) [(0,15),(0,26),(1,8),(2,3),(2,27),(2,24),(2,12),(2,14),(5,21),(6,13),(9,25),(11,19),(17,20),(18,29)] (a1 (b4 n8)) (by decide) i2
lemma qD:H 58254 (B 4091) 6:=O (k:=6) (k':=6) (M':=620759397) (A':=(B 4094)) [(15,14),(14,13),(15,0),(14,5),(13,2),(9,6),(6,11),(6,8),(6,7),(5,3),(3,24),(2,29),(0,26),(0,1)] (Z (b2 n8)) (by decide) q7
lemma qE:H 45771 (B 4091) 6:=O (k:=6) (k':=6) (M':=620759397) (A':=(B 4094)) [(15,12),(15,0),(13,2),(12,5),(0,9),(9,24),(2,7),(7,26),(5,29),(5,3),(3,6),(2,1),(1,8),(0,11)] (a1 (b2 n8)) (by decide) q7
lemma qF:H 54093 (B 4091) 5:=O (k:=5) (k':=5) (M':=54093) (A':=(B 4094)) [(2,12),(0,15),(3,14),(3,6),(2,9),(0,8)] (Z (a9 n9)) (by decide) j7
lemma B6:H 62415 (B 4091) 8:=j9 Pn fT (G qD (G qE (G qF (G (a6 4091 (a5 Cq)) T)))) kE
lemma qG:H 58254 (B 3583) 6:=O (k:=6) (k':=6) (M':=620759397) (A':=(B 4094)) [(14,13),(15,0),(14,24),(13,6),(0,9),(9,2),(6,26),(6,8),(6,7),(3,5),(2,29),(0,11),(0,1)] (a1 (a9 n9)) (by decide) q7
lemma qH:H 45771 (B 3583) 6:=O (k:=6) (k':=6) (M':=620759397) (A':=(B 4094)) [(15,13),(15,0),(13,6),(12,24),(9,5),(5,7),(7,11),(6,29),(5,3),(3,2),(2,1),(1,8),(0,26)] (Z (b3 n9)) (by decide) q7
lemma qI:H 54093 (B 3583) 5:=O (k:=5) (k':=5) (M':=54093) (A':=(B 4094)) [(12,6),(6,3),(0,15),(6,9),(3,2),(2,14),(0,8)] (a1 (b3 n9)) (by decide) j7
lemma G0:H 62415 (B 3583) 8:=j9 Po fU (G qG (G qH (G qI T))) kF
lemma G1:H 255651855 (B 3839) 9:=O (k:=9) (k':=9) (M':=755161965) (A':=(B 4094)) [(25,6),(6,5),(6,11),(5,29),(17,21),(6,9),(12,27),(11,20),(9,19),(5,18),(6,13),(5,1),(3,14),(1,8),(0,26)] (Z (b4 n9)) (by decide) i2
lemma qJ:H 119275975 (B 3837) 8:=O (k:=8) (k':=8) (M':=654313959) (A':=(B 3966)) [(20,5),(5,29),(11,19),(6,25),(5,18),(1,8),(0,26)] (a1 (b4 n9)) (by decide) F9
lemma qK:H 102236544 F 3:=O (k:=3) (k':=3) (M':=455) (A':=F) [(8,6),(8,7),(7,1),(6,26),(2,25),(1,20),(0,19)] (Z (b2 n9)) (by decide) s0
lemma G2:H 647498112 (B 3959) 5:=k4 fV (G (a6 3959 (a5 qK)) T) kG
lemma Ba:H 119275968 (B 3967) 5:=O (k:=5) (k':=5) (M':=29127) (A':=(B 4094)) [(8,14),(2,6),(8,0),(0,12),(14,26),(6,25),(12,24),(8,7),(7,1),(6,13),(2,20),(1,19),(0,18)] (a1 (b2 n9)) (by decide) q8
lemma Bb:H 664537536 (B 3959) 7:=k4 fW (G G2 (G (b6 (Z (a9 k6)) Ba) T)) kH
lemma qL:H 41886157248 (B 3959) 7:=O (k:=7) (k':=7) (M':=664537536) (A':=(B 3959)) [(29,35),(26,32),(25,31),(24,30)] (a1 (a9 k6)) (by decide) Bb
lemma qM:H 7518028224 (B 3967) 5:=O (k:=5) (k':=5) (M':=29127) (A':=(B 4094)) [(8,14),(2,6),(8,0),(0,12),(14,32),(6,31),(12,30),(8,7),(7,1),(6,13),(2,20),(1,19),(0,18)] (Z (b3 k6)) (by decide) q8
lemma qN:H 7635468288 (B 3959) 5:=k4 fX (G (a6 3959 (a5 Aq)) T) kI
lemma qO:H 374865920 F 3:=O (k:=3) (k':=3) (M':=455) (A':=F) [(7,8),(1,2),(8,28),(7,26),(6,25),(2,22),(1,20),(0,19)] (a1 (b3 k6)) (by decide) s0
lemma qP:H 374867328 (B 3959) 5:=k4 fY (G (a6 3959 (a5 qO)) T) kJ
lemma qQ:H 40812153216 (B 3959) 5:=O (k:=5) (k':=5) (M':=647498112) (A':=(B 3959)) [(29,35),(26,32),(25,31)] (Z (b4 k6)) (by decide) G2
lemma qR:H 59992968640 (B 3959) 10:=C6 Pp fZ (G qL (G Bb (G (b6 (a1 (b4 k6)) F8) (G (b6 (Z (b2 k6)) qM) (G (b6 (Z (a9 k6)) Ba) (G qN (G G2 (G qP (G qQ T))))))))) kK
lemma qS:H 178923 (B 3967) 7:=O (k:=7) (k':=7) (M':=234939278) (A':=(B 4093)) [(12,11),(17,27),(12,6),(12,9),(12,3),(11,26),(9,14),(6,5),(6,8),(6,2),(5,25),(3,13),(2,0),(0,7),(0,1)] (a1 (b2 k6)) (by decide) t9
lemma qT:H 784001920 (B 3967) 8:=O (k:=8) (k':=8) (M':=3994575) (A':=(B 4094)) [(20,14),(20,8),(14,2),(2,18),(8,12),(20,6),(18,29),(8,21),(14,9),(9,3),(12,27),(0,19),(9,13),(8,7),(7,1),(6,26),(3,25),(2,23),(1,17),(0,11)] (Z (a9 o2)) (by decide) t8
lemma qU:H 49404373888 (B 3967) 8:=O (k:=8) (k':=8) (M':=3994575) (A':=(B 4094)) [(20,14),(20,8),(14,2),(2,18),(8,12),(20,6),(18,35),(8,21),(14,9),(9,3),(12,33),(0,19),(9,13),(8,7),(7,1),(6,32),(3,31),(2,23),(1,17),(0,11)] (a1 (a9 o2)) (by decide) t8
lemma qV:H 41886157287 (B 3967) 8:=O (k:=8) (k':=8) (M':=664537575) (A':=(B 4093)) [(18,35),(0,32),(6,31),(24,30),(18,29),(11,19),(6,25),(5,20),(1,8),(0,26)] (Z (b3 o2)) (by decide) t6
lemma qW:H 664537575 (B 3967) 8:=O (k:=8) (k':=8) (M':=664537575) (A':=(B 4093)) [(18,29),(11,19),(6,25),(5,20),(1,8),(0,26)] (a1 (b3 o2)) (by decide) t6
lemma qX:H 33814343680 (B 4023) 10:=O (k:=10) (k':=10) (M':=67628687360) (A':=(B 2039)) [(12,17),(18,23),(24,29),(30,35)] (Z (b4 o2)) (by decide) Af
lemma qY:H 50478382063 (B 4087) 10:=O (k:=10) (k':=10) (M':=801045487) (A':=(B 4087)) [(29,35),(27,33),(26,32),(25,31),(24,30)] (a1 (b4 o2)) (by decide) B5
lemma qZ:H 65514495869 (B 4087) 10:=O (k:=10) (k':=10) (M':=801045487) (A':=(B 4087)) [(25,27),(25,26),(29,35),(27,34),(26,33),(25,32),(24,30),(19,22),(13,16),(7,10),(1,4)] (Z (b2 o2)) (by decide) B5
lemma rA:H 25087967232 (B 4087) 7:=O (k:=7) (k':=7) (M':=251659215) (A':=(B 4094)) [(26,24),(25,27),(25,7),(27,34),(26,8),(25,6),(24,9),(1,0),(0,3),(9,32),(8,31),(7,30),(6,28),(3,22),(2,20),(1,19),(0,18)] (a1 (b2 o2)) (by decide) Ab
lemma rB:H 715827840 (B 4087) 6:=O (k:=6) (k':=6) (M':=704817834) (A':=(B 4094)) [(5,23),(3,21),(1,19)] (Z (a9 o4)) (by decide) F3
lemma rC:H 218157069 (B 4015) 6:=O (k:=6) (k':=6) (M':=30064885788) (A':=(B 3039)) [(27,26),(26,24),(27,33),(26,32),(24,34),(12,16),(0,4)] (a1 (a9 o4)) (by decide) An
lemma rD:H 54093 (B 4031) 5:=O (k:=5) (k':=5) (M':=54093) (A':=(B 4094)) [(9,14),(3,12),(2,6)] (Z (b3 o4)) (by decide) j7
lemma rE:H 218157069 (B 4031) 5:=O (k:=5) (k':=5) (M':=54093) (A':=(B 4094)) [(15,8),(9,27),(8,26),(3,24),(3,6),(2,12)] (a1 (b3 o4)) (by decide) j7
lemma rF:H 183040 F 3:=O (k:=3) (k':=3) (M':=2405) (A':=F) [(5,0),(0,6),(6,17),(5,15),(2,14),(0,9)] (Z (b4 o4)) (by decide) f2
lemma rG:H 187245 F 5:=a8 gA (G rF (G f2 T)) kL
lemma rH:H 251719695 F 5:=O (k:=5) (k':=5) (M':=187245) (A':=F) [(12,17),(15,14),(17,27),(15,0),(14,3),(3,5),(12,2),(5,26),(2,25),(0,24),(3,13),(5,1),(3,6),(2,9),(1,11),(0,8)] (a1 (b4 o4)) (by decide) rG
lemma Vc:U 251720655 (B 4015) 8 []:=e4 Yj (G rC T) Ta
lemma Vd:U 251720655 (B 4031) 8 [1056964608]:=e4 Yk (G rD (G (a6 4031 (a5 d8)) (G (a6 4031 (a5 l5)) (G (a6 4031 (a5 F6)) (G rE T))))) Tb
lemma Ve:U 251720655 (B 4031) 8 []:=e5 1056964608 (Z (b2 o4)) Vc Vd
lemma Vf:U 251720655 (B 3583) 8 [1090785345]:=e4 Yl (G G0 T) Tc
lemma Vg:U 251720655 F 8 [8726282760,1090785345]:=l6 Fs Ym (G F6 (G H2 (G d8 (G rH (G k3 (G y0 (G Z5 T))))))) Td
lemma Vh:U 251720655 F 8 [1090785345]:=e5 8726282760 (a1 (b2 o4)) Vf Vg
lemma Vi:U 251720655 F 8 []:=e5 1090785345 (Z (a9 o6)) Ve Vh
lemma x7:H 251720655 F 8:=j8 Vi
lemma rI:H 16106189775 F 8:=O (k:=8) (k':=8) (M':=251720655) (A':=F) [(27,33),(26,32),(25,31),(24,30)] (a1 (a9 o6)) (by decide) x7
lemma rJ:H 49404373888 (B 4093) 8:=O (k:=8) (k':=8) (M':=771943342) (A':=(B 4093)) [(29,35),(27,33),(26,32),(25,31),(5,23),(3,21),(2,20),(1,19)] (Z (b3 o6)) (by decide) v9
lemma rK:H 52613352561 (B 4093) 5:=O (k:=5) (k':=5) (M':=29127) (A':=(B 4094)) [(12,14),(14,35),(13,34),(12,30),(0,11),(1,10),(2,6),(1,7),(2,5),(1,4),(0,8)] (a1 (b3 o6)) (by decide) q8
lemma rL:H 822086769 (B 4093) 5:=O (k:=5) (k':=5) (M':=1835463) (A':=(B 4094)) [(18,20),(20,29),(19,28),(18,24),(0,11),(1,10),(2,6),(1,7),(2,5),(1,4),(0,8)] (Z (b4 o6)) (by decide) x9
lemma rM:H 57797512565 (B 4093) 8:=a8 gB (G F2 (G (a6 4093 (a5 At)) (G (a6 4093 (a5 t7)) (G rK (G rL (G (a6 4093 (a5 G8)) T)))))) kM
lemma rN:H 41886157287 (B 4093) 8:=O (k:=8) (k':=8) (M':=664537575) (A':=(B 4093)) [(29,35),(26,32),(25,31),(24,30)] (a1 (b4 o6)) (by decide) t6
lemma rO:H 31138633565 F 8:=O (k:=8) (k':=8) (M':=251720655) (A':=F) [(25,27),(25,26),(27,34),(26,33),(25,32),(24,30),(13,16),(7,10),(1,4)] (Z (b2 o6)) (by decide) x7
lemma rP:H 31625170973 F 8:=O (k:=8) (k':=8) (M':=251720655) (A':=F) [(27,26),(26,24),(27,9),(26,8),(25,34),(24,6),(6,13),(13,33),(9,32),(8,30),(7,28),(6,16),(1,4)] (a1 (b2 o6)) (by decide) x7
lemma rQ:H 32715694110 F 8:=O (k:=8) (k':=8) (M':=251720655) (A':=F) [(25,27),(27,26),(26,24),(27,9),(26,8),(25,6),(24,34),(6,13),(13,12),(12,33),(9,32),(8,31),(7,28),(6,16),(1,0),(0,4)] (Z (a9 o8)) (by decide) x7
lemma rR:H 520095711 F 7:=k4 gC (G B2 (G l5 T)) kN
lemma rS:H 23997277568 F 7:=O (k:=7) (k':=7) (M':=520095711) (A':=F) [(6,0),(6,24),(0,34),(24,32),(6,8),(8,2),(1,26),(2,9),(1,3),(0,27),(9,31),(8,4),(7,28),(6,22),(4,20),(3,19),(2,16),(1,14),(0,13)] (a1 (a9 o8)) (by decide) rR
lemma rT:H 956538489 F 7:=O (k:=7) (k':=7) (M':=3994575) (A':=F) [(20,19),(19,21),(21,29),(20,28),(19,27),(18,24),(14,17),(13,16),(8,11),(7,10),(2,5),(1,4)] (Z (b3 o8)) (by decide) C1
lemma Zv:U 68719476735 (B 2015) 13 (B 2015):=d0 (D:=59992968695) (k:=11) (lanes:=Vt) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G zD T)
lemma Zw:U 68719476735 (B 2031) 13 (B 2031):=y3 (k:=10) Km Xi (G (b6 (a1 (b3 o8)) v6) (G (a6 2031 (a5 C4)) (G (a6 2031 (a5 C3)) (G zQ (G (a6 2031 (a5 B0)) (G nH (G (a6 2031 (a5 B4)) (G (a6 2031 (a5 nO)) (G (a6 2031 (a5 B3)) T))))))))) (Z (b4 o8)) Yw
lemma Zx:U 68719476735 (B 2039) 13 (B 2039):=d0 (D:=67628687360) (k:=10) (lanes:=Vu) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G Af T)
lemma Zy:U 68719476735 (B 2043) 13 (B 2043):=d0 (D:=755161965) (k:=9) (lanes:=Vv) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G nU T)
lemma Zz:U 68719476735 (B 2045) 13 (B 2045):=w2 Xj (G (b6 (a1 (b4 o8)) Ah) (G (b6 (Z (b2 o8)) nX) (G (b6 (a1 (b2 o8)) nY) (G (b6 (Z (a9 o9)) Ai) (G (b6 (a1 (a9 o9)) oD) (G (b6 (Z (b3 o9)) t6) (G (b6 (a1 (b3 o9)) Ak) T))))))) Yx
lemma aA:U 68719476735 (B 2046) 13 (B 2046):=d0 (D:=755161965) (k:=9) (lanes:=Vw) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G (b6 (Z (b4 o9)) i2) T)
lemma aB:U 68719476735 (B 2047) 13 (B 2047):=y3 (k:=10) Kn Xk (G oR (G (a6 2047 (a5 C3)) (G (a6 2047 (a5 C4)) (G (a6 2047 (a5 B0)) (G oW (G oX (G (a6 2047 (a5 pK)) (G (a6 2047 (a5 t7)) (G Al (G (a6 2047 (a5 B4)) (G (a6 2047 (a5 G8)) (G (a6 2047 (a5 C5)) T)))))))))))) (a1 (b4 o9)) Yy
lemma aC:U 68719476735 (B 3039) 13 (B 3039):=d0 (D:=31146233885) (k:=9) (lanes:=Vx) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G pL T)
lemma aD:U 68719476735 (B 3055) 13 (B 3055):=d0 (D:=31625170973) (k:=9) (lanes:=Vy) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G pR T)
lemma aE:U 68719476735 (B 3063) 13 (B 3063):=w2 Xl (G (b6 (Z (b2 o9)) F8) (G (b6 (a1 (b2 o9)) Aw) (G (b6 (Z (a9 p0)) Ax) (G (b6 (a1 (a9 p0)) pS) (G (b6 (Z (b3 p0)) Ay) (G pV (G (b6 (a1 (b3 p0)) Az) T))))))) Yz
lemma aF:U 68719476735 (B 3067) 13 (B 3067):=d0 (D:=31146233885) (k:=9) (lanes:=Vz) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G pW T)
lemma aG:U 68719476735 (B 3069) 13 (B 3069):=d0 (D:=31138633565) (k:=9) (lanes:=Wa) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G pX T)
lemma aH:U 68719476735 (B 3070) 13 (B 3070):=d0 (D:=56908320117) (k:=8) (lanes:=Wb) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G pY T)
lemma aI:U 68719476735 (B 3071) 13 (B 3071):=H7 Ko Xm (G pZ (G Aw (G qA (G qB (G (a6 3071 (a5 v4)) (G Ax (G Ay (G Az (G (a6 3071 (a5 H6)) T))))))))) Za
lemma aJ:U 68719476735 (B 3551) 13 (B 3551):=d0 (D:=16110120975) (k:=9) (lanes:=Wc) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G (b6 (Z (b4 p0)) x6) T)
lemma aK:U 68719476735 (B 3567) 13 (B 3567):=d0 (D:=255651855) (k:=9) (lanes:=Wd) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G (b6 (a1 (b4 p0)) v6) T)
lemma aL:U 68719476735 (B 3575) 13 (B 3575):=d0 (D:=255651855) (k:=9) (lanes:=We) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G qC T)
lemma aM:U 68719476735 (B 3579) 13 (B 3579):=d0 (D:=62415) (k:=8) (lanes:=Wf) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G (b6 (Z (b2 p0)) B6) T)
lemma aN:U 68719476735 (B 3581) 13 (B 3581):=d0 (D:=62415) (k:=8) (lanes:=Wg) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G (b6 (a1 (b2 p0)) G0) T)
lemma aO:U 68719476735 (B 3582) 13 (B 3582):=d0 (D:=755161965) (k:=9) (lanes:=Wh) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G (b6 (Z (a9 p3)) i2) T)
lemma aP:U 68719476735 (B 3583) 13 (B 3583):=d0 (D:=62415) (k:=8) (lanes:=Wi) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G G0 T)
lemma aQ:U 68719476735 (B 3807) 13 (B 3807):=d0 (D:=16110120975) (k:=9) (lanes:=Wj) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G (b6 (a1 (a9 p3)) x6) T)
lemma aR:U 68719476735 (B 3823) 13 (B 3823):=d0 (D:=255651855) (k:=9) (lanes:=Wk) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G (b6 (Z (b3 p3)) v6) T)
lemma aS:U 68719476735 (B 3831) 13 (B 3831):=d0 (D:=255651855) (k:=9) (lanes:=Wl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G (b6 (a1 (b3 p3)) G1) T)
lemma aT:U 68719476735 (B 3835) 13 (B 3835):=d0 (D:=255651855) (k:=9) (lanes:=Wm) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G (b6 (Z (b4 p3)) G1) T)
lemma aU:U 68719476735 (B 3837) 13 (B 3837):=d0 (D:=119275975) (k:=8) (lanes:=Wn) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G qJ T)
lemma aV:U 68719476735 (B 3838) 13 (B 3838):=d0 (D:=755161965) (k:=9) (lanes:=Wo) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G (b6 (a1 (b4 p3)) i2) T)
lemma aW:U 68719476735 (B 3839) 13 (B 3839):=d0 (D:=255651855) (k:=9) (lanes:=Wp) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G G1 T)
lemma aX:U 68719476735 (B 3935) 13 (B 3935):=d0 (D:=16110120975) (k:=9) (lanes:=Wq) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G (b6 (Z (b2 p3)) x6) T)
lemma aY:U 68719476735 (B 3951) 13 (B 3951):=d0 (D:=255651855) (k:=9) (lanes:=Wr) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G (b6 (a1 (b2 p3)) v6) T)
lemma aZ:U 68719476735 (B 3959) 13 (B 3959):=d0 (D:=59992968640) (k:=10) (lanes:=Ws) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G qR T)
lemma bA:U 68719476735 (B 3963) 13 (B 3963):=d0 (D:=62415) (k:=8) (lanes:=Wt) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G (b6 (Z (a9 p4)) B6) T)
lemma bB:U 68719476735 (B 3965) 13 (B 3965):=d0 (D:=251720655) (k:=9) (lanes:=Wu) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G F7 T)
lemma bC:U 68719476735 (B 3966) 13 (B 3966):=d0 (D:=654313959) (k:=8) (lanes:=Wv) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G F9 T)
lemma bD:U 68719476735 (B 3967) 13 (B 3967):=H7 Kp Xn (G Av (G qS (G (a6 3967 (a5 v4)) (G qT (G qU (G qV (G qW (G (a6 3967 (a5 B3)) (G (a6 3967 (a5 Ar)) T))))))))) Zb
lemma bE:U 68719476735 (B 3999) 13 (B 3999):=d0 (D:=16110120975) (k:=9) (lanes:=Ww) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G (b6 (a1 (a9 p4)) x6) T)
lemma bF:U 68719476735 (B 4015) 13 (B 4015):=d0 (D:=255651855) (k:=9) (lanes:=Wx) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G (b6 (Z (b3 p4)) v6) T)
lemma bG:U 68719476735 (B 4023) 13 (B 4023):=d0 (D:=33814343680) (k:=10) (lanes:=Wy) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G qX T)
lemma bH:U 68719476735 (B 4027) 13 (B 4027):=d0 (D:=62415) (k:=8) (lanes:=Wz) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G (b6 (a1 (b3 p4)) B6) T)
lemma bI:U 68719476735 (B 4029) 13 (B 4029):=d0 (D:=755161965) (k:=9) (lanes:=Xa) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G (b6 (Z (b4 p4)) F4) T)
lemma bJ:U 68719476735 (B 4030) 13 (B 4030):=d0 (D:=755161965) (k:=9) (lanes:=Xb) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G (b6 (a1 (b4 p4)) i2) T)
lemma bK:U 68719476735 (B 4031) 13 (B 4031):=d0 (D:=755161965) (k:=9) (lanes:=Xc) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G F4 T)
lemma bL:U 68719476735 (B 4063) 13 (B 4063):=d0 (D:=16110120975) (k:=9) (lanes:=Xd) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G x6 T)
lemma bM:U 68719476735 (B 4079) 13 (B 4079):=d0 (D:=255651855) (k:=9) (lanes:=Xe) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G v6 T)
lemma bN:U 68719476735 (B 4087) 13 (B 4087):=y3 (k:=10) Kq Xo (G F8 (G (a6 4087 (a5 C4)) (G qY (G qZ (G (a6 4087 (a5 B0)) (G rA (G Ad (G Ao (G rB (G (a6 4087 (a5 As)) T)))))))))) (Z (b2 p4)) Zc
lemma bO:U 68719476735 (B 4091) 13 (B 4091):=d0 (D:=62415) (k:=8) (lanes:=Xf) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G B6 T)
lemma bP:U 68719476735 (B 4093) 13 (B 4093):=w2 Xp (G (a6 4093 (a5 C3)) (G Ai (G (a6 4093 (a5 rI)) (G rJ (G rM (G t6 (G rN (G Ak (G Ah T))))))))) Zd
lemma bQ:U 68719476735 (B 4094) 13 (B 4094):=d0 (D:=755161965) (k:=9) (lanes:=Xg) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (G i2 T)
lemma bR:U 68719476735 (B 4095) 13 (B 4095):=y3 (k:=10) Kr Xq (G v4 (G x7 (G rO (G rP (G rQ (G B0 (G x5 (G rS (G H1 (G Au (G B4 (G rT (G C4 T))))))))))))) (a1 (b2 p4)) Ze
abbrev N0:List ℕ:=[2015,2031,2039,2043,2045,2046,2047,3039,3055,3063,3067,3069,3070,3071,3551,3567,3575,3579,3581,3582,3583,3807,3823,3831,3835,3837,3838,3839,3935,3951,3959,3963,3965,3966,3967,3999,4015,4023,4027,4029,4030,4031,4063,4079,4087,4091,4093,4094,4095]
abbrev Pq:List E:=X 68719476735 4635266451 [] F
abbrev On:List (List E):=Pq.sublists.filter (fun l=>c2 68719476735 [] l&&a2 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 13 l)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Fm:On.all (fun l=>N0.any (fun m=>l.map E.tt==B m))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Er:F.all (fun x=>(Nat.land x 68719476735==x)&&(x != 0)&&(x != 68719476735))=true:=by decide +kernel
theorem Dv {m:ℕ} (h:U 68719476735 (B m) 13 (B m)) (zs:List ℕ)
  (hk:zs.length ≤ 13) :
  ¬i1 (b7 68719476735) (d3 68719476735) 4635266451 0 zs (B m).toFinset:=by
 have valid {x:ℕ} (hx:x ∈ B m):x&&&68719476735=x/\x≠0/\x≠68719476735:=by
  have hp:=List.all_eq_true.mp Er x (K2 F m x hx)
  simpa [Bool.and_eq_true,e2,and_assoc] using hp
 apply h zs (B m).toFinset hk
 . intro x hx
   have hm:=List.mem_toFinset.mp hx
   have hp:=valid hm
   exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hm,hp.1⟩),hp.2⟩
 . intro x hx
   rw [(valid hx).1]
   exact List.mem_toFinset.mpr hx
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Oi
  (every:∀ m ∈ N0,U 68719476735 (B m) 13 (B m)):z5 68719476735 13:=by
 apply a5
 apply j8
 have chk:a3 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 13 []=true:=by decide +kernel
 apply Fi (y7 (A:=F) chk) T
 intro l hl zs hz hp
 have h:=List.all_eq_true.mp Fm l hl
 obtain ⟨m,hm,he⟩:=List.any_eq_true.mp h
 have e:=beq_iff_eq.mp he
 rw [e] at hp
 exact Dv (every m hm) zs hz hp
lemma Kk:z5 68719476735 13:=Oi (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) Zv (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) Zw (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) Zx (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) Zy (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) Zz (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) aA (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) aB (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) aC (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) aD (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) aE (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) aF (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) aG (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) aH (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) aI (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) aJ (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) aK (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) aL (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) aM (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) aN (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) aO (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) aP (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) aQ (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) aR (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) aS (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) aT (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) aU (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) aV (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) aW (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) aX (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) aY (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) aZ (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) bA (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) bB (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) bC (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) bD (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) bE (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) bF (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) bG (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) bH (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) bI (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) bJ (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) bK (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) bL (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) bM (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) bN (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) bO (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) bP (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) bQ (G (P:=fun m:ℕ=>U 68719476735 (B m) 13 (B m)) bR T)))))))))))))))))))))))))))))))))))))))))))))))))
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,E5 g) (hs:C.size ≤ 13)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(4635266451:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,d7 d1 (G4 d1) (c4 k9 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp Pu i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:c4 k9 i=0
      . exact Or.inl hx0
      . by_cases hx1:c4 k9 i=d1
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (Og Q3 (Nat.le_of_not_lt h))
 have hfin:c4 (x1 C.gates k9) C.output=e0:=by
  rw [← Pt,c4,Ol,List.map_map]
  congr 1;unfold k9;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=y9 (Pf C.gates hF D0.1 D0.2.1 12 k9 (G4 d1) Q3 Yu hinv C.output hfin) hs
 rw [← D0.2.2] at hb
 exact Kk hb
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem cM (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (4635266451:ℕ).testBit (6*u.val+v.val)) C):14 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_125301__k14_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) (by omega) hr
def E7:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[0,9]⟩,⟨.or,[2,6]⟩,⟨.or,[7,10]⟩,⟨.or,[1,8]⟩,⟨.or,[3,12]⟩,⟨.and,[12,13]⟩,⟨.and,[4,10]⟩,⟨.or,[13,16]⟩,⟨.or,[16,18]⟩,⟨.not,[19]⟩,⟨.or,[17,21]⟩,⟨.or,[14,22]⟩,⟨.or,[15,20]⟩,⟨.and,[23,24]⟩],25⟩
theorem cE:PEqualNP.MetaComplexity.FanInTwo E7:=by
 intro g hg
 simp only [E7,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.V_meta_125301__k14_aux
open PEqualNP.Outside.V_meta_125301__k14_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_125301__k14 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 4635266451 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 4635266451 (6 * i.val + j.val)) C →
  14 ≤ C.size) := by
  refine ⟨⟨E7, cE, ?_, ?_, ?_⟩, fun C hb hrb hr => cM C hb hrb hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide
  · unfold PEqualNP.Represents.Represents
    decide +kernel
