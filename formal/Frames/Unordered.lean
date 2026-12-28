import Frames.Spectrum

/-!
A statement using ordinary sets of triples on a prescribed point set and
partition, with a prescribed half of each group marked. No class size or
count of classes missing a particular group is specified in the definition.
-/

namespace UniformReview
open Fintype Function
abbrev ClassOf (X : Type) := Finset (Finset X)
abbrev Family (n : ℕ) (X : Type) := Fin n → Finset (ClassOf X)
abbrev Point (g n : ℕ) := Frames.Cell (Fin n) (Fin g)

variable {X : Type} {g n : ℕ}

/-- The fiber of each group label consists of 2g points, g of them marked. -/
def Balanced [Fintype X] (g : ℕ) (q : X → Fin n) (S : Finset X) : Prop :=
  ∀ i, (Finset.univ.filter (fun x => q x = i)).card = 2*g ∧
       (S.filter (fun x => q x = i)).card = g

/-- R i is the set of partial parallel classes missing group i. Each class
partitions all points outside i and contains only transversal triples. Each
pair from different groups belongs to a unique triple in a unique class. -/
def IsKirkmanFrame (q : X → Fin n) (R : Family n X) : Prop :=
  (∀ i, ∀ c ∈ R i, ∀ b ∈ c, b.card = 3 ∧
    (∀ x ∈ b, q x ≠ i) ∧ (∀ x ∈ b, ∀ y ∈ b, x ≠ y → q x ≠ q y)) ∧
  (∀ i, ∀ c ∈ R i, ∀ x, q x ≠ i → ∃! b, b ∈ c ∧ x ∈ b) ∧
  (∀ x y, q x ≠ q y → ∃! z : Fin n × ClassOf X × Finset X,
    z.2.1 ∈ R z.1 ∧ z.2.2 ∈ z.2.1 ∧ x ∈ z.2.2 ∧ y ∈ z.2.2)

/-- The triples wholly in S cover every pair of its members from different groups. -/
def IsSubdesign (q : X → Fin n) (R : Family n X) (S : Finset X) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, q x ≠ q y →
    ∃! b : Finset X, (∃ i, ∃ c ∈ R i, b ∈ c) ∧ b ⊆ S ∧ x ∈ b ∧ y ∈ b

variable {q : X → Fin n} {R : Family n X} {S : Finset X}

/-- Label each marked and unmarked half of each group separately. -/
theorem relabel [Fintype X] (H : Balanced g q S) :
    ∃ e : X ≃ Point g n, (∀ x, (e x).2.1 = q x) ∧
      (∀ x, (e x).1 = false ↔ x ∈ S) := by
  classical
  let color (x : X) := if x ∈ S then false else true
  let f (x : X) := (color x,q x)
  have size (a : Bool × Fin n) : card {x : X // f x = a} = g := by
    rcases a with ⟨b,i⟩
    rw [Fintype.card_subtype]
    have eq : Finset.univ.filter (fun x => f x = (false,i)) =
        S.filter (fun x => q x = i) := by
      ext x
      by_cases h : x ∈ S <;> simp [f,color,h]
    cases b
    · exact eq ▸ (H i).2
    have e : Finset.univ.filter (fun x => f x = (true,i)) =
        (Finset.univ.filter (fun x => q x = i)) \ (S.filter (fun x => q x = i)) := by
      ext x
      by_cases h : x ∈ S <;> by_cases k : q x = i <;> simp [f,color,h,k]
    have sub : S.filter (fun x => q x = i) ⊆ Finset.univ.filter (fun x => q x = i) := by
      intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hx).2⟩
    rw [e,Finset.card_sdiff_of_subset sub,(H i).1,(H i).2]
    omega
  let e (a) := Fintype.equivFinOfCardEq (size a)
  let d := (Equiv.sigmaFiberEquiv f).symm.trans (Equiv.sigmaCongrRight e)
  let p : (Σ _ : Bool × Fin n, Fin g) ≃ Point g n :=
    ⟨fun z => (z.1.1,z.1.2,z.2),fun z => ⟨(z.1,z.2.1),z.2.2⟩,
      by rintro ⟨⟨a,b⟩,c⟩; rfl, by intro x; rfl⟩
  refine ⟨d.trans p,fun x => rfl,?_⟩
  intro x
  change color x = false ↔ x ∈ S
  simp [color]

section Count

abbrev Rounds (R : Family n X) := Σ i : Fin n, ↥(R i)

theorem round_ext {s t : Rounds R} (e : s.1 = t.1) (f : s.2.val = t.2.val) : s = t := by
  rcases s with ⟨i,c⟩
  rcases t with ⟨j,d⟩
  change i = j at e
  subst j
  have : c = d := Subtype.ext f
  subst d
  rfl

/-- Count the partners of a point x. There are two in each class in which
x occurs, and every point outside its group occurs as a partner once. -/
theorem partners [Fintype X] (H : Balanced g q S) (K : IsKirkmanFrame q R) (x : X) :
    card {s : Rounds R // s.1 ≠ q x} = (n-1)*g := by
  classical
  let Z := {s : Rounds R // s.1 ≠ q x}
  have uniq (s : Z) := K.2.1 s.val.1 s.val.2.val s.val.2.property x s.property.symm
  let B (s : Z) := Classical.choose (uniq s).exists
  have spec (s : Z) : B s ∈ s.val.2.val ∧ x ∈ B s := Classical.choose_spec (uniq s).exists
  let M (s : Z) := (B s).erase x
  have dis : (↑(Finset.univ : Finset Z) : Set Z).PairwiseDisjoint M := by
    intro s _ t _ ne
    apply Finset.disjoint_left.mpr
    intro y ys yt
    obtain ⟨yx,a⟩ := Finset.mem_erase.mp ys
    have b := (Finset.mem_erase.mp yt).2
    have diff := (K.1 _ _ s.val.2.property _ (spec s).1).2.2 x (spec s).2 y a yx.symm
    have same : (s.val.1,s.val.2.val,B s) = (t.val.1,t.val.2.val,B t) :=
      (K.2.2 x y diff).unique
        ⟨s.val.2.property,(spec s).1,(spec s).2,a⟩
        ⟨t.val.2.property,(spec t).1,(spec t).2,b⟩
    exact ne (Subtype.ext (round_ext (congrArg Prod.fst same)
      (congrArg (fun z => z.2.1) same)))
  have covers : Finset.univ.biUnion M = Finset.univ.filter (fun y => q y ≠ q x) := by
    ext y
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, M, Finset.mem_erase,
      Finset.mem_filter]
    constructor
    · rintro ⟨s,h,hy⟩
      exact (K.1 _ _ s.val.2.property _ (spec s).1).2.2 y hy x (spec s).2 h
    · intro ne
      obtain ⟨⟨i,c,b⟩,hc,hb,hx,hy⟩ := (K.2.2 x y ne.symm).exists
      let z : Z := ⟨⟨i,⟨c,hc⟩⟩,((K.1 i c hc b hb).2.1 x hx).symm⟩
      have eq : B z = b := (uniq z).unique (spec z) ⟨hb,hx⟩
      exact ⟨z,fun h => ne (congrArg q h),eq.symm ▸ hy⟩
  have size (s : Z) (_ : s ∈ (Finset.univ : Finset Z)) : (M s).card = 2 := by
    rw [show M s = (B s).erase x from rfl,Finset.card_erase_of_mem (spec s).2,
      (K.1 _ _ s.val.2.property _ (spec s).1).1]
  obtain ⟨e,_,_⟩ := relabel H
  have num : card X = n*g*2 := by
    rw [Fintype.card_congr e]
    simp only [Point,Frames.Cell,Frames.Slot,card_prod,card_bool,card_fin]
    ring
  have out : (Finset.univ.filter (fun y => q y ≠ q x)).card = n*g*2 - 2*g := by
    change (Finset.univ.filter (fun y => ¬q y = q x)).card = _
    rw [← Fintype.card_subtype, Fintype.card_subtype_compl, Fintype.card_subtype, num,
      (H (q x)).1]
  have z := congrArg Finset.card covers
  rw [Finset.card_biUnion dis, Finset.sum_const_nat size, Finset.card_univ,out] at z
  change card Z = _
  rw [Nat.sub_mul,one_mul]
  omega

/-- The number g of classes missing each group is forced. -/
theorem missingCount [Fintype X] (H : Balanced g q S) (K : IsKirkmanFrame q R)
    (pos : 0 < g) (groups : 2 ≤ n) (i : Fin n) : (R i).card = g := by
  classical
  have eq (j : Fin n) : card (Rounds R) = (n-1)*g + (R j).card := by
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (Finset.univ.filter
      (fun x => q x = j)).card from (H j).1.symm ▸ Nat.mul_pos (by decide) pos)
    have h := partners H K x
    rw [(Finset.mem_filter.mp hx).2] at h
    let proj : {s : Rounds R // s.1 = j} → ↥(R j) :=
      fun s => ⟨s.val.2.val,Eq.mp (congrArg (fun k => s.val.2.val ∈ R k) s.property) s.val.2.property⟩
    have bij : Bijective proj := by
      constructor
      · intro a b same
        exact Subtype.ext (round_ext (a.property.trans b.property.symm) (congrArg Subtype.val same))
      · intro c
        exact ⟨⟨⟨j,c⟩,rfl⟩,rfl⟩
    have count := Fintype.card_congr (Equiv.ofBijective proj bij)
    rw [Fintype.card_coe] at count
    have le := Fintype.card_subtype_le (fun s : Rounds R => s.1 = j)
    change card {s : Rounds R // ¬ s.1 = j} = _ at h
    rw [Fintype.card_subtype_compl,count] at h
    omega
  have same (j : Fin n) (_ : j ∈ (Finset.univ : Finset (Fin n))) : (R j).card = (R i).card :=
    Nat.add_left_cancel ((eq j).symm.trans (eq i))
  have all : card (Rounds R) = n * (R i).card := by
    simp only [Rounds,Fintype.card_sigma, Fintype.card_coe]
    rw [Finset.sum_const_nat same, Finset.card_univ, card_fin]
  apply Nat.eq_of_mul_eq_mul_left (show 0 < n-1 by omega)
  calc
    (n-1) * (R i).card = n * (R i).card - (R i).card := by rw [Nat.sub_mul,one_mul]
    _ = (n-1)*g := by rw [← all,eq i,Nat.add_sub_cancel]

end Count

section Indexing

open Frames

abbrev Blocks (R : Family n X) := Σ s : Rounds R, ↥s.2.val

theorem block_ext {b t : Blocks R} (e : b.1 = t.1) (f : b.2.val = t.2.val) : b = t := by
  rcases b with ⟨i,c⟩
  rcases t with ⟨j,d⟩
  change i = j at e
  subst j
  have : c = d := Subtype.ext f
  subst d
  rfl

/-- Assign labels to the g classes missing each group and the three positions
in each block. The number of blocks and labels were not part of the hypothesis. -/
theorem toOrdered [Fintype X] (H : Balanced g q S) (K : IsKirkmanFrame q R)
    (J : IsSubdesign q R S) (pos : 0 < g) (groups : 2 ≤ n) : ExistsFrame g n := by
  classical
  obtain ⟨e,group,mark⟩ := relabel H
  have qe (x : Point g n) : q (e.symm x) = x.2.1 := by rw [← group,e.apply_symm_apply]
  have se (x : Point g n) : e.symm x ∈ S ↔ x.1 = false := by rw [← mark,e.apply_symm_apply]
  let C (i : Fin n) := Fintype.equivFinOfCardEq
    ((Fintype.card_coe (R i)).trans (missingCount H K pos groups i))
  let A (s : Rounds R) := (s.1,C s.1 s.2)
  have bij : Bijective A := by
    constructor
    · rintro ⟨i,c⟩ ⟨j,d⟩ h
      have ei : i = j := congrArg Prod.fst h
      subst j
      have hd : c = d := (C i).injective (congrArg Prod.snd h)
      subst d
      rfl
    · rintro ⟨i,j⟩
      exact ⟨⟨i,(C i).symm j⟩,Prod.ext rfl ((C i).apply_symm_apply j)⟩
  let r (b : Blocks R) := A b.1
  have sz (b : Blocks R) : card ↥b.2.val = 3 :=
    (Fintype.card_coe _).trans (K.1 _ _ b.1.2.property _ b.2.property).1
  let T (b : Blocks R) := (Fintype.equivFinOfCardEq (sz b)).symm
  let p (b : Blocks R) (j : Fin 3) := e (T b j).val
  have enter (b : Blocks R) (x : Point g n) :
      Has (p b) x ↔ e.symm x ∈ b.2.val := by
    constructor
    · rintro ⟨j,rfl⟩
      unfold p
      rw [e.symm_apply_apply]
      exact (T b j).property
    · intro hx
      obtain ⟨j,hj⟩ := (T b).surjective ⟨e.symm x,hx⟩
      exact ⟨j,by unfold p; rw [hj]; exact e.apply_symm_apply x⟩
  let loc (b : Blocks R) := (b.1.1,b.1.2.val,b.2.val)
  have linj : Injective loc := fun b t eq =>
    block_ext (round_ext (congrArg Prod.fst eq) (congrArg (fun z => z.2.1) eq))
      (congrArg (fun z => z.2.2) eq)
  have bridge (b : Blocks R) (x y : Point g n) (hx : Has (p b) x) (hy : Has (p b) y) :
      (loc b).2.1 ∈ R (loc b).1 ∧ (loc b).2.2 ∈ (loc b).2.1 ∧
        e.symm x ∈ (loc b).2.2 ∧ e.symm y ∈ (loc b).2.2 :=
    ⟨b.1.2.property,b.2.property,(enter b x).mp hx,(enter b y).mp hy⟩
  refine ⟨Blocks R,inferInstance,r,p,⟨?_,?_,?_,?_,?_⟩⟩
  · intro b j
    unfold p
    rw [group]
    exact ((K.1 _ _ b.1.2.property _ b.2.property).2.1 _ (T b j).property).symm
  · intro c x ne
    obtain ⟨s,rfl⟩ := bij.2 c
    have d : q (e.symm x) ≠ s.1 := by rw [qe]; exact ne.symm
    obtain ⟨t,⟨ht,hx⟩,uniq⟩ := K.2.1 _ _ s.2.property _ d
    let b : Blocks R := ⟨s,⟨t,ht⟩⟩
    obtain ⟨j,hj⟩ := (enter b x).mpr hx
    refine ⟨(b,j),⟨rfl,hj⟩,?_⟩
    rintro ⟨a,k⟩ ⟨ha,hk⟩
    change p a k = x at hk
    have same : a.1 = s := bij.1 ha
    have mem : a.2.val ∈ s.2.val := by rw [← same];exact a.2.property
    have eq : a = b := block_ext same (uniq _ ⟨mem,(enter a x).mp ⟨k,hk⟩⟩)
    subst a
    exact Prod.ext rfl ((T b).injective (Subtype.ext (e.injective (hk.trans hj.symm))))
  · intro b i j ne
    unfold p
    rw [group,group]
    exact (K.1 _ _ b.1.2.property _ b.2.property).2.2 _ (T b i).property _ (T b j).property
      (fun h => ne ((T b).injective (Subtype.ext h)))
  · intro x y ne
    have diff : q (e.symm x) ≠ q (e.symm y) := by rwa [qe,qe]
    obtain ⟨⟨i,c,t⟩,⟨hc,ht,hx,hy⟩,uniq⟩ := K.2.2 _ _ diff
    let b : Blocks R := ⟨⟨i,⟨c,hc⟩⟩,⟨t,ht⟩⟩
    refine ⟨b,⟨(enter b x).mpr hx,(enter b y).mpr hy⟩,?_⟩
    rintro a ⟨xa,ya⟩
    exact linj (uniq (loc a) (bridge a x y xa ya))
  · intro b x y ne hx hy xb yb j
    have diff := (K.1 _ _ b.1.2.property _ b.2.property).2.2 _ ((enter b x).mp xb)
      _ ((enter b y).mp yb) (e.symm.injective.ne ne)
    obtain ⟨t,⟨i,c,hc,ht⟩,sub,xt,yt⟩ :=
      (J _ ((se x).mpr hx) _ ((se y).mpr hy) diff).exists
    have he : loc b = (i,c,t) :=
      (K.2.2 _ _ diff).unique (bridge b x y xb yb) ⟨hc,ht,xt,yt⟩
    have eq : b.2.val = t := congrArg (fun z => z.2.2) he
    apply (mark _).mpr
    apply sub
    rw [← eq]
    exact (T b j).property

end Indexing

section Forget

open Frames

/-- Transport the indexed frame to the specified groups. The classes and
triples that result are finite sets. Every marked cross pair is checked. -/
theorem toSets [Fintype X] (H : Balanced g q S) (input : ExistsFrame g n) :
    ∃ R : Family n X, IsKirkmanFrame q R ∧ IsSubdesign q R S := by
  classical
  obtain ⟨E,iE,r,p,D⟩ := input
  obtain ⟨e,group,mark⟩ := relabel H
  let B (b : E) : Finset X := Finset.univ.image (fun i => e.symm (p b i))
  let C (s : Fin n × Fin g) : ClassOf X :=
    (Finset.univ.filter (fun b => r b = s)).image B
  let R : Family n X := fun i => Finset.univ.image (fun j => C (i,j))
  have inclass (b : E) : B b ∈ C (r b) :=
    Finset.mem_image.mpr ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩,rfl⟩
  have out (b : E) : C (r b) ∈ R (r b).1 :=
    Finset.mem_image.mpr ⟨(r b).2,Finset.mem_univ _,rfl⟩
  have chooseC (i : Fin n) (c : ClassOf X) (hc : c ∈ R i) :
      ∃ j, C (i,j) = c := by
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hc
    exact ⟨j,hj⟩
  have chooseB (s) (a : Finset X) (ha : a ∈ C s) : ∃ b, r b = s ∧ B b = a := by
    obtain ⟨b,hb,h⟩ := Finset.mem_image.mp ha
    exact ⟨b,(Finset.mem_filter.mp hb).2,h⟩
  have get (b : E) (x : X) : x ∈ B b ↔ Has (p b) (e x) := by
    simp only [B,Finset.mem_image,Finset.mem_univ,true_and,Has,
      Equiv.symm_apply_eq]
  have two (x y : X) (ne : q x ≠ q y) : ∃! b, x ∈ B b ∧ y ∈ B b := by
    have d : (e x).2.1 ≠ (e y).2.1 := by rwa [group,group]
    simpa only [get] using D.pairs (e x) (e y) d
  have K : IsKirkmanFrame q R := by
    refine ⟨?_,?_,?_⟩
    · intro i c hc a ha
      obtain ⟨j,rfl⟩ := chooseC i c hc
      obtain ⟨b,hb,rfl⟩ := chooseB _ a ha
      refine ⟨?_,?_,?_⟩
      · have inj : Injective (fun t => e.symm (p b t)) := by
          intro t s eq
          by_contra ne
          exact D.transversal b t s ne (congrArg (fun z => z.2.1) (e.symm.injective eq))
        rw [show B b = _ from rfl,Finset.card_image_of_injective _ inj,Finset.card_univ,card_fin]
      · intro x hx
        obtain ⟨t,ht⟩ := (get b x).mp hx
        have h := D.misses b t
        rw [hb,ht,group] at h
        exact h.symm
      · intro x hx y hy ne
        obtain ⟨t,ht⟩ := (get b x).mp hx
        obtain ⟨s,hs⟩ := (get b y).mp hy
        have d : t ≠ s := fun h =>
          ne (e.injective (ht.symm.trans ((congrArg (p b) h).trans hs)))
        have h := D.transversal b t s d
        rwa [ht,hs,group,group] at h
    · intro i c hc x ne
      obtain ⟨j,rfl⟩ := chooseC i c hc
      have d : i ≠ (e x).2.1 := by rw [group];exact ne.symm
      obtain ⟨⟨b,t⟩,⟨hb,ht⟩,uniq⟩ := D.partition (i,j) (e x) d
      change r b = (i,j) at hb
      refine ⟨B b,⟨hb ▸ inclass b,(get b x).mpr ⟨t,ht⟩⟩,?_⟩
      rintro a ⟨ha,hx⟩
      obtain ⟨z,hz,rfl⟩ := chooseB _ a ha
      obtain ⟨k,hk⟩ := (get z x).mp hx
      exact congrArg B (congrArg Prod.fst (uniq (z,k) ⟨hz,hk⟩))
    · intro x y ne
      obtain ⟨b,⟨hx,hy⟩,uniq⟩ := two x y ne
      refine ⟨((r b).1,C (r b),B b),⟨out b,inclass b,hx,hy⟩,?_⟩
      rintro ⟨i,c,a⟩ ⟨hc,ha,xa,ya⟩
      obtain ⟨j,rfl⟩ := chooseC i c hc
      obtain ⟨z,hz,rfl⟩ := chooseB _ a ha
      have eq := uniq z ⟨xa,ya⟩
      subst z
      rw [hz]
  refine ⟨R,K,?_⟩
  intro x mx y my ne
  obtain ⟨b,⟨hx,hy⟩,uniq⟩ := two x y ne
  refine ⟨B b,⟨⟨_,_,out b,inclass b⟩,?_,hx,hy⟩,?_⟩
  · intro z hz
    obtain ⟨t,ht⟩ := (get b z).mp hz
    have h := D.closed b (e x) (e y) (e.injective.ne (fun a => ne (congrArg q a)))
      ((mark x).mpr mx) ((mark y).mpr my) ((get b x).mp hx) ((get b y).mp hy) t
    rw [ht] at h
    exact (mark z).mp h
  · rintro a ⟨⟨i,c,hc,ha⟩,_,xa,ya⟩
    obtain ⟨j,rfl⟩ := chooseC i c hc
    obtain ⟨z,_,rfl⟩ := chooseB _ a ha
    exact congrArg B (uniq z ⟨xa,ya⟩)

end Forget

/-- The two formulations agree for arbitrary labelled equal groups and marks. -/
theorem formulations [Fintype X] (H : Balanced g q S) (pos : 0 < g) (groups : 2 ≤ n) :
    (∃ R : Family n X, IsKirkmanFrame q R ∧ IsSubdesign q R S) ↔
      Frames.ExistsFrame g n := by
  constructor
  · rintro ⟨R,K,J⟩
    exact toOrdered H K J pos groups
  · exact toSets H

/-- The full spectrum on any finite set partitioned into n groups of size 2g,
with any prescribed subset of g points in each group. -/
theorem setSpectrum [Fintype X] (H : Balanced g q S) (pos : 0 < g) (groups : 2 ≤ n) :
    (∃ R : Fin n → Finset (Finset (Finset X)), IsKirkmanFrame q R ∧ IsSubdesign q R S) ↔
      4 ≤ n ∧ 6 ∣ g * (n-1) ∧ (g ≠ 2 ∨ n ≠ 4) :=
  (formulations H pos groups).trans (Frames.completeSpectrum g n pos groups)

end UniformReview
