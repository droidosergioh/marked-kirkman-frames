import Frames.Balance

/-! The binary obstruction for four groups of size four.
In the class indexed by (h,b), L h b i j x y is the label in group i of
the block whose two layer indicators in i,j are x and y. -/
namespace Frames.Obstruction
abbrev P := Fin 4

structure Valid (h i j : P) : Prop where
  hi : h ≠ i
  hj : h ≠ j
  ij : i ≠ j

theorem Valid.swap {h i j : P} (t : Valid h i j) : Valid h j i :=
  ⟨t.hj,t.hi,t.ij.symm⟩

structure Pattern where
  L : P → Bool → P → P → Bool → Bool → Bool
  flip : ∀ {h i j}, Valid h i j → ∀ b x y z, y ≠ z → L h b i j x y ≠ L h b i j x z
  turn : ∀ {h i j k}, Valid h i j → Valid h i k → j ≠ k → ∀ b x y,
    L h b i j x y = L h b i k x (x ^^ y)
  pair : ∀ {h l i j}, Valid h i j → Valid l i j → ∀ b c x y,
    (h ≠ l ∨ b ≠ c) → L h b i j x y = L l c i j x y → L h b j i y x ≠ L l c j i y x

theorem bits : ∀ a b c : Bool, a ≠ b → (c=a ∨ c=b) := by decide
theorem switch : ∀ a b c d : Bool, a ≠ b → c ≠ d → (a=c ↔ b=d) := by decide
theorem compareBits : ∀ a b c d : Bool, (a=c ↔ b=d) → (a=b ↔ c=d) := by decide

theorem balance : ∀ a b c d : Bool × Bool,
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → (a.1=b.1 ↔ c.1=d.1) := by decide

theorem avoid : ∀ i j k : P, ∃ l : P, i ≠ l ∧ j ≠ l ∧ k ≠ l := by decide
theorem rest : ∀ i : P, ∃ a b c : P,
    i ≠ a ∧ i ≠ b ∧ i ≠ c ∧ a ≠ b ∧ b ≠ c ∧ c ≠ a := by decide

namespace Pattern
variable (d : Pattern) {h k i j l : P}

def D (h i j : P) (x : Bool) : Prop :=
  d.L h false i j x false ≠ d.L h true i j x false

theorem classPair (u : Valid h i j) (v : Valid k i j) (x y b c : Bool)
    (diff : h ≠ k ∨ b ≠ c) :
    (d.L h b i j x y,d.L h b j i y x) ≠ (d.L k c i j x y,d.L k c j i y x) := by
  intro e
  exact d.pair u v b c x y diff (Prod.mk.inj e).1 (Prod.mk.inj e).2

theorem changeHole (u : Valid h i j) (v : Valid k i j) (x : Bool) :
    d.D h i j x ↔ d.D k i j x := by
  by_cases hk : h=k
  · subst k; rfl
  exact not_congr (balance _ _ _ _
    (d.classPair u u x false false true (Or.inr (by decide)))
    (d.classPair u v x false false false (Or.inl hk))
    (d.classPair u v x false false true (Or.inl hk))
    (d.classPair u v x false true false (Or.inl hk))
    (d.classPair u v x false true true (Or.inl hk))
    (d.classPair v v x false false true (Or.inr (by decide))))

theorem changeNeighbor (u : Valid h i j) (v : Valid h i k) (x : Bool) :
    d.D h i j x ↔ d.D h i k x := by
  by_cases jk : j=k
  · subst k; rfl
  unfold D
  rw [d.turn u v jk false x false,d.turn u v jk true x false]
  cases x
  · rfl
  · exact not_congr (switch _ _ _ _
      (d.flip v false true _ false (by decide)) (d.flip v true true _ false (by decide)))

def changes (i : P) (x : Bool) := ∀ h j : P, Valid h i j → d.D h i j x

theorem same (u : Valid h i j) (x : Bool) : d.D h i j x ↔ d.changes i x := by
  refine ⟨?_,fun a => a h j u⟩
  intro e k a w
  obtain ⟨z,iz,hz,kz⟩ := avoid i h k
  have v : Valid h i z := ⟨u.hi,hz,iz⟩
  have t : Valid k i z := ⟨w.hi,kz,iz⟩
  exact (d.changeNeighbor t w x).mp
    ((d.changeHole v t x).mp ((d.changeNeighbor u v x).mp e))

theorem common (u : Valid h i j) (b c x y : Bool) :
    d.L h b i j x y = d.L h c i j x y ↔
      d.L h b i j x false = d.L h c i j x false := by
  by_cases z : y=false
  · subst y; rfl
  exact switch _ _ _ _ (d.flip u b x y false z) (d.flip u c x y false z)

theorem atLeast (ij : i ≠ j) (x y : Bool) : d.changes i x ∨ d.changes j y := by
  obtain ⟨h,ih,jh,_⟩ := avoid i j j
  have u : Valid h i j := ⟨ih.symm,jh.symm,ij⟩
  rw [← d.same u x,← d.same u.swap y]
  by_cases eq : d.L h false i j x y = d.L h true i j x y
  · exact Or.inr (fun e => d.pair u u false true x y (Or.inr (by decide)) eq
      ((d.common u.swap false true y x).mpr e))
  · exact Or.inl (fun e => eq ((d.common u false true x y).mpr e))

theorem select : ∃ i : P, (d.changes i false ↔ d.changes i true) ∧
    ∀ j, i ≠ j → ∃ y, d.changes j y := by
  by_cases all : ∀ j, ∃ y, d.changes j y
  · by_cases okay : ∀ x, d.changes 0 x
    · exact ⟨0,iff_of_true (okay _) (okay _),fun j _ => all j⟩
    obtain ⟨x,hx⟩ := not_forall.mp okay
    have e (y) := (d.atLeast (show (0:P) ≠ 1 by decide) x y).resolve_left hx
    exact ⟨1,iff_of_true (e _) (e _),fun j _ => all j⟩
  · obtain ⟨i,hi⟩ := not_forall.mp all
    have no (x) : ¬d.changes i x := fun a => hi ⟨x,a⟩
    exact ⟨i,iff_of_false (no _) (no _),fun j ij =>
      ⟨false,(d.atLeast ij false false).resolve_left (no false)⟩⟩

def slope (h : P) (b : Bool) (i j : P) : Prop :=
  d.L h b i j false false = d.L h b i j true false

theorem classSlope (u : Valid h i j) (e : d.changes i false ↔ d.changes i true) (b : Bool) :
    d.slope h false i j ↔ d.slope h b i j := by
  cases b
  · rfl
  unfold slope
  apply compareBits
  have a := (d.same u false).trans (e.trans (d.same u true).symm)
  exact not_iff_not.mp a

theorem neighborSlope (u : Valid h i j) (v : Valid k i j) (hk : h ≠ k)
    (e : d.changes i false ↔ d.changes i true) (existsChange : ∃ y, d.changes j y) :
    d.slope h false i j ↔ d.slope k false i j := by
  obtain ⟨y,hy⟩ := existsChange
  obtain ⟨c,hc⟩ : ∃ c, d.L h false j i y false = d.L k c j i y false := by
    rcases bits _ _ (d.L h false j i y false) (hy k i v.swap) with a|a
    · exact ⟨false,a⟩
    · exact ⟨true,a⟩
  have diff (x) : d.L h false i j x y ≠ d.L k c i j x y := by
    apply d.pair u.swap v.swap false c y x (Or.inl hk)
    cases x
    · exact hc
    exact (switch _ _ _ _ (d.flip u.swap false y false true (by decide))
      (d.flip v.swap c y false true (by decide))).mp hc
  have diff0 (x) : d.L h false i j x false ≠ d.L k c i j x false := by
    cases y
    · exact diff x
    exact fun a => diff x ((switch _ _ _ _ (d.flip u false x false true (by decide))
      (d.flip v c x false true (by decide))).mp a)
  exact (switch _ _ _ _ (diff0 false) (diff0 true)).trans (d.classSlope v e c).symm

theorem different (u : Valid h i j) (v : Valid h i k) (jk : j ≠ k) :
    d.slope h false i j ↔ ¬d.slope h false i k := by
  unfold slope
  rw [d.turn u v jk false false false,d.turn u v jk false true false]
  have ne := d.flip v false true true false (by decide)
  have f : ∀ a b c : Bool, b ≠ c → (a=b ↔ a≠c) := by decide
  exact f _ _ _ ne

include d in
theorem impossible : False := by
  obtain ⟨i,e,c⟩ := d.select
  obtain ⟨x,y,z,ix,iy,iz,xy,yz,zx⟩ := rest i
  have xy' : Valid x i y := ⟨ix.symm,xy,iy⟩
  have yx' : Valid y i x := ⟨iy.symm,xy.symm,ix⟩
  have yz' : Valid y i z := ⟨iy.symm,yz,iz⟩
  have zy' : Valid z i y := ⟨iz.symm,yz.symm,iy⟩
  have zx' : Valid z i x := ⟨iz.symm,zx,ix⟩
  have xz' : Valid x i z := ⟨ix.symm,zx.symm,iz⟩
  have a := d.different xy' xz' yz
  have b := d.different yz' yx' zx
  have f := d.different zx' zy' xy
  have u := d.neighborSlope xy' zy' zx.symm e (c _ iy)
  have v := d.neighborSlope yz' xz' xy.symm e (c _ iz)
  have w := d.neighborSlope zx' yx' yz.symm e (c _ ix)
  rw [← v,b,not_not,← w,f,← u] at a
  exact iff_not_self a

end Pattern
end Frames.Obstruction
