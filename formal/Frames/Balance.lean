import Frames.Necessary

/-! Local consequences of the incidence axioms. -/
namespace Frames
open Fintype Function
namespace IsFrame
variable {I G B : Type} {r : B → Slot I G} {p : B → Tri (Cell I G)}
variable (d : IsFrame r p)

include d in
theorem agree {a b : B} (hc : r a = r b) {x : Cell I G} (ha : Has (p a) x)
    (hb : Has (p b) x) : a=b := by
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  have ne := d.misses a i
  rw [hi] at ne
  exact congrArg Prod.fst ((d.partition (r a) x ne).unique
    (y₁:=(a,i)) (y₂:=(b,j)) ⟨rfl,hi⟩ ⟨hc.symm,hj⟩)

include d in
theorem oneAt {b : B} {x y : Cell I G} (hx : Has (p b) x) (hy : Has (p b) y)
    (same : x.2.1 = y.2.1) : x=y := by
  obtain ⟨i,rfl⟩ := hx
  obtain ⟨j,rfl⟩ := hy
  exact congrArg (p b) (by_contra fun ne => d.transversal b i j ne same)

variable [Fintype I] [Fintype G]

include d in
theorem hasMark (b : B) : ∃ i, (p b i).1 = false := by
  classical
  by_cases test : (p b 0).1 = false
  · exact ⟨0,test⟩
  let x := p b 0
  let Y := {j : I // j ≠ x.2.1} × G
  let mark (y : Y) : Cell I G := (false,y.1.val,y.2)
  have link (y : Y) : ∃ a, Has (p a) x ∧ Has (p a) (mark y) :=
    (d.pairs x (mark y) y.1.property.symm).exists
  choose a ha using link
  have avoid (y : Y) : (r (a y)).1 ≠ x.2.1 := by
    obtain ⟨i,hi⟩ := (ha y).1
    rw [← hi];exact d.misses _ _
  let f (y : Y) : Y := (⟨(r (a y)).1,avoid y⟩,(r (a y)).2)
  have inj : Injective f := by
    intro y z e
    have hc : r (a y) = r (a z) :=
      congrArg (fun u : Y => (u.1.val,u.2)) e
    have eq := d.agree hc (ha y).1 (ha z).1
    have h := (ha z).2
    rw [← eq] at h
    have same : mark y = mark z := by
      by_contra ne
      obtain ⟨i,hi⟩ := (ha y).1
      have hh := d.closed _ _ _ ne rfl rfl (ha y).2 h i
      rw [hi] at hh
      exact test hh
    exact Prod.ext (Subtype.ext (congrArg (fun u : Cell I G => u.2.1) same))
      (congrArg (fun u : Cell I G => u.2.2) same)
  obtain ⟨y,hy⟩ := (Finite.surjective_of_injective inj)
    (⟨(r b).1,d.misses b 0⟩,(r b).2)
  have hc : r (a y) = r b := congrArg (fun u : Y => (u.1.val,u.2)) hy
  have eq := d.agree hc (ha y).1 (show Has (p b) x from ⟨0,rfl⟩)
  obtain ⟨i,hi⟩ := (ha y).2
  rw [eq] at hi
  exact ⟨i,by rw [hi]⟩

end IsFrame

theorem divisible (g n : ℕ) [NeZero g] (lo : 2 ≤ n) (h : ExistsFrame g n) :
    4 ≤ n ∧ 6 ∣ g*(n-1) := by
  obtain ⟨l,e⟩ := necessary g n lo h
  obtain ⟨B,_,r,p,d⟩ := h
  let i : Fin n := ⟨0,by omega⟩
  let c : Slot (Fin n) (Fin g) := (i,0)
  let Y := {j : Fin n // j ≠ i} × Fin g × Bool
  let W := {b : B // r b = c} × Fin 3
  let x (u : W) := p u.1.val u.2
  have valid (u : W) : (x u).2.1 ≠ i := by
    have hx := d.misses u.1.val u.2
    rw [u.1.property] at hx
    exact hx.symm
  let f (u : W) : Y := (⟨(x u).2.1,valid u⟩,(x u).2.2,(x u).1)
  have bi : Bijective f := by
    constructor
    · intro u v he
      have eq : x u = x v := congrArg (fun y : Y => (y.2.2,y.1.val,y.2.1)) he
      have hb := (d.partition c (x v) (valid v).symm).unique
        (y₁:=(u.1.val,u.2)) (y₂:=(v.1.val,v.2))
        ⟨u.1.property,eq⟩ ⟨v.1.property,rfl⟩
      exact Prod.ext (Subtype.ext (congrArg Prod.fst hb)) (Prod.mk.inj hb).2
    · rintro ⟨⟨j,hj⟩,a,b⟩
      obtain ⟨⟨w,k⟩,⟨hr,hp⟩,_⟩ := d.partition c (b,j,a) hj.symm
      change r w = c at hr
      change p w k = (b,j,a) at hp
      exact ⟨(⟨w,hr⟩,k),by simp [f,x,hp]⟩
  classical
  have eq := card_congr (Equiv.ofBijective f bi)
  simp only [W,Y,card_prod,card_subtype_compl (fun j => j=i),card_subtype_eq,
    card_fin,card_bool] at eq
  rw [← mul_assoc (n-1) g 2,mul_comm (n-1) g] at eq
  exact ⟨l,by omega⟩

end Frames
