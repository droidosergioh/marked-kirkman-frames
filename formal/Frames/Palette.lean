import Frames.Growth

/-! A color is a full set of intergroup pairs. The classes partition the
points outside the hole and may use several colors. A linear coordinate
on the colors turns the table into a marked frame. -/
namespace Frames
open Fintype
abbrev V4 := Cell (Fin 4) (Fin 2)
abbrev R4 (A : Type) := Slot (Fin 4) (A × Fin 2)

structure Palette (A : Type) [Fintype A] where
  B : Type
  [enum : Fintype B]
  r : B → R4 A
  p : B → Tri V4
  color : B → A
  num : card B = 32 * card A
  mark : ∀ b, MarkedTriple (fun x => x.1 = false) (p b)
  points : ∀ (c : R4 A) (x : V4), c.1 ≠ x.2.1 → ∃ b i, r b=c ∧ p b i=x
  pairs : ∀ a (x y : V4), x.2.1 ≠ y.2.1 → ∃ b i j, color b=a ∧ p b i=x ∧ p b j=y

attribute [instance] Palette.enum

namespace Palette
variable {A D : Type} [Fintype A] [Fintype D]

def stack (d : Palette A) (e : Palette D) : Palette (A ⊕ D) where
  B := d.B ⊕ e.B
  r := Sum.elim (fun b => ((d.r b).1,.inl (d.r b).2.1,(d.r b).2.2))
    (fun b => ((e.r b).1,.inr (e.r b).2.1,(e.r b).2.2))
  p := Sum.elim d.p e.p
  color := Sum.elim (fun b => .inl (d.color b)) (fun b => .inr (e.color b))
  num := by rw [card_sum,card_sum,d.num,e.num,mul_add]
  mark := by
    rintro (b|b)
    · exact d.mark b
    · exact e.mark b
  points := by
    rintro ⟨h,a|z,i⟩ x ne
    · obtain ⟨b,j,u,v⟩ := d.points (h,a,i) x ne
      exact ⟨.inl b,j,by simp [u],v⟩
    · obtain ⟨b,j,u,v⟩ := e.points (h,z,i) x ne
      exact ⟨.inr b,j,by simp [u],v⟩
  pairs := by
    rintro (a|a) x y ne
    · obtain ⟨b,i,j,w,u,v⟩ := d.pairs a x y ne
      exact ⟨.inl b,i,j,congrArg Sum.inl w,u,v⟩
    · obtain ⟨b,i,j,w,u,v⟩ := e.pairs a x y ne
      exact ⟨.inr b,i,j,congrArg Sum.inr w,u,v⟩

variable {t : ℕ}

theorem slope [NeZero t] (co : Nat.Coprime 6 t) (i j : Fin 4) (ne : i ≠ j) (u v : ZMod t) :
    ∃ x c : ZMod t, x + ↑i.val * c = u ∧ x + ↑j.val * c = v := by
  let a := i.castLE (show 4≤6 by decide)
  let b := j.castLE (show 4≤6 by decide)
  have diff : a ≠ b := fun he => ne (Fin.ext (congrArg (fun z : Fin 6 => z.val) he))
  obtain ⟨w,⟨hx,hy⟩,_⟩ := (Grid.overRing co).pair a b diff u v
  refine ⟨w.1,w.2,?_⟩
  simpa [Grid.overRing,Grid.lines,a,b,show i.val≠5 by omega,show j.val≠5 by omega]
    using And.intro hx hy

def lift (e : A ≃ ZMod t) (x : ZMod t) (c : A) (u : V4) : Cell (Fin 4) (A × Fin 2) :=
  (u.1,u.2.1,e.symm (x+↑u.2.1.val * e c),u.2.2)

def develop [NeZero t] (d : Palette A) (e : A ≃ ZMod t) (co : Nat.Coprime 6 t) :
    Plan (Fin 4) (A × Fin 2) where
  B := d.B × ZMod t
  r b := d.r b.1
  p b i := lift e b.2 (d.color b.1) (d.p b.1 i)
  num := by
    have sz : card A=t := (card_congr e).trans (ZMod.card _)
    rw [card_prod,card_prod,d.num,sz,ZMod.card,card_fin,card_fin]
    ring
  mark b := d.mark b.1
  points := by
    rintro c ⟨m,j,x,u⟩ ne
    obtain ⟨b,i,hr,hp⟩ := d.points c (m,j,u) ne
    refine ⟨(b,e x-↑j.val*e (d.color b)),i,hr,?_⟩
    simp [hp,lift]
  pairs := by
    rintro ⟨m,h,u,a⟩ ⟨l,k,v,z⟩ ne
    obtain ⟨x,c,hx,hy⟩ := slope co h k ne (e u) (e v)
    obtain ⟨b,i,j,cc,hp,hq⟩ := d.pairs (e.symm c) (m,h,a) (l,k,z) ne
    exact ⟨(b,x),i,j,by simp [lift,cc,hp,hx],by simp [lift,cc,hq,hy]⟩

theorem produce [NeZero t] (d : Palette A) (size : card A=t)
    (co : Nat.Coprime 6 t) : Family (2*t) 4 := by
  let e : A ≃ ZMod t := equivOfCardEq (size.trans (ZMod.card t).symm)
  exact (d.develop e co).asFamily (by simp [size,mul_comm]) (card_fin 4)

end Palette
end Frames
