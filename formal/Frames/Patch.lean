import Frames.Master

/-! Relabel a local frame and combine local lists. Only the coverage
needed from a given list is asserted before assembly. -/

namespace Frames
open Fintype

structure Patch (I G : Type) where
  B : Type
  [enum : Fintype B]
  r : B → Slot I G
  p : B → Tri (Cell I G)
  mark : ∀ b, MarkedTriple (fun x => x.1 = false) (p b)

attribute [instance] Patch.enum

namespace Patch
variable {I G K L H : Type}

def covers (d : Patch I G) (x y : Slot I G) : Prop :=
  (∀ a, ∃ b i, d.r b = x ∧ d.p b i = (a,y)) ∧
  ∀ a c, ∃ b i j, d.p b i = (a,x) ∧ d.p b j = (c,y)

def push [Fintype K] [Fintype L] (d : Plan K L) (f : Slot K L → Slot I G) : Patch I G where
  B := d.B
  r b := f (d.r b)
  p b i := ((d.p b i).1,f (d.p b i).2)
  mark := d.mark

theorem onImage [Fintype K] [Fintype L] (d : Plan K L) (f : Slot K L → Slot I G)
    (x y : Slot K L) (ne : x.1 ≠ y.1) : (push d f).covers (f x) (f y) := by
  constructor
  · intro a
    obtain ⟨b,i,hr,hp⟩ := d.points x (a,y) ne
    exact ⟨b,i,congrArg f hr,by simp [push,hp]⟩
  · intro a c
    obtain ⟨b,i,j,hi,hj⟩ := d.pairs (a,x) (c,y) ne
    exact ⟨b,i,j,by simp [push,hi],by simp [push,hj]⟩

def join [Fintype H] (d : H → Patch I G) : Patch I G where
  B := Σ i, (d i).B
  r b := (d b.1).r b.2
  p b := (d b.1).p b.2
  mark b := (d b.1).mark b.2

theorem joinCovers [Fintype H] {d : H → Patch I G} {x y : Slot I G} (t : H)
    (h : (d t).covers x y) : (join d).covers x y := by
  constructor
  · intro a
    obtain ⟨b,i,w⟩ := h.1 a
    exact ⟨⟨t,b⟩,i,w⟩
  · intro a c
    obtain ⟨b,i,j,w⟩ := h.2 a c
    exact ⟨⟨t,b⟩,i,j,w⟩

def append (d e : Patch I G) : Patch I G where
  B := d.B ⊕ e.B
  r := Sum.elim d.r e.r
  p := Sum.elim d.p e.p
  mark b := by cases b with
    | inl t => exact d.mark t
    | inr t => exact e.mark t

theorem left {d e : Patch I G} {x y : Slot I G} (h : d.covers x y) :
    (append d e).covers x y := by
  constructor
  · intro a
    obtain ⟨b,i,w⟩ := h.1 a
    exact ⟨.inl b,i,w⟩
  · intro a c
    obtain ⟨b,i,j,w⟩ := h.2 a c
    exact ⟨.inl b,i,j,w⟩

theorem right {d e : Patch I G} {x y : Slot I G} (h : e.covers x y) :
    (append d e).covers x y := by
  constructor
  · intro a
    obtain ⟨b,i,w⟩ := h.1 a
    exact ⟨.inr b,i,w⟩
  · intro a c
    obtain ⟨b,i,j,w⟩ := h.2 a c
    exact ⟨.inr b,i,j,w⟩

def toPlan [Fintype I] [Fintype G] (d : Patch I G)
    (sz : card d.B * 3 + 2 * card G ^ 2 * card I = 2 * card G ^ 2 * card I ^ 2)
    (h : ∀ x y, x.1 ≠ y.1 → d.covers x y) : Plan I G where
  B := d.B
  r := d.r
  p := d.p
  num := sz
  mark := d.mark
  points c x ne := (h c x.2 ne).1 x.1
  pairs x y ne := (h x.2 y.2 ne).2 x.1 y.1

end Patch
end Frames
